/-
  Kernel.Program — the Solana program, written in Lean 4 and compiled to sBPF by
  Anatoly Yakovenko's `lean-svm` (no Rust, no LLVM, zero heap).

  Every state change goes through the proven kernel in `Kernel.Model`:
  the handlers below only load account fields, call the kernel function,
  write its result back and move exactly the lamports of the kernel's `Flow`.

  Collateral is native SOL (lamports). Prices come from Pyth `PriceUpdateV2`
  accounts, read and checked on every risk operation.

  Market account (272 bytes, owned by this program)
    0 magic | 8 admin | 40 oracle key | 72 feed id | 104 oracle owner
    136 expo (u32 bits) | 144 max age (s) | 152 last price | 160 V | 168 Csum | 176 H | 184 F
    192 oiL | 200 oiS | 208 imBps | 216 mmBps | 224 feeBps | 232 liqBps | 240 oiCapBps
    248 last publish time | 256 base lamports (rent, never paid out) | 264 reserved

  Position account (128 bytes, owned by this program)
    0 magic | 8 owner | 40 market | 72 C | 80 side | 88 q | 96 entry | 104 opened at | 112 reserved

  Instructions (byte 0 = tag)
    0 INIT_MARKET   [market(w), admin(s), oracle]          im mm fee liq cap maxAge : u32
    1 INIT_POSITION [pos(w), owner(s), market]
    2 DEPOSIT       [pos(w), owner(s,w), market(w), system] amt : u64
    3 WITHDRAW      [pos(w), owner(s,w), market(w), oracle]  amt : u64   (oracle read only if not flat)
    4 OPEN          [pos(w), owner(s), market(w), oracle]    side : u8, q : u64
    5 CLOSE         [pos(w), owner(s), market(w), oracle]
    6 LIQUIDATE     [pos(w), liquidator(s,w), market(w), oracle]
    7 HOUSE_DEPOSIT [market(w), admin(s,w), system]         amt : u64
    8 HOUSE_WITHDRAW[market(w), admin(s,w)]                 amt : u64
    9 TAKE_FEES     [market(w), admin(s,w)]                 amt : u64
   10 CRANK         [market(w), oracle]                     (refresh the stored price; UI only)
-/
import LeanSVM
import Kernel.Model

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace Kernel.Program

private abbrev MAGIC_MKT : UInt64 := 0x3130304B4D4B5250 -- "PRKMK001"
private abbrev MAGIC_POS : UInt64 := 0x313030534F4B5250 -- "PRKOS001"
private abbrev mSize : UInt64 := 272
private abbrev pSize : UInt64 := 128

private abbrev mAdmin   : UInt64 := 8
private abbrev mOracle  : UInt64 := 40
private abbrev mFeed    : UInt64 := 72
private abbrev mOOwner  : UInt64 := 104
private abbrev mExpo    : UInt64 := 136
private abbrev mMaxAge  : UInt64 := 144
private abbrev mPrice   : UInt64 := 152
private abbrev mV       : UInt64 := 160
private abbrev mCsum    : UInt64 := 168
private abbrev mH       : UInt64 := 176
private abbrev mF       : UInt64 := 184
private abbrev mOiL     : UInt64 := 192
private abbrev mOiS     : UInt64 := 200
private abbrev mIm      : UInt64 := 208
private abbrev mMm      : UInt64 := 216
private abbrev mFee     : UInt64 := 224
private abbrev mLiq     : UInt64 := 232
private abbrev mCap     : UInt64 := 240
private abbrev mPublish : UInt64 := 248
private abbrev mBase    : UInt64 := 256

private abbrev pOwner  : UInt64 := 8
private abbrev pMarket : UInt64 := 40
private abbrev pC      : UInt64 := 72
private abbrev pSide   : UInt64 := 80
private abbrev pQ      : UInt64 := 88
private abbrev pEntry  : UInt64 := 96
private abbrev pOpened : UInt64 := 104

-- Pyth receiver / push-oracle program ids (as 4 little-endian u64 words)
private abbrev PYTH_A0 : UInt64 := 0x48a6f752bbfab70c
private abbrev PYTH_A1 : UInt64 := 0x908b019a7d315bbb
private abbrev PYTH_A2 : UInt64 := 0x01fefa744702cb57
private abbrev PYTH_A3 : UInt64 := 0x815838cc98dfc4e6
private abbrev PYTH_B0 : UInt64 := 0xfb28a65d7afab70c
private abbrev PYTH_B1 : UInt64 := 0x3bbff799ea9aa9ac
private abbrev PYTH_B2 : UInt64 := 0x41bf2a60688936dc
private abbrev PYTH_B3 : UInt64 := 0xbfb0bb67a58b4e4d
private abbrev PYTH_C0 : UInt64 := 0xe1d3958e12a04a0c
private abbrev PYTH_C1 : UInt64 := 0xeba985c501a52a62
private abbrev PYTH_C2 : UInt64 := 0x0bea08c15473b307
private abbrev PYTH_C3 : UInt64 := 0x36a3eec76d451b79
private abbrev PYTH_D0 : UInt64 := 0x25fc9e9fb19c4a0c
private abbrev PYTH_D1 : UInt64 := 0xb5e9d8350269fe39
private abbrev PYTH_D2 : UInt64 := 0x26f2e1cb4cceef02
private abbrev PYTH_D3 : UInt64 := 0x6cd28c137aff4b73

/-! ## Account checks -/

@[noinline] private def checkMarket (market : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup market
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 market 0) == MAGIC_MKT) Err.uninitializedAccount

/-- Position must belong to `market`; `who` must be its owner unless `anyone`. -/
@[noinline] private def checkPos (pos market : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup pos
  SolanaM.require (← AccountView.isWritable pos) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pos) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pos) == pSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 pos 0) == MAGIC_POS) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pos + pMarket) (AccountView.keyPtr market)) Err.invalidAccountData

@[noinline] private def checkOwnerSigner (pos who : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup who
  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.dataPtr pos + pOwner) (AccountView.keyPtr who)) Err.illegalOwner

@[noinline] private def checkAdmin (market admin : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup admin
  SolanaM.require (← AccountView.isSigner admin) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.dataPtr market + mAdmin) (AccountView.keyPtr admin)) Err.illegalOwner

@[noinline] private def checkSystemProgram (sys : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup sys
  let k := AccountView.keyPtr sys
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == 0 && w1 == 0 && w2 == 0 && w3 == 0) Err.incorrectProgramId

@[noinline] private def isPythOwner (k : Ptr) : SolanaM Bool := do
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  return (w0 == PYTH_A0 && w1 == PYTH_A1 && w2 == PYTH_A2 && w3 == PYTH_A3) ||
         (w0 == PYTH_B0 && w1 == PYTH_B1 && w2 == PYTH_B2 && w3 == PYTH_B3) ||
         (w0 == PYTH_C0 && w1 == PYTH_C1 && w2 == PYTH_C2 && w3 == PYTH_C3) ||
         (w0 == PYTH_D0 && w1 == PYTH_D1 && w2 == PYTH_D2 && w3 == PYTH_D3)

/-- Unix time from the Clock sysvar. -/
@[inline] private def nowTs : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← getClock buf
  SolanaM.require (rc == 0) Err.unsupportedSysvar
  loadU64 buf 32

/-! ## Oracle

  Pyth `PriceUpdateV2`: 8 discriminator | 32 write authority | 1 verification level (1 = Full)
  | feed id 32 | price i64 | conf u64 | expo i32 | publish time i64 | ... -/

/-- Read the market's Pyth account; return the price mantissa. Rejects a wrong account,
    wrong owner, partial verification, wrong feed, changed exponent, non-positive or stale price. -/
@[noinline] private def readOracle (market oracle : AccountView) : SolanaM UInt64 := do
  AccountView.requireNonDup oracle
  SolanaM.require (← pubkeyEq (AccountView.keyPtr oracle) (AccountView.dataPtr market + mOracle)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr oracle) (AccountView.dataPtr market + mOOwner)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen oracle) >= 101) Err.invalidAccountData
  let d := AccountView.dataPtr oracle
  SolanaM.require ((← loadU8 d 40) == 1) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (d + 41) (AccountView.dataPtr market + mFeed)) Err.invalidAccountData
  let price ← loadU64 d 73
  SolanaM.require (price > 0 && price < 0x8000000000000000) Err.invalidArgument
  let expo ← loadU32 d 89
  SolanaM.require (expo.toUInt64 == (← AccountView.readDataU64 market mExpo)) Err.invalidAccountData
  let publish ← loadU64 d 93
  SolanaM.require (publish < 0x8000000000000000) Err.invalidArgument
  let maxAge ← AccountView.readDataU64 market mMaxAge
  let now ← nowTs
  let fresh ← checkedAdd64 publish maxAge
  SolanaM.require (fresh >= now) Err.invalidArgument
  AccountView.writeDataU64 market mPrice price
  AccountView.writeDataU64 market mPublish publish
  return price

/-- Gain and loss of a position at `price` (same rounding as `Kernel.pnl`, computed with
    lean-svm's verified 128-bit `mulDiv64` / `mulDiv64Ceil` so large notionals don't overflow). -/
@[noinline] private def pnlAt (side q entry price : UInt64) : SolanaM (UInt64 × UInt64) := do
  if entry == 0 then return (0, 0)
  let up := (side == 1 && entry <= price) || (side == 2 && price <= entry)
  if up then
    let d := if side == 1 then price - entry else entry - price
    let g ← mulDiv64 q d entry
    return (g, 0)
  else
    let d := if side == 1 then entry - price else price - entry
    let l ← mulDiv64Ceil q d entry
    return (0, l)

/-! ## Load / store the kernel's view of the accounts -/

@[inline] private def loadMkt (market : AccountView) : SolanaM Mkt := do
  return ⟨(← AccountView.readDataU64 market mV).toNat, (← AccountView.readDataU64 market mCsum).toNat,
          (← AccountView.readDataU64 market mH).toNat, (← AccountView.readDataU64 market mF).toNat,
          (← AccountView.readDataU64 market mOiL).toNat, (← AccountView.readDataU64 market mOiS).toNat⟩

@[inline] private def storeMkt (market : AccountView) (m : Mkt) : SolanaM Unit := do
  AccountView.writeDataU64 market mV m.V.toUInt64
  AccountView.writeDataU64 market mCsum m.Csum.toUInt64
  AccountView.writeDataU64 market mH m.H.toUInt64
  AccountView.writeDataU64 market mF m.F.toUInt64
  AccountView.writeDataU64 market mOiL m.oiL.toUInt64
  AccountView.writeDataU64 market mOiS m.oiS.toUInt64

@[inline] private def loadPrm (market : AccountView) : SolanaM Params := do
  return ⟨(← AccountView.readDataU64 market mIm).toNat, (← AccountView.readDataU64 market mMm).toNat,
          (← AccountView.readDataU64 market mFee).toNat, (← AccountView.readDataU64 market mLiq).toNat,
          (← AccountView.readDataU64 market mCap).toNat⟩

@[inline] private def loadPos (pos : AccountView) : SolanaM Pos := do
  return ⟨(← AccountView.readDataU64 pos pC).toNat, (← AccountView.readDataU64 pos pSide).toNat,
          (← AccountView.readDataU64 pos pQ).toNat, (← AccountView.readDataU64 pos pEntry).toNat⟩

@[inline] private def storePos (pos : AccountView) (p : Pos) : SolanaM Unit := do
  AccountView.writeDataU64 pos pC p.C.toUInt64
  AccountView.writeDataU64 pos pSide p.side.toUInt64
  AccountView.writeDataU64 pos pQ p.q.toUInt64
  AccountView.writeDataU64 pos pEntry p.entry.toUInt64

/-- The market must always hold its rent base plus the vault `V`. -/
@[noinline] private def checkBacked (market : AccountView) : SolanaM Unit := do
  let lam ← AccountView.lamports market
  let base ← AccountView.readDataU64 market mBase
  let v ← AccountView.readDataU64 market mV
  let need ← checkedAdd64 base v
  SolanaM.require (lam >= need) Err.insufficientFunds

/-- Pay `amt` lamports from the market (program-owned) to `dest`. -/
@[noinline] private def payOut (market dest : AccountView) (amt : UInt64) : SolanaM Unit := do
  if amt == 0 then return ()
  SolanaM.require (← AccountView.isWritable dest) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr dest) (AccountView.keyPtr market))) Err.invalidArgument
  let ml ← AccountView.lamports market
  let ml' ← checkedSub64 ml amt Err.insufficientFunds
  let dl ← AccountView.lamports dest
  let dl' ← checkedAdd64 dl amt
  AccountView.setLamports market ml'
  AccountView.setLamports dest dl'

/-- Pull `amt` lamports from signer `src` into the market through the System Program,
    and check the market's balance grew by exactly `amt`. -/
@[noinline] private def payIn (sys src market : AccountView) (amt : UInt64) : SolanaM Unit := do
  checkSystemProgram sys
  let before ← AccountView.lamports market
  systemTransfer sys src market amt
  let after ← AccountView.lamports market
  let want ← checkedAdd64 before amt
  SolanaM.require (after == want) Err.invalidAccountData

/-! ## Handlers -/

@[noinline] private def handleInitMarket (market : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 25) Err.invalidInstructionData
  let admin  ← AccountView.nextCursor market
  let oracle ← AccountView.nextCursor admin
  AccountView.requireNonDup market
  AccountView.requireNonDup admin
  AccountView.requireNonDup oracle
  SolanaM.require (← AccountView.isWritable market) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 market 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner admin) Err.missingRequiredSignature
  SolanaM.require (← isPythOwner (AccountView.ownerPtr oracle)) Err.illegalOwner
  let im  ← loadU32 ixPtr 1
  let mm  ← loadU32 ixPtr 5
  let fee ← loadU32 ixPtr 9
  let liq ← loadU32 ixPtr 13
  let cap ← loadU32 ixPtr 17
  let age ← loadU32 ixPtr 21
  let prm : Params := ⟨im.toNat, mm.toNat, fee.toNat, liq.toNat, cap.toNat⟩
  SolanaM.require (validParams prm) Err.invalidArgument
  SolanaM.require (age > 0) Err.invalidArgument
  SolanaM.require ((← AccountView.dataLen oracle) >= 101) Err.invalidAccountData
  let d := AccountView.dataPtr oracle
  SolanaM.require ((← loadU8 d 40) == 1) Err.invalidAccountData
  zeroWords (AccountView.dataPtr market) 0 (mSize >>> 3)
  pubkeyCopy (AccountView.dataPtr market + mAdmin) (AccountView.keyPtr admin)
  pubkeyCopy (AccountView.dataPtr market + mOracle) (AccountView.keyPtr oracle)
  pubkeyCopy (AccountView.dataPtr market + mFeed) (d + 41)
  pubkeyCopy (AccountView.dataPtr market + mOOwner) (AccountView.ownerPtr oracle)
  AccountView.writeDataU64 market mExpo (← loadU32 d 89).toUInt64
  AccountView.writeDataU64 market mMaxAge age.toUInt64
  AccountView.writeDataU64 market mIm im.toUInt64
  AccountView.writeDataU64 market mMm mm.toUInt64
  AccountView.writeDataU64 market mFee fee.toUInt64
  AccountView.writeDataU64 market mLiq liq.toUInt64
  AccountView.writeDataU64 market mCap cap.toUInt64
  AccountView.writeDataU64 market mBase (← AccountView.lamports market)
  let _ ← readOracle market oracle
  AccountView.writeDataU64 market 0 MAGIC_MKT
  log "perps-kernel: market created"

@[noinline] private def handleInitPos (pos : AccountView) (progId : Ptr) : SolanaM Unit := do
  let owner  ← AccountView.nextCursor pos
  let market ← AccountView.nextCursor owner
  AccountView.requireNonDup pos
  AccountView.requireNonDup owner
  AccountView.requireNonDup market
  SolanaM.require (← AccountView.isWritable pos) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr pos) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen pos) == pSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 pos 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr market) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen market) == mSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU64 market 0) == MAGIC_MKT) Err.uninitializedAccount
  zeroWords (AccountView.dataPtr pos) 0 (pSize >>> 3)
  pubkeyCopy (AccountView.dataPtr pos + pOwner) (AccountView.keyPtr owner)
  pubkeyCopy (AccountView.dataPtr pos + pMarket) (AccountView.keyPtr market)
  AccountView.writeDataU64 pos 0 MAGIC_POS

@[noinline] private def handleDeposit (pos : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let owner  ← AccountView.nextCursor pos
  let market ← AccountView.nextCursor owner
  let sys    ← AccountView.nextCursor market
  checkMarket market progId
  checkPos pos market progId
  checkOwnerSigner pos owner
  let amt ← loadU64 ixPtr 1
  match deposit (← loadMkt market) (← loadPos pos) amt.toNat with
  | none => SolanaM.fail Err.invalidArgument
  | some (m', p', f) =>
    payIn sys owner market f.inAmt.toUInt64
    storeMkt market m'
    storePos pos p'
    checkBacked market

@[noinline] private def handleWithdraw (pos : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let owner  ← AccountView.nextCursor pos
  let market ← AccountView.nextCursor owner
  let oracle ← AccountView.nextCursor market
  checkMarket market progId
  checkPos pos market progId
  checkOwnerSigner pos owner
  let amt ← loadU64 ixPtr 1
  let p ← loadPos pos
  -- a flat position has nothing at risk: no price needed (works while the market is closed)
  let loss ← if p.side == 0 then pure (0 : UInt64) else do
    let price ← readOracle market oracle
    let (_, l) ← pnlAt p.side.toUInt64 p.q.toUInt64 p.entry.toUInt64 price
    pure l
  match withdraw (← loadMkt market) p (← loadPrm market) amt.toNat loss.toNat with
  | none => SolanaM.fail Err.insufficientFunds
  | some (m', p', f) =>
    storeMkt market m'
    storePos pos p'
    payOut market owner f.outAmt.toUInt64
    checkBacked market

@[noinline] private def handleOpen (pos : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 10) Err.invalidInstructionData
  let owner  ← AccountView.nextCursor pos
  let market ← AccountView.nextCursor owner
  let oracle ← AccountView.nextCursor market
  checkMarket market progId
  checkPos pos market progId
  checkOwnerSigner pos owner
  let side ← loadU8 ixPtr 1
  let q ← loadU64 ixPtr 2
  let price ← readOracle market oracle
  match openPos (← loadMkt market) (← loadPos pos) (← loadPrm market) side.toNat q.toNat price.toNat with
  | none => SolanaM.fail Err.insufficientFunds
  | some (m', p', _) =>
    storeMkt market m'
    storePos pos p'
    AccountView.writeDataU64 pos pOpened (← nowTs)
    checkBacked market

@[noinline] private def handleClose (pos : AccountView) (progId : Ptr) : SolanaM Unit := do
  let owner  ← AccountView.nextCursor pos
  let market ← AccountView.nextCursor owner
  let oracle ← AccountView.nextCursor market
  checkMarket market progId
  checkPos pos market progId
  checkOwnerSigner pos owner
  let price ← readOracle market oracle
  let p ← loadPos pos
  let (gain, loss) ← pnlAt p.side.toUInt64 p.q.toUInt64 p.entry.toUInt64 price
  match closePos (← loadMkt market) p gain.toNat loss.toNat with
  | none => SolanaM.fail Err.invalidArgument
  | some (m', p', _) =>
    storeMkt market m'
    storePos pos p'
    checkBacked market

@[noinline] private def handleLiquidate (pos : AccountView) (progId : Ptr) : SolanaM Unit := do
  let liqr   ← AccountView.nextCursor pos
  let market ← AccountView.nextCursor liqr
  let oracle ← AccountView.nextCursor market
  checkMarket market progId
  checkPos pos market progId
  AccountView.requireNonDup liqr
  SolanaM.require (← AccountView.isSigner liqr) Err.missingRequiredSignature
  let price ← readOracle market oracle
  let p ← loadPos pos
  let (gain, loss) ← pnlAt p.side.toUInt64 p.q.toUInt64 p.entry.toUInt64 price
  match liquidate (← loadMkt market) p (← loadPrm market) gain.toNat loss.toNat with
  | none => SolanaM.fail Err.invalidArgument
  | some (m', p', f) =>
    storeMkt market m'
    storePos pos p'
    payOut market liqr f.outAmt.toUInt64
    checkBacked market
    log "perps-kernel: liquidated"

@[noinline] private def handleHouseDeposit (market : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let admin ← AccountView.nextCursor market
  let sys   ← AccountView.nextCursor admin
  checkMarket market progId
  checkAdmin market admin
  let amt ← loadU64 ixPtr 1
  match houseDeposit (← loadMkt market) amt.toNat with
  | none => SolanaM.fail Err.invalidArgument
  | some (m', f) =>
    payIn sys admin market f.inAmt.toUInt64
    storeMkt market m'
    checkBacked market

@[noinline] private def handleHouseWithdraw (market : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let admin ← AccountView.nextCursor market
  checkMarket market progId
  checkAdmin market admin
  let amt ← loadU64 ixPtr 1
  match houseWithdraw (← loadMkt market) (← loadPrm market) amt.toNat with
  | none => SolanaM.fail Err.insufficientFunds
  | some (m', f) =>
    storeMkt market m'
    payOut market admin f.outAmt.toUInt64
    checkBacked market

@[noinline] private def handleTakeFees (market : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 9) Err.invalidInstructionData
  let admin ← AccountView.nextCursor market
  checkMarket market progId
  checkAdmin market admin
  let amt ← loadU64 ixPtr 1
  match takeFees (← loadMkt market) amt.toNat with
  | none => SolanaM.fail Err.insufficientFunds
  | some (m', f) =>
    storeMkt market m'
    payOut market admin f.outAmt.toUInt64
    checkBacked market

@[noinline] private def handleCrank (market : AccountView) (progId : Ptr) : SolanaM Unit := do
  let oracle ← AccountView.nextCursor market
  checkMarket market progId
  let _ ← readOracle market oracle

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleInitMarket a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleInitPos a0 progId
  else if op == 2 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    handleDeposit a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    handleWithdraw a0 progId ix.ptr ix.len
  else if op == 4 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    handleOpen a0 progId ix.ptr ix.len
  else if op == 5 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    handleClose a0 progId
  else if op == 6 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    handleLiquidate a0 progId
  else if op == 7 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    handleHouseDeposit a0 progId ix.ptr ix.len
  else if op == 8 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    handleHouseWithdraw a0 progId ix.ptr ix.len
  else if op == 9 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    handleTakeFees a0 progId ix.ptr ix.len
  else if op == 10 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    handleCrank a0 progId
  else
    SolanaM.fail Err.invalidInstructionData

end Kernel.Program
