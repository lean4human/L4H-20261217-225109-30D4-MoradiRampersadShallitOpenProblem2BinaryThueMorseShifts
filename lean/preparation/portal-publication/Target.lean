import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bits

/-
Definitions of binary value, Thue–Morse parity and the finite row table adapted
from Trureturing (Apache-2.0), commit f756fd7a6fd9869b09ad875b9114a42b6a8d663d,
D5/S1/Digit/ThueMorseShiftStateCount.lean and
D5/S1/Words/Complexity/ThueMorseReducedAbelianOdd.lean.
-/

universe u

/-- A binary DFAO with total transitions. The start state ensures nonemptiness. -/
structure MoradiShiftDFAO (Q : Type u) where
  start : Q
  step : Q → Bool → Q
  output : Q → Bool

/-- Run the machine from left to right, including on the empty word. -/
def MoradiShiftDFAO.evalOutput {Q : Type u} (A : MoradiShiftDFAO Q)
    (word : List Bool) : Bool :=
  A.output (word.foldl A.step A.start)

/-- Most-significant-digit-first value. Leading zeros are allowed. -/
def MoradiShiftWordValue : List Bool → ℕ
  | [] => 0
  | bit :: rest => bit.toNat * 2 ^ rest.length + MoradiShiftWordValue rest

/-- Parity of the binary digit sum, with value false at zero. -/
def MoradiShiftThueMorse : ℕ → Bool :=
  Nat.binaryRec false fun bit _ parity => bit != parity

def MoradiShiftTarget (c : ℕ) (word : List Bool) : Bool :=
  MoradiShiftThueMorse (MoradiShiftWordValue word + c)

/-- The floor and ceiling of c / 2^k for each width from zero through c.size. -/
def MoradiShiftOffsets (c : ℕ) : Finset ℕ :=
  (Finset.range (c.size + 1)).biUnion fun k => {c / 2 ^ k, (c + (2 ^ k - 1)) / 2 ^ k}

/-- A normalized row indexed by the carry offsets. -/
def MoradiShiftRow (c r : ℕ) (carryParity : Bool) (s : MoradiShiftOffsets c) : Bool :=
  Bool.xor
    (Bool.xor (MoradiShiftThueMorse ((r + s.val) % 2 ^ c.size)) (MoradiShiftThueMorse r))
    (if 2 ^ c.size ≤ r + s.val then carryParity else false)

/-- Retain each distinct row once. The true flag is allowed if a carry can occur. -/
def MoradiShiftRows (c : ℕ) : Finset (MoradiShiftOffsets c → Bool) :=
  ((Finset.range (2 ^ c.size) ×ˢ (Finset.univ : Finset Bool)).filter
    fun p => p.2 = false ∨ 2 ^ c.size ≤ p.1 + c).image
      fun p => MoradiShiftRow c p.1 p.2

def MoradiShiftStateCount (c : ℕ) : ℕ :=
  2 * (MoradiShiftRows c).card

/-- Moradi, Rampersad and Shallit, Open Problem 2.
For every natural shift, the row count is attained and bounds every correct finite DFAO. -/
def wishpool_target_prop : Prop :=
  ∀ c : ℕ,
    (∃ (Q : Type) (finiteQ : Fintype Q) (A : MoradiShiftDFAO Q),
      @Fintype.card Q finiteQ = MoradiShiftStateCount c ∧
        ∀ w : List Bool, A.evalOutput w = MoradiShiftTarget c w) ∧
    (∀ (Q : Type u) [Fintype Q] (A : MoradiShiftDFAO Q),
      (∀ w : List Bool, A.evalOutput w = MoradiShiftTarget c w) →
        MoradiShiftStateCount c ≤ Fintype.card Q)
