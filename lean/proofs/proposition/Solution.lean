-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S1.Digit.ThueMorseShiftStateCount

open D5.S0.Automata.DFAOStateLowerBound (DFAO)
open D5.S1.Digit.ThueMorseShiftStateCount
open D5.S1.Words.Complexity (thueMorse)

private theorem moradiShiftWordValue_eq (word : List Bool) :
    MoradiShiftWordValue word = wordValue word := by
  induction word with
  | nil => rfl
  | cons bit rest ih => simp only [MoradiShiftWordValue, wordValue, ih]

private theorem moradiShiftTarget_eq (c : ℕ) (word : List Bool) :
    MoradiShiftTarget c word = target c word := by
  simp only [MoradiShiftTarget, target, moradiShiftWordValue_eq,
    MoradiShiftThueMorse, thueMorse]

private theorem moradiShiftRow_eq_carryProfile (c r : ℕ) (carryParity : Bool) :
    MoradiShiftRow c r carryParity = carryProfile c r carryParity := by
  funext offset
  simp only [MoradiShiftRow, carryProfile, MoradiShiftThueMorse, thueMorse]

private theorem moradiShiftStateCount_eq (c : ℕ) :
    MoradiShiftStateCount c = stateCount c := by
  have rowMaps_eq :
      (fun p : ℕ × Bool => MoradiShiftRow c p.1 p.2) =
        (fun p : ℕ × Bool => carryProfile c p.1 p.2) :=
    funext fun p => moradiShiftRow_eq_carryProfile c p.1 p.2
  have rows_eq : MoradiShiftRows c = normalizedProfiles c := by
    have image_eq (leftEq rightEq : DecidableEq (MoradiShiftOffsets c → Bool))
        (pairs : Finset (ℕ × Bool)) :
        @Finset.image _ _ leftEq (fun p => MoradiShiftRow c p.1 p.2) pairs =
          @Finset.image _ _ rightEq (fun p => carryProfile c p.1 p.2) pairs := by
      rw [rowMaps_eq, Subsingleton.elim leftEq rightEq]
    delta MoradiShiftRows normalizedProfiles
    exact image_eq _ _ _
  exact congrArg (fun rows : Finset (MoradiShiftOffsets c → Bool) => 2 * rows.card) rows_eq

theorem wishpool_solution : wishpool_target_prop := by
  intro c
  simp only [moradiShiftStateCount_eq, moradiShiftTarget_eq]
  constructor
  · let M := machine c
    let A : MoradiShiftDFAO (State c) := ⟨M.toDFA.start, M.toDFA.step, M.output⟩
    have count := exact_state_count.{0} c
    exact ⟨State c, inferInstance, A, count.1, count.2.1⟩
  · intro Q _ A correct
    let M : DFAO Bool Bool Q :=
      { start := A.start, step := A.step, accept := ∅, output := A.output }
    exact (exact_state_count c).2.2.2 Q M correct
