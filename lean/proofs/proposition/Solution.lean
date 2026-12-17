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
  have rows_eq : MoradiShiftRows c = normalizedProfiles c := by
    apply Finset.ext
    intro row
    constructor
    · intro h
      simp only [MoradiShiftRows, normalizedProfiles, Finset.mem_image] at h ⊢
      obtain ⟨p, hp, hrow⟩ := h
      exact ⟨p, hp, (moradiShiftRow_eq_carryProfile c p.1 p.2).symm.trans hrow⟩
    · intro h
      simp only [MoradiShiftRows, normalizedProfiles, Finset.mem_image] at h ⊢
      obtain ⟨p, hp, hrow⟩ := h
      exact ⟨p, hp, (moradiShiftRow_eq_carryProfile c p.1 p.2).trans hrow⟩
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
