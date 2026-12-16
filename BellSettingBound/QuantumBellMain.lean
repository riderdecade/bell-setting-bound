import BellSettingBound.QuantumBellLineCoeffs
import BellSettingBound.QuantumBellTwoWitness
namespace QuantumBell

theorem line_sharp_quantum_witness {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a) :
    SharpBobSettingBound X (a + 1) 2 := by
  let hA : 2 ≤ a + 1 := by omega
  have hstrict : (1 : ℝ) +
      lineBellLinear hX hA
        (coordOfBehavior (⟨0, by omega⟩ : Fin X)
          ((lineSettingOriginalEquiv hX hA)
            (Sum.inl (⟨0, by omega⟩ : Fin X)))
          (lineQubitBehavior hX hA)) < 0 := by
    rw [lineQubit_strict_value]
    norm_num
  exact line_explicit_transfer hX ha
    (lineQubitBehavior hX hA)
    (lineQubitBehavior_quantum hX hA) hstrict

theorem line_sharp_all_bob_outputs {X a B : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a) (hB : 2 ≤ B) :
    SharpBobSettingBound X (a + 1) B := by
  obtain ⟨p, hpQ, hpN, hpD⟩ :=
    line_sharp_quantum_witness hX ha
  let q : Behavior X (a + 1)
      ((a + 1) ^ X - X * ((a + 1) - 1)) B :=
    mapBobBehavior (embedBinaryBob hB) p
  refine ⟨q, ?_, ?_, ?_⟩
  · exact binaryBobExtension_quantum hB p hpQ
  · exact binaryBobExtension_nonlocal hB p hpN
  · intro y
    exact binaryBobExtension_localOn hB p
      (Finset.univ.erase y) (hpD y)

theorem sharp_bob_setting_bound_all {X A B : ℕ}
    (hX : 2 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    SharpBobSettingBound X A B := by
  cases A with
  | zero => omega
  | succ a =>
      have ha : 0 < a := by omega
      by_cases hx : X = 2
      · subst X
        simpa only [Nat.succ_eq_add_one] using
          twoSetting_sharp_all_bob_outputs ha hB
      · have hX3 : 3 ≤ X := by omega
        simpa only [Nat.succ_eq_add_one] using
          line_sharp_all_bob_outputs hX3 ha hB

end QuantumBell
