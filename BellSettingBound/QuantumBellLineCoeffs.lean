import BellSettingBound.QuantumBellLineWitness
import BellSettingBound.QuantumBellQubitPSD
namespace QuantumBell

theorem cyclicSucc_zero {X : ℕ} (hX : 3 ≤ X) :
    cyclicSucc (by omega : 0 < X) (⟨0, by omega⟩ : Fin X) =
      (⟨1, by omega⟩ : Fin X) := by
  apply Fin.ext
  change (0 + 1) % X = 1
  rw [Nat.mod_eq_of_lt (by omega : 1 < X)]

theorem lineBaseIndex_line {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) (i : Fin X) :
    lineBaseIndex hX hA (Sum.inl i) = 0 := by
  classical
  have hp (x : Fin X) :
      linePatternConst (linePattern hX hA (Sum.inl i) x) =
        if x = cyclicSucc (by omega : 0 < X) i then (1 : ℝ) else 0 := by
    by_cases hxi : x = i
    · subst x
      simp [linePattern, linePatternConst,
        (cyclicSucc_ne_self (by omega : 2 ≤ X) i).symm]
    · simp [linePattern, hxi, linePatternConst, lineFixedValue,
        lineMismatchConst]
  simp only [lineBaseIndex, hp]
  simp

theorem lineBaseIndex_zeroSingleton {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineBaseIndex hX hA (Sum.inr (lineZeroSingleton hX hA)) = -1 := by
  classical
  simp [lineBaseIndex, linePattern, linePatternConst,
    lineMismatchConst, lineZeroSingleton, lineZeroWord]

theorem lineLast_ne_one {X : ℕ} (hX : 3 ≤ X) :
    lineLast hX ≠ (⟨1, by omega⟩ : Fin X) := by
  intro h
  have hv := congrArg Fin.val h
  change X - 1 = 1 at hv
  omega

theorem lineCoordIndex_double_zero {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineCoordIndex hX hA (Sum.inl (⟨0, by omega⟩ : Fin X))
      ⟨0, by omega⟩ (nonzeroSucc (⟨0, by omega⟩ : Fin a)) = 0 := by
  simp [lineCoordIndex, linePattern, linePatternCoord]

theorem lineCoordIndex_double_one {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineCoordIndex hX hA (Sum.inl (⟨0, by omega⟩ : Fin X))
      ⟨1, by omega⟩ (nonzeroSucc (⟨0, by omega⟩ : Fin a)) = -1 := by
  simp [lineCoordIndex, linePattern, linePatternCoord, lineFixedValue,
    lineMismatchCoord, cyclicSucc_zero hX, nonzeroSucc]

theorem lineCoordIndex_opposite_zero {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineCoordIndex hX hA (Sum.inl (lineLast hX))
      ⟨0, by omega⟩ (nonzeroSucc (⟨0, by omega⟩ : Fin a)) = -1 := by
  simp [lineCoordIndex, linePattern, linePatternCoord, lineFixedValue,
    lineMismatchCoord, cyclicSucc_lineLast hX, (lineLast_ne_zero hX).symm,
    nonzeroSucc]

theorem lineCoordIndex_opposite_one {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineCoordIndex hX hA (Sum.inl (lineLast hX))
      ⟨1, by omega⟩ (nonzeroSucc (⟨0, by omega⟩ : Fin a)) = 1 := by
  simp [lineCoordIndex, linePattern, linePatternCoord, lineFixedValue,
    lineMismatchCoord, cyclicSucc_lineLast hX, (lineLast_ne_one hX).symm,
    nonzeroSucc]

theorem lineCoordIndex_zeroSingleton_zero {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineCoordIndex hX hA (Sum.inr (lineZeroSingleton hX hA))
      ⟨0, by omega⟩ (nonzeroSucc (⟨0, by omega⟩ : Fin a)) = 1 := by
  simp [lineCoordIndex, linePattern, linePatternCoord,
    lineZeroSingleton, lineZeroWord, lineMismatchCoord]

theorem lineCoordIndex_zeroSingleton_one {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineCoordIndex hX hA (Sum.inr (lineZeroSingleton hX hA))
      ⟨1, by omega⟩ (nonzeroSucc (⟨0, by omega⟩ : Fin a)) = 1 := by
  simp [lineCoordIndex, linePattern, linePatternCoord,
    lineZeroSingleton, lineZeroWord, lineMismatchCoord]

theorem lineQubit_double_term {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineQubitSettingTerm hX hA
      (Sum.inl (⟨0, by omega⟩ : Fin X)) =
      -(Matrix.trace (bellState * Matrix.kronecker
        aliceXOne aliceXOne)).re := by
  rw [lineQubitSettingTerm_trace_two,
    lineBaseIndex_line, lineCoordIndex_double_zero,
    lineCoordIndex_double_one, lineBobChoice_double_val]
  ring

theorem lineQubit_opposite_term {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineQubitSettingTerm hX hA
      (Sum.inl (lineLast hX)) =
      -(Matrix.trace (bellState * Matrix.kronecker
        aliceZOne (effectMatrix 1 (-1)))).re +
      (Matrix.trace (bellState * Matrix.kronecker
        aliceXOne (effectMatrix 1 (-1)))).re := by
  rw [lineQubitSettingTerm_trace_two,
    lineBaseIndex_line, lineCoordIndex_opposite_zero,
    lineCoordIndex_opposite_one, lineBobChoice_opposite_val]
  ring

theorem lineQubit_zeroSingleton_term {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    lineQubitSettingTerm hX hA
      (Sum.inr (lineZeroSingleton hX hA)) =
      -(Matrix.trace (bellState * Matrix.kronecker
        (1 : Matrix (Fin 2) (Fin 2) ℂ)
        (effectMatrix (-1) (-1)))).re +
      (Matrix.trace (bellState * Matrix.kronecker
        aliceZOne (effectMatrix (-1) (-1)))).re +
      (Matrix.trace (bellState * Matrix.kronecker
        aliceXOne (effectMatrix (-1) (-1)))).re := by
  rw [lineQubitSettingTerm_trace_two,
    lineBaseIndex_zeroSingleton,
    lineCoordIndex_zeroSingleton_zero,
    lineCoordIndex_zeroSingleton_one,
    lineBobChoice_zero_val]
  ring

theorem lineQubit_strict_value {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) :
    (1 : ℝ) + lineBellLinear hX hA
      (coordOfBehavior (⟨0, by omega⟩ : Fin X)
        ((lineSettingOriginalEquiv hX hA)
          (Sum.inl (⟨0, by omega⟩ : Fin X)))
        (lineQubitBehavior hX hA)) = -1 / 6 := by
  rw [lineBellLinear_qubit_sum, lineQubit_terms_three,
    lineQubit_double_term, lineQubit_opposite_term,
    lineQubit_zeroSingleton_term]
  convert lineCyclicThreeTermReal using 1 <;> ring

end QuantumBell
