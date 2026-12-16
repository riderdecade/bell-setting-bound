import BellSettingBound.QuantumBellFiniteModel
/-!
Complex-matrix PSD certificates for the qubit POVM effects. The entries
are the rational effects used in the strict Bell witness.
-/

namespace QuantumBell

open scoped ComplexOrder

private def gramRowPlus : Matrix (Fin 1) (Fin 2) ℂ :=
  !![2, 1]

private def residualPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then 1 else 0)

noncomputable def effectPlusPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![5 / 6, 1 / 3; 1 / 3, 1 / 6]

theorem effectPlusPlus_posSemidef : effectPlusPlus.PosSemidef := by
  have hgram : (gramRowPlus.conjTranspose * gramRowPlus).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self gramRowPlus
  have hres : residualPlus.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [residualPlus]
  have heq : effectPlusPlus =
      (1 / 6 : ℝ) •
        (gramRowPlus.conjTranspose * gramRowPlus + residualPlus) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [effectPlusPlus, gramRowPlus, residualPlus,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact (hgram.add hres).smul (by norm_num : (0 : ℝ) ≤ 1 / 6)

private def flipBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

private def swapBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

private def swapFlipBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

noncomputable def effectPlusMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![5 / 6, -1 / 3; -1 / 3, 1 / 6]

noncomputable def effectMinusPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 6, 1 / 3; 1 / 3, 5 / 6]

noncomputable def effectMinusMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 6, -1 / 3; -1 / 3, 5 / 6]

theorem effectPlusMinus_posSemidef : effectPlusMinus.PosSemidef := by
  have h := effectPlusPlus_posSemidef.mul_mul_conjTranspose_same flipBasis
  have heq : effectPlusMinus =
      flipBasis * effectPlusPlus * flipBasis.conjTranspose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [effectPlusMinus, effectPlusPlus, flipBasis,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact h

theorem effectMinusPlus_posSemidef : effectMinusPlus.PosSemidef := by
  have h := effectPlusPlus_posSemidef.mul_mul_conjTranspose_same swapBasis
  have heq : effectMinusPlus =
      swapBasis * effectPlusPlus * swapBasis.conjTranspose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [effectMinusPlus, effectPlusPlus, swapBasis,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact h

theorem effectMinusMinus_posSemidef : effectMinusMinus.PosSemidef := by
  have h := effectPlusPlus_posSemidef.mul_mul_conjTranspose_same swapFlipBasis
  have heq : effectMinusMinus =
      swapFlipBasis * effectPlusPlus * swapFlipBasis.conjTranspose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [effectMinusMinus, effectPlusPlus, swapFlipBasis,
        Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact h

theorem effectPlusPlus_complement :
    effectPlusPlus + effectMinusMinus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [effectPlusPlus, effectMinusMinus, Matrix.one_apply]

theorem effectPlusMinus_complement :
    effectPlusMinus + effectMinusPlus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [effectPlusMinus, effectMinusPlus, Matrix.one_apply]

private def bellRow : Matrix (Fin 1) (Fin 2 × Fin 2) ℂ :=
  fun _ ij => if ij.1 = ij.2 then 1 else 0

noncomputable def bellState :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℝ) • (bellRow.conjTranspose * bellRow)

theorem bellState_posSemidef : bellState.PosSemidef := by
  unfold bellState
  exact (Matrix.posSemidef_conjTranspose_mul_self bellRow).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem bellState_trace_one : Matrix.trace bellState = 1 := by
  simp [bellState, Matrix.trace, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, bellRow]

theorem bellState_contraction
    (D N : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (bellState * Matrix.kronecker D N) =
      (1 / 2 : ℂ) * Matrix.trace (D.transpose * N) := by
  simp [bellState, Matrix.trace, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, bellRow]
  ring

def aliceZOne : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 0 then 1 else 0)

def aliceZZero : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i => if i = 1 then 1 else 0)

private def aliceXRowOne : Matrix (Fin 1) (Fin 2) ℂ := !![1, 1]
private def aliceXRowZero : Matrix (Fin 1) (Fin 2) ℂ := !![1, -1]

noncomputable def aliceXOne : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • (aliceXRowOne.conjTranspose * aliceXRowOne)

noncomputable def aliceXZero : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • (aliceXRowZero.conjTranspose * aliceXRowZero)

theorem aliceZOne_posSemidef : aliceZOne.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [aliceZOne]

theorem aliceZZero_posSemidef : aliceZZero.PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> norm_num [aliceZZero]

theorem aliceXOne_posSemidef : aliceXOne.PosSemidef := by
  unfold aliceXOne
  exact (Matrix.posSemidef_conjTranspose_mul_self aliceXRowOne).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem aliceXZero_posSemidef : aliceXZero.PosSemidef := by
  unfold aliceXZero
  exact (Matrix.posSemidef_conjTranspose_mul_self aliceXRowZero).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)

theorem aliceZ_completeness : aliceZZero + aliceZOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aliceZZero, aliceZOne, Matrix.one_apply]

theorem aliceX_completeness : aliceXZero + aliceXOne = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [aliceXZero, aliceXOne, aliceXRowZero, aliceXRowOne,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]

noncomputable def coefficientMatrix (s t : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![s / 2, t / 2; t / 2, -s / 2]

noncomputable def effectMatrix (s t : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2 + s / 3, t / 3; t / 3, 1 / 2 - s / 3]

theorem effectMatrix_complement (s t : ℂ) :
    effectMatrix s t + effectMatrix (-s) (-t) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [effectMatrix, Matrix.one_apply] <;> ring

theorem effectMatrix_sign_posSemidef
    (s t : ℂ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    (effectMatrix s t).PosSemidef := by
  rcases hs with hs | hs <;> rcases ht with ht | ht
  · have heq : effectMatrix s t = effectPlusPlus := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [hs, ht, effectMatrix, effectPlusPlus]
    rw [heq]
    exact effectPlusPlus_posSemidef
  · have heq : effectMatrix s t = effectPlusMinus := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [hs, ht, effectMatrix, effectPlusMinus]
    rw [heq]
    exact effectPlusMinus_posSemidef
  · have heq : effectMatrix s t = effectMinusPlus := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [hs, ht, effectMatrix, effectMinusPlus]
    rw [heq]
    exact effectMinusPlus_posSemidef
  · have heq : effectMatrix s t = effectMinusMinus := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [hs, ht, effectMatrix, effectMinusMinus]
    rw [heq]
    exact effectMinusMinus_posSemidef

theorem bellState_coefficient_effect
    (s t u v : ℂ) :
    Matrix.trace (bellState * Matrix.kronecker
      (coefficientMatrix s t) (effectMatrix u v)) =
      (s * u + t * v) / 6 := by
  rw [bellState_contraction]
  simp [coefficientMatrix, effectMatrix, Matrix.trace, Matrix.mul_apply]
  ring

theorem bellState_double_term :
    Matrix.trace (bellState * Matrix.kronecker aliceZOne aliceZOne) =
      (1 / 2 : ℂ) := by
  rw [bellState_contraction]
  norm_num [aliceZOne, Matrix.trace, Matrix.mul_apply]

theorem twoSettingTermOne :
    Matrix.trace (bellState * Matrix.kronecker
      (aliceXOne - aliceZOne) effectPlusMinus) =
      (-1 / 3 : ℂ) := by
  have hD : aliceXOne - aliceZOne = coefficientMatrix (-1) 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [aliceXOne, aliceXRowOne, aliceZOne,
        coefficientMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hE : effectPlusMinus = effectMatrix 1 (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [effectPlusMinus, effectMatrix]
  rw [hD, hE, bellState_coefficient_effect]
  norm_num

theorem twoSettingTermTwo :
    Matrix.trace (bellState * Matrix.kronecker
      (aliceZOne + aliceXOne - 1) effectMinusMinus) =
      (-1 / 3 : ℂ) := by
  have hD : aliceZOne + aliceXOne - 1 = coefficientMatrix 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [aliceXOne, aliceXRowOne, aliceZOne,
        coefficientMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply]
  have hE : effectMinusMinus = effectMatrix (-1) (-1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [effectMinusMinus, effectMatrix]
  rw [hD, hE, bellState_coefficient_effect]
  norm_num

theorem twoSettingBellValue :
    (1 : ℂ) - Matrix.trace
      (bellState * Matrix.kronecker aliceZOne aliceZOne) +
      Matrix.trace (bellState * Matrix.kronecker
        (aliceXOne - aliceZOne) effectPlusMinus) +
      Matrix.trace (bellState * Matrix.kronecker
        (aliceZOne + aliceXOne - 1) effectMinusMinus) =
      (-1 / 6 : ℂ) := by
  rw [bellState_double_term, twoSettingTermOne, twoSettingTermTwo]
  norm_num

theorem twoQubit_trace_value :
    (1 : ℝ) -
      (Matrix.trace (bellState * Matrix.kronecker
        aliceXOne (1 : Matrix (Fin 2) (Fin 2) ℂ))).re +
      (-(Matrix.trace (bellState * Matrix.kronecker
          aliceZOne effectPlusMinus)).re +
        (Matrix.trace (bellState * Matrix.kronecker
          aliceXOne effectPlusMinus)).re) +
      (-(Matrix.trace (bellState * Matrix.kronecker
          (1 : Matrix (Fin 2) (Fin 2) ℂ)
          effectMinusMinus)).re +
        (Matrix.trace (bellState * Matrix.kronecker
          aliceZOne effectMinusMinus)).re +
        (Matrix.trace (bellState * Matrix.kronecker
          aliceXOne effectMinusMinus)).re) =
      (-1 / 6 : ℝ) := by
  simp_rw [bellState_contraction]
  norm_num [aliceZOne, aliceXOne, aliceXRowOne,
    effectPlusMinus, effectMinusMinus,
    Matrix.trace, Matrix.mul_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply]

theorem singletonQubitTerm
    (s t : ℂ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) :
    Matrix.trace (bellState * Matrix.kronecker
      (coefficientMatrix s t) (effectMatrix s t)) =
      (1 / 3 : ℂ) := by
  rw [bellState_coefficient_effect]
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [hs, ht] <;> norm_num

theorem lineQubitThreeTermValue
    (s₁ t₁ s₂ t₂ : ℂ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (ht₁ : t₁ = 1 ∨ t₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) (ht₂ : t₂ = 1 ∨ t₂ = -1) :
    Matrix.trace (bellState * Matrix.kronecker aliceZOne aliceZOne) +
      Matrix.trace (bellState * Matrix.kronecker
        (coefficientMatrix s₁ t₁) (effectMatrix s₁ t₁)) +
      Matrix.trace (bellState * Matrix.kronecker
        (coefficientMatrix s₂ t₂) (effectMatrix s₂ t₂)) =
      (7 / 6 : ℂ) := by
  rw [bellState_double_term,
    singletonQubitTerm s₁ t₁ hs₁ ht₁,
    singletonQubitTerm s₂ t₂ hs₂ ht₂]
  norm_num

theorem lineCyclicThreeTermReal :
    (1 : ℝ) -
      (Matrix.trace (bellState * Matrix.kronecker
        aliceXOne aliceXOne)).re +
      (-(Matrix.trace (bellState * Matrix.kronecker
          aliceZOne (effectMatrix 1 (-1)))).re +
        (Matrix.trace (bellState * Matrix.kronecker
          aliceXOne (effectMatrix 1 (-1)))).re) +
      (-(Matrix.trace (bellState * Matrix.kronecker
          (1 : Matrix (Fin 2) (Fin 2) ℂ)
          (effectMatrix (-1) (-1)))).re +
        (Matrix.trace (bellState * Matrix.kronecker
          aliceZOne (effectMatrix (-1) (-1)))).re +
        (Matrix.trace (bellState * Matrix.kronecker
          aliceXOne (effectMatrix (-1) (-1)))).re) =
      (-1 / 6 : ℝ) := by
  simp_rw [bellState_contraction]
  norm_num [aliceZOne, aliceXOne, aliceXRowOne,
    effectMatrix, Matrix.trace, Matrix.mul_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply]

end QuantumBell
