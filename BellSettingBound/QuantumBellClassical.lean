import BellSettingBound.QuantumBellTransfer
/-!
Finite shared-classical-register quantum realization. A probability
distribution over deterministic Alice/Bob strategies is stored on the
diagonal of a bipartite state; POVMs are diagonal response selectors.
-/

namespace QuantumBell

open scoped ComplexOrder

theorem finite_classical_quantum
    {X A Y B : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℝ) (f : ι → Fin X → Fin A)
    (g : ι → Fin Y → Fin B)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1) :
    IsQuantum (weightedBehavior w
      (fun i => deterministicBehavior (f i) (g i))) := by
  classical
  let d := Fintype.card ι
  let e : Fin d ≃ ι := (Fintype.equivFin ι).symm
  let ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.diagonal (fun ij =>
      if ij.1 = ij.2 then (w (e ij.1) : ℂ) else 0)
  let M : Fin X → Fin A → Matrix (Fin d) (Fin d) ℂ :=
    fun x a => Matrix.diagonal (fun i =>
      if f (e i) x = a then 1 else 0)
  let N : Fin Y → Fin B → Matrix (Fin d) (Fin d) ℂ :=
    fun y b => Matrix.diagonal (fun i =>
      if g (e i) y = b then 1 else 0)
  refine ⟨d, d, ?_, ?_, ρ, M, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Fintype.card_pos_iff.mpr inferInstance
  · exact Fintype.card_pos_iff.mpr inferInstance
  · apply Matrix.PosSemidef.diagonal
    intro ij
    by_cases h : ij.1 = ij.2
    · simp [h, hw]
    · simp [h]
  · simp [ρ, Matrix.trace, Fintype.sum_prod_type]
    have he : (∑ i : Fin d, w (e i)) = 1 := by
      rw [Fintype.sum_equiv e (fun i => w (e i)) w (fun i => rfl)]
      exact hsum
    exact_mod_cast he
  · intro x a
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases h : f (e i) x = a <;> simp [h]
  · intro y b
    apply Matrix.PosSemidef.diagonal
    intro i
    by_cases h : g (e i) y = b <;> simp [h]
  · intro x
    ext i j
    simp [M, Matrix.diagonal_apply, Matrix.one_apply]
  · intro y
    ext i j
    simp [N, Matrix.diagonal_apply, Matrix.one_apply]
  · intro x a y b
    simp [weightedBehavior, deterministicBehavior, ρ, M, N,
      Matrix.trace, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Fintype.sum_prod_type]
    have he :
        (∑ i : Fin d, (↑(if f (e i) x = a ∧ g (e i) y = b then
            w (e i) else 0 : ℝ) : ℂ)) =
        ∑ i : ι, (↑(if f i x = a ∧ g i y = b then w i else 0 : ℝ) : ℂ) :=
      Fintype.sum_equiv e _ _ (fun i => rfl)
    rw [← he]
    symm
    apply Finset.sum_congr rfl
    intro i hi
    have hterm (j : Fin d) :
        (if g (e j) y = b then if f (e i) x = a then
          if i = j then (w (e i) : ℂ) else 0 else 0 else 0) =
        if j = i then (if f (e i) x = a ∧ g (e i) y = b then
          (w (e i) : ℂ) else 0) else 0 := by
      by_cases hij : i = j
      · subst j
        by_cases ha : f (e i) x = a <;>
          by_cases hb : g (e i) y = b <;> simp [ha, hb]
      · simp [hij, eq_comm]
    simp_rw [hterm]
    by_cases h : f (e i) x = a ∧ g (e i) y = b <;> simp [h]

theorem saturatingCentroidBehavior_quantum
    {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hne : Nonempty (SaturatingStrategy g ell)) :
    IsQuantum (saturatingCentroidBehavior g ell) := by
  unfold saturatingCentroidBehavior
  apply finite_classical_quantum
  · intro q
    positivity
  · exact uniform_saturating_weights_sum g ell hne

end QuantumBell
