import BellSettingBound.QuantumBellMixing
/-!
Push forward an arbitrary finite strategy-index distribution to the exact
function-pair weight type in `LocalOn`. Duplicate deterministic responses are
combined by summing their weights.
-/

namespace QuantumBell

theorem finite_weight_pushforward_sum
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (r : ι → κ) (wt : ι → ℝ) (z : κ → ℝ) :
    (∑ k : κ, (∑ i : ι, if r i = k then wt i else 0) * z k) =
      ∑ i : ι, wt i * z (r i) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem localOn_of_finite_strategy_model
    {X A Y B : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (Fin Y)) (p : Behavior X A Y B)
    (wt : ι → ℝ)
    (f : ι → Fin X → Fin A)
    (g : ι → {y : Fin Y // y ∈ S} → Fin B)
    (hwt : ∀ i, 0 ≤ wt i)
    (hsum : (∑ i, wt i) = 1)
    (hmodel : ∀ x a y (hy : y ∈ S) b,
      p x a y b =
        ∑ i, wt i *
          (if f i x = a ∧ g i ⟨y, hy⟩ = b then (1 : ℝ) else 0)) :
    LocalOn p S := by
  classical
  let r : ι → (Fin X → Fin A) ×
      ({y : Fin Y // y ∈ S} → Fin B) := fun i => (f i, g i)
  let w : (Fin X → Fin A) →
      ({y : Fin Y // y ∈ S} → Fin B) → ℝ :=
    fun f' g' => ∑ i, if r i = (f', g') then wt i else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro f' g'
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> [exact hwt i; exact le_refl 0]
  · have hpush := finite_weight_pushforward_sum r wt (fun _ => (1 : ℝ))
    simp only [mul_one] at hpush
    change (∑ f', ∑ g', ∑ i,
      if r i = (f', g') then wt i else 0) = 1
    have hprod :
        (∑ f', ∑ g', ∑ i,
          if r i = (f', g') then wt i else 0) =
        ∑ pair, ∑ i, if r i = pair then wt i else 0 := by
      exact (Fintype.sum_prod_type
        (fun pair : (Fin X → Fin A) ×
          ({y : Fin Y // y ∈ S} → Fin B) =>
            ∑ i, if r i = pair then wt i else 0)).symm
    rw [hprod]
    exact hpush.trans hsum
  · intro x a y hy b
    let z : ((Fin X → Fin A) ×
        ({y : Fin Y // y ∈ S} → Fin B)) → ℝ :=
      fun pair =>
        if pair.1 x = a ∧ pair.2 ⟨y, hy⟩ = b then 1 else 0
    have hpush := finite_weight_pushforward_sum r wt z
    have hm := hmodel x a y hy b
    change p x a y b = ∑ f', ∑ g', w f' g' *
      (if f' x = a ∧ g' ⟨y, hy⟩ = b then (1 : ℝ) else 0)
    rw [hm]
    have hprod :
        (∑ f', ∑ g', w f' g' *
          (if f' x = a ∧ g' ⟨y, hy⟩ = b then (1 : ℝ) else 0)) =
        ∑ pair, (∑ i, if r i = pair then wt i else 0) * z pair := by
      exact (Fintype.sum_prod_type
        (fun pair : (Fin X → Fin A) ×
          ({y : Fin Y // y ∈ S} → Fin B) =>
            (∑ i, if r i = pair then wt i else 0) * z pair)).symm
    rw [hprod]
    exact hpush.symm

end QuantumBell
