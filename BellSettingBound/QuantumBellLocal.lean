import BellSettingBound.QuantumBellAffine
/-!
Closure and elementary witnesses for the common-distribution definition of
Bell locality. All statements retain the full Alice response function and
one Bob response function on the entire retained setting subset.
-/

namespace QuantumBell

open scoped ComplexOrder

theorem deterministic_localOn
    {X A Y B : ℕ} (f : Fin X → Fin A) (g : Fin Y → Fin B)
    (S : Finset (Fin Y)) :
    LocalOn (deterministicBehavior f g) S := by
  classical
  let gS : {y : Fin Y // y ∈ S} → Fin B := fun y => g y.1
  refine ⟨fun f' g' => if f' = f then if g' = gS then 1 else 0 else 0, ?_, ?_, ?_⟩
  · intro f' g'
    positivity
  · simp [gS]
  · intro x a y hy b
    change (if f x = a ∧ g y = b then (1 : ℝ) else 0) = _
    calc
      (if f x = a ∧ g y = b then (1 : ℝ) else 0) =
          ∑ f' : Fin X → Fin A, ∑ g' : {y : Fin Y // y ∈ S} → Fin B,
            if f' = f then
              if g' = gS then
                (if f x = a ∧ g y = b then (1 : ℝ) else 0)
              else 0
            else 0 := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f' _
        apply Finset.sum_congr rfl
        intro g' _
        by_cases hf : f' = f
        · subst f'
          by_cases hg : g' = gS
          · subst g'
            simp [gS]
          · simp [hg]
        · simp [hf]

theorem localOn_convex
    {X A Y B : ℕ} (p q : Behavior X A Y B)
    (S : Finset (Fin Y)) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : LocalOn p S) (hq : LocalOn q S) :
    LocalOn (fun x a y b => t * p x a y b + (1 - t) * q x a y b) S := by
  classical
  obtain ⟨w, hw0, hw1, hw⟩ := hp
  obtain ⟨v, hv0, hv1, hv⟩ := hq
  refine ⟨fun f g => t * w f g + (1 - t) * v f g, ?_, ?_, ?_⟩
  · intro f g
    exact add_nonneg (mul_nonneg ht0 (hw0 f g))
      (mul_nonneg (sub_nonneg.mpr ht1) (hv0 f g))
  · calc
      (∑ f, ∑ g, (t * w f g + (1 - t) * v f g)) =
          t * (∑ f, ∑ g, w f g) +
            (1 - t) * (∑ f, ∑ g, v f g) := by
              simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 1 := by rw [hw1, hv1]; ring
  · intro x a y hy b
    change t * p x a y b + (1 - t) * q x a y b = _
    rw [hw x a y hy b, hv x a y hy b]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro g _
    split_ifs <;> ring

theorem deterministic_quantum
    {X A Y B : ℕ} (f : Fin X → Fin A) (g : Fin Y → Fin B) :
    IsQuantum (deterministicBehavior f g) := by
  classical
  let ρ : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ := 1
  let M : Fin X → Fin A → Matrix (Fin 1) (Fin 1) ℂ :=
    fun x a => if f x = a then 1 else 0
  let N : Fin Y → Fin B → Matrix (Fin 1) (Fin 1) ℂ :=
    fun y b => if g y = b then 1 else 0
  refine ⟨1, 1, by omega, by omega, ρ, M, N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.PosSemidef.one
  · simp [ρ, Matrix.trace]
  · intro x a
    by_cases h : f x = a
    · simpa [M, h] using
        (Matrix.PosSemidef.one :
          Matrix.PosSemidef (1 : Matrix (Fin 1) (Fin 1) ℂ))
    · simpa [M, h] using
        (Matrix.PosSemidef.zero :
          Matrix.PosSemidef (0 : Matrix (Fin 1) (Fin 1) ℂ))
  · intro y b
    by_cases h : g y = b
    · simpa [N, h] using
        (Matrix.PosSemidef.one :
          Matrix.PosSemidef (1 : Matrix (Fin 1) (Fin 1) ℂ))
    · simpa [N, h] using
        (Matrix.PosSemidef.zero :
          Matrix.PosSemidef (0 : Matrix (Fin 1) (Fin 1) ℂ))
  · intro x
    simp [M]
  · intro y
    simp [N]
  · intro x a y b
    by_cases hfa : f x = a <;> by_cases hgb : g y = b <;>
      simp [deterministicBehavior, ρ, M, N, hfa, hgb,
        Matrix.trace, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]

def univBobResponse {Y B : ℕ}
    (g : {y : Fin Y // y ∈ (Finset.univ : Finset (Fin Y))} → Fin B) :
    Fin Y → Fin B :=
  fun y => g ⟨y, Finset.mem_univ y⟩

theorem local_weighted_deterministic_decomposition
    {X A Y B : ℕ} (p : Behavior X A Y B) (hp : IsLocal p) :
    ∃ w : (Fin X → Fin A) →
        ({y : Fin Y // y ∈ (Finset.univ : Finset (Fin Y))} → Fin B) → ℝ,
      (∀ f g, 0 ≤ w f g) ∧
      (∑ f, ∑ g, w f g) = 1 ∧
      p = ∑ f, ∑ g, w f g •
        deterministicBehavior f (univBobResponse g) := by
  classical
  obtain ⟨w, hw0, hw1, hw⟩ := hp
  refine ⟨w, hw0, hw1, ?_⟩
  funext x a y b
  have heq := hw x a y (Finset.mem_univ y) b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    deterministicBehavior, univBobResponse]
  exact heq

theorem linear_nonneg_on_local
    {X A Y B : ℕ} (L : Behavior X A Y B →ₗ[ℝ] ℝ)
    (hL : ∀ (f : Fin X → Fin A) (g : Fin Y → Fin B),
      0 ≤ L (deterministicBehavior f g))
    (p : Behavior X A Y B) (hp : IsLocal p) :
    0 ≤ L p := by
  obtain ⟨w, hw0, _, hpEq⟩ :=
    local_weighted_deterministic_decomposition p hp
  rw [hpEq]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_nonneg
  intro f _
  apply Finset.sum_nonneg
  intro g _
  exact mul_nonneg (hw0 f g) (hL f (univBobResponse g))

end QuantumBell
