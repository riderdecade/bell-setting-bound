import BellSettingBound.QuantumBellProbability
/-!
The conditional transfer from a strict Bell witness and the three facet
conditions to one behavior that violates the full Bell inequality while
admitting exact common-weight local models after every Bob-setting deletion.
This module does not assert that the required witness or family conditions
have been constructed for all parameters.
-/

namespace QuantumBell

theorem facet_witness_to_all_local_deletions_explicit
    {X A Y : ℕ} (x₀ : Fin X) (yref : Fin Y)
    (F₀ : ℝ) (F : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (hzero : ∀ y u, IsAdditive u →
      (∀ f, ell y f = 0 → u f = 0) →
      ∃ c : ℝ, ∀ f, u f = c * ell y f)
    (hrank : ∀ lam : Fin Y → ℝ,
      IsAdditive (fun f => ∑ y, lam y * negativePart (ell y f)) →
      ∀ y z, lam y = lam z)
    (hF : ∀ f β, F₀ + F (deterministicCoord f β) =
      BellScore g ell f β)
    (hnonzero : ∀ y, ∃ f, ell y f ≠ 0)
    (Q : Behavior X (A + 1) Y 2)
    (hQns : IsNormalizedNoSignaling Q)
    (hQneg : F₀ + F (coordOfBehavior x₀ yref Q) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      IsNormalizedNoSignaling
        (binaryMix ε (saturatingCentroidBehavior g ell) Q) ∧
      ¬ IsLocal (binaryMix ε (saturatingCentroidBehavior g ell) Q) ∧
      ∀ y₀ : Fin Y,
        LocalOn (binaryMix ε (saturatingCentroidBehavior g ell) Q)
          (Finset.univ.erase y₀) := by
  classical
  let f₀ := zeroAlice X A
  let q₀ : SaturatingStrategy g ell :=
    ⟨(f₀, minimizingBob ell f₀),
      minimizingBob_score_zero g ell hbase f₀⟩
  have hne : Nonempty (SaturatingStrategy g ell) := ⟨q₀⟩
  obtain ⟨ε, hε, hε1, hmodels⟩ :=
    all_deletions_positive_affine_models F₀ F g ell hbase hzero
      hrank hF hnonzero (coordOfBehavior x₀ yref Q)
  let p : Behavior X (A + 1) Y 2 :=
    binaryMix ε (saturatingCentroidBehavior g ell) Q
  have hpns : IsNormalizedNoSignaling p :=
    binaryMix_nonsignaling ε _ Q
      (saturatingCentroidBehavior_nonsignaling g ell hne) hQns
  have hpnonlocal : ¬ IsLocal p := by
    intro hpLocal
    have hnonneg := affine_score_nonneg_on_local
      x₀ yref F₀ F g ell hbase hF p hpLocal
    have hneg := binaryMix_strict_Bell_violation
      x₀ yref F₀ F g ell hF hne Q hQneg ε hε
    exact (not_lt_of_ge hnonneg) hneg
  refine ⟨ε, hε, hε1, hpns, hpnonlocal, ?_⟩
  intro y₀
  obtain ⟨w, hwpos, hwsum, hmix⟩ := hmodels y₀
  let t : Behavior X (A + 1) Y 2 :=
    weightedBehavior w
      (fun q : SaturatingStrategy g ell =>
        deterministicBehavior q.1.1 q.1.2)
  have htns : IsNormalizedNoSignaling t := by
    apply weightedBehavior_nonsignaling
    · exact hwsum
    · intro q
      exact deterministicBehavior_nonsignaling q.1.1 q.1.2
  have hpcoord :
      projectCoord y₀ (coordOfBehavior x₀ yref p) =
        ∑ q, w q • saturatingPoint y₀ q := by
    change projectCoord y₀
      (coordOfBehavior x₀ yref
        (binaryMix ε (saturatingCentroidBehavior g ell) Q)) = _
    rw [coordOf_binaryMix, coordOf_saturating_centroid]
    exact hmix
  have htcoord :
      projectCoord y₀ (coordOfBehavior x₀ yref t) =
        ∑ q, w q • saturatingPoint y₀ q := by
    change projectCoord y₀
      (coordOfBehavior x₀ yref
        (weightedBehavior w
          (fun q : SaturatingStrategy g ell =>
            deterministicBehavior q.1.1 q.1.2))) = _
    rw [coordOfBehavior_weighted_sum, map_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_smul, coordOf_deterministicBehavior]
    rfl
  have hcoord : projectCoord y₀ (coordOfBehavior x₀ yref p) =
      projectCoord y₀ (coordOfBehavior x₀ yref t) :=
    hpcoord.trans htcoord.symm
  apply localOn_of_finite_strategy_model
    (Finset.univ.erase y₀) p w
    (fun q : SaturatingStrategy g ell => q.1.1)
    (fun q y => q.1.2 y.1)
  · intro q
    exact le_of_lt (hwpos q)
  · exact hwsum
  · intro x a y hy b
    have hyne : y ≠ y₀ := (Finset.mem_erase.mp hy).1
    have heq := projectCoord_retained_entries_equal
      x₀ yref y₀ p t hpns htns hcoord x a y hyne b
    rw [heq]
    simp [t, weightedBehavior, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, deterministicBehavior]

theorem facet_witness_to_all_local_deletions
    {X A Y : ℕ} (x₀ : Fin X) (yref : Fin Y)
    (F₀ : ℝ) (F : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (hzero : ∀ y u, IsAdditive u →
      (∀ f, ell y f = 0 → u f = 0) →
      ∃ c : ℝ, ∀ f, u f = c * ell y f)
    (hrank : ∀ lam : Fin Y → ℝ,
      IsAdditive (fun f => ∑ y, lam y * negativePart (ell y f)) →
      ∀ y z, lam y = lam z)
    (hF : ∀ f β, F₀ + F (deterministicCoord f β) =
      BellScore g ell f β)
    (hnonzero : ∀ y, ∃ f, ell y f ≠ 0)
    (Q : Behavior X (A + 1) Y 2)
    (hQns : IsNormalizedNoSignaling Q)
    (hQneg : F₀ + F (coordOfBehavior x₀ yref Q) < 0) :
    ∃ p : Behavior X (A + 1) Y 2,
      IsNormalizedNoSignaling p ∧ ¬ IsLocal p ∧
      ∀ y₀ : Fin Y, LocalOn p (Finset.univ.erase y₀) := by
  obtain ⟨ε, _, _, hns, hnonlocal, hdelete⟩ :=
    facet_witness_to_all_local_deletions_explicit
      x₀ yref F₀ F g ell hbase hzero hrank hF hnonzero
      Q hQns hQneg
  exact ⟨binaryMix ε (saturatingCentroidBehavior g ell) Q,
    hns, hnonlocal, hdelete⟩

end QuantumBell
