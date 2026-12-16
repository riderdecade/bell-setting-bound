import BellSettingBound.QuantumBellFacet
/-!
Affine coordinates after deleting one Bob setting. The surviving Bob index
is represented as a subtype, so the deletion is a literal coordinate
projection, with no change to Alice's responses or the remaining Bob model.
-/

namespace QuantumBell

inductive ReducedCoordIndex (X A Y : ℕ) (y₀ : Fin Y) where
  | alice (x : Fin X) (a : {a : Fin (A + 1) // a ≠ 0})
  | bob (y : {y : Fin Y // y ≠ y₀})
  | joint (x : Fin X) (a : {a : Fin (A + 1) // a ≠ 0})
      (y : {y : Fin Y // y ≠ y₀})
  deriving DecidableEq, Fintype

abbrev ReducedCoord (X A Y : ℕ) (y₀ : Fin Y) :=
  ReducedCoordIndex X A Y y₀ → ℝ

theorem affineSpan_top_of_no_affine_annihilator
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Set V) (v₀ : V) (hv₀ : v₀ ∈ T)
    (hzero : ∀ (k : ℝ) (L : V →ₗ[ℝ] ℝ),
      (∀ v ∈ T, k + L v = 0) → k = 0 ∧ L = 0) :
    affineSpan ℝ T = ⊤ := by
  let W := vectorSpan ℝ T
  have hAnn : W.dualAnnihilator = ⊥ := by
    apply (Submodule.eq_bot_iff W.dualAnnihilator).mpr
    intro L hL
    have hvan : ∀ v ∈ T, -L v₀ + L v = 0 := by
      intro v hv
      have hdiff : v - v₀ ∈ W := by
        change v - v₀ ∈ vectorSpan ℝ T
        rw [vectorSpan_eq_span_vsub_set_right ℝ hv₀]
        exact Submodule.subset_span ⟨v, hv, rfl⟩
      have hdiffzero :=
        ((Submodule.mem_dualAnnihilator L).mp hL) (v - v₀) hdiff
      rw [map_sub] at hdiffzero
      linarith
    exact (hzero (-L v₀) L hvan).2
  have hW : W = ⊤ :=
    Submodule.dualAnnihilator_eq_bot_iff.mp hAnn
  exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
    ℝ V V ⟨v₀, hv₀⟩).mpr hW

def retainedIndex {X A Y : ℕ} {y₀ : Fin Y} :
    ReducedCoordIndex X A Y y₀ → CoordIndex X A Y
  | .alice x a => .alice x a
  | .bob y => .bob y.1
  | .joint x a y => .joint x a y.1

def projectCoord {X A Y : ℕ} (y₀ : Fin Y) :
    BinaryCoord X A Y →ₗ[ℝ] ReducedCoord X A Y y₀ where
  toFun v j := v (retainedIndex j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projectCoord_surjective {X A Y : ℕ} (y₀ : Fin Y) :
    Function.Surjective (projectCoord (X := X) (A := A) y₀) := by
  classical
  intro u
  let v : BinaryCoord X A Y := fun
    | .alice x a => u (.alice x a)
    | .bob y => if hy : y ≠ y₀ then u (.bob ⟨y, hy⟩) else 0
    | .joint x a y =>
        if hy : y ≠ y₀ then u (.joint x a ⟨y, hy⟩) else 0
  refine ⟨v, ?_⟩
  funext j
  cases j with
  | alice x a => rfl
  | bob y => simp [projectCoord, retainedIndex, v, y.property]
  | joint x a y => simp [projectCoord, retainedIndex, v, y.property]

theorem projectCoord_singleBob_eq_zeroBob
    {X A Y : ℕ} (y₀ : Fin Y)
    (f : Fin X → Fin (A + 1)) :
    projectCoord y₀ (deterministicCoord f (singleBob y₀)) =
      projectCoord y₀ (deterministicCoord f (zeroBob Y)) := by
  funext j
  cases j with
  | alice x a =>
      rfl
  | bob y =>
      simp [projectCoord, retainedIndex, deterministicCoord,
        singleBob, zeroBob, y.property]
  | joint x a y =>
      simp [projectCoord, retainedIndex, deterministicCoord,
        singleBob, zeroBob, y.property]

theorem projectCoord_retained_entries_equal
    {X A Y : ℕ} (x₀ : Fin X) (yref y₀ : Fin Y)
    (p q : Behavior X (A + 1) Y 2)
    (hp : IsNormalizedNoSignaling p)
    (hq : IsNormalizedNoSignaling q)
    (hcoord : projectCoord y₀ (coordOfBehavior x₀ yref p) =
      projectCoord y₀ (coordOfBehavior x₀ yref q))
    (x : Fin X) (a : Fin (A + 1)) (y : Fin Y)
    (hy : y ≠ y₀) (b : Fin 2) :
    p x a y b = q x a y b := by
  have hnonzero (c : Fin (A + 1)) (hc : c ≠ 0) (b : Fin 2) :
      p x c y b = q x c y b := by
    have hjoint := congrFun hcoord
      (ReducedCoordIndex.joint x ⟨c, hc⟩ ⟨y, hy⟩)
    change p x c y 1 = q x c y 1 at hjoint
    have hAlice := congrFun hcoord
      (ReducedCoordIndex.alice x ⟨c, hc⟩)
    change (∑ b : Fin 2, p x c yref b) =
      ∑ b : Fin 2, q x c yref b at hAlice
    have hmarg : (∑ b : Fin 2, p x c y b) =
        ∑ b : Fin 2, q x c y b := by
      rw [hp.2.1 x c y yref, hq.2.1 x c y yref]
      exact hAlice
    by_cases hb : b = 1
    · subst b
      exact hjoint
    · have hb0 : b = 0 := by fin_cases b <;> simp_all
      subst b
      simp only [Fin.sum_univ_two] at hmarg
      linarith
  have hsum1 : (∑ c : Fin (A + 1), p x c y 1) =
      ∑ c : Fin (A + 1), q x c y 1 := by
    have hBob := congrFun hcoord
      (ReducedCoordIndex.bob ⟨y, hy⟩)
    change (∑ c : Fin (A + 1), p x₀ c y 1) =
      ∑ c : Fin (A + 1), q x₀ c y 1 at hBob
    rw [hp.2.2 x x₀ y 1, hq.2.2 x x₀ y 1]
    exact hBob
  have hsum0 : (∑ c : Fin (A + 1), p x c y 0) =
      ∑ c : Fin (A + 1), q x c y 0 := by
    have hpNorm : (∑ c : Fin (A + 1), p x c y 0) +
        (∑ c : Fin (A + 1), p x c y 1) = 1 := by
      simpa only [Fin.sum_univ_two, Finset.sum_add_distrib] using hp.1 x y
    have hqNorm : (∑ c : Fin (A + 1), q x c y 0) +
        (∑ c : Fin (A + 1), q x c y 1) = 1 := by
      simpa only [Fin.sum_univ_two, Finset.sum_add_distrib] using hq.1 x y
    linarith
  by_cases ha : a = 0
  · subst a
    have hother :
        (∑ c ∈ (Finset.univ : Finset (Fin (A + 1))).erase 0,
          p x c y b) =
        (∑ c ∈ (Finset.univ : Finset (Fin (A + 1))).erase 0,
          q x c y b) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact hnonzero c (Finset.ne_of_mem_erase hc) b
    have hpDecomp := (Finset.univ : Finset (Fin (A + 1))).sum_erase_add
      (fun c => p x c y b) (Finset.mem_univ (0 : Fin (A + 1)))
    have hqDecomp := (Finset.univ : Finset (Fin (A + 1))).sum_erase_add
      (fun c => q x c y b) (Finset.mem_univ (0 : Fin (A + 1)))
    have hsum : (∑ c : Fin (A + 1), p x c y b) =
        ∑ c : Fin (A + 1), q x c y b := by
      by_cases hb : b = 0
      · subst b
        exact hsum0
      · have hb1 : b = 1 := by fin_cases b <;> simp_all
        subst b
        exact hsum1
    linarith [hsum]
  · exact hnonzero a ha b

theorem reduced_affine_annihilator_zero
    {X A Y : ℕ} (y₀ : Fin Y)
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
    (hnonzero : ∃ f, ell y₀ f ≠ 0)
    (H₀ : ℝ) (H : ReducedCoord X A Y y₀ →ₗ[ℝ] ℝ)
    (hvan : ∀ f β, BellScore g ell f β = 0 →
      H₀ + H (projectCoord y₀ (deterministicCoord f β)) = 0) :
    H₀ = 0 ∧ H = 0 := by
  let lift : BinaryCoord X A Y →ₗ[ℝ] ℝ := H.comp (projectCoord y₀)
  have hvanLift : ∀ f β, BellScore g ell f β = 0 →
      H₀ + lift (deterministicCoord f β) = 0 := by
    intro f β hsat
    exact hvan f β hsat
  obtain ⟨c, hc₀, hcL⟩ :=
    affine_facet_annihilator y₀ F₀ F g ell hbase hzero hrank hF
      H₀ lift hvanLift
  obtain ⟨f, hf⟩ := hnonzero
  have hFdiff :
      F (deterministicCoord f (singleBob y₀)) -
        F (deterministicCoord f (zeroBob Y)) = ell y₀ f := by
    have h1 := hF f (singleBob y₀)
    have h0 := hF f (zeroBob Y)
    have hd := bellScore_singleBob_sub_zeroBob g ell f y₀
    linarith
  have hLift1 := LinearMap.congr_fun hcL
    (deterministicCoord f (singleBob y₀))
  have hLift0 := LinearMap.congr_fun hcL
    (deterministicCoord f (zeroBob Y))
  change H (projectCoord y₀ (deterministicCoord f (singleBob y₀))) =
    c * F (deterministicCoord f (singleBob y₀)) at hLift1
  change H (projectCoord y₀ (deterministicCoord f (zeroBob Y))) =
    c * F (deterministicCoord f (zeroBob Y)) at hLift0
  have hc : c = 0 := by
    rw [projectCoord_singleBob_eq_zeroBob y₀ f] at hLift1
    have hce : c * ell y₀ f = 0 := by
      calc
        c * ell y₀ f = c *
            (F (deterministicCoord f (singleBob y₀)) -
              F (deterministicCoord f (zeroBob Y))) := by rw [hFdiff]
        _ = c * F (deterministicCoord f (singleBob y₀)) -
              c * F (deterministicCoord f (zeroBob Y)) := by ring
        _ = 0 := by rw [← hLift1, ← hLift0]; ring
    exact (mul_eq_zero.mp hce).resolve_right hf
  constructor
  · simpa [hc] using hc₀
  · apply LinearMap.ext
    intro v
    obtain ⟨u, rfl⟩ := projectCoord_surjective y₀ v
    have hu := LinearMap.congr_fun hcL u
    change H (projectCoord y₀ u) = c * F u at hu
    simpa [hc] using hu

def SaturatingStrategy {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ) :=
  {q : (Fin X → Fin (A + 1)) × (Fin Y → Fin 2) //
    BellScore g ell q.1 q.2 = 0}

noncomputable instance saturatingStrategyFintype {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ) :
    Fintype (SaturatingStrategy g ell) := by
  classical
  unfold SaturatingStrategy
  infer_instance

def saturatingPoint {X A Y : ℕ} (y₀ : Fin Y)
    {g : (Fin X → Fin (A + 1)) → ℝ}
    {ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ}
    (q : SaturatingStrategy g ell) : ReducedCoord X A Y y₀ :=
  projectCoord y₀ (deterministicCoord q.1.1 q.1.2)

theorem saturating_projection_affineSpan_top
    {X A Y : ℕ} (y₀ : Fin Y)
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
    (hnonzero : ∃ f, ell y₀ f ≠ 0) :
    affineSpan ℝ (Set.range (saturatingPoint y₀ (g := g) (ell := ell))) =
      ⊤ := by
  let f₀ := zeroAlice X A
  let q₀ : SaturatingStrategy g ell :=
    ⟨(f₀, minimizingBob ell f₀),
      minimizingBob_score_zero g ell hbase f₀⟩
  apply affineSpan_top_of_no_affine_annihilator
    (Set.range (saturatingPoint y₀ (g := g) (ell := ell)))
    (saturatingPoint y₀ q₀) ⟨q₀, rfl⟩
  intro k L hvan
  apply reduced_affine_annihilator_zero y₀ F₀ F g ell
    hbase hzero hrank hF hnonzero k L
  intro f β hsat
  let q : SaturatingStrategy g ell := ⟨(f, β), hsat⟩
  exact hvan (saturatingPoint y₀ q) ⟨q, rfl⟩

theorem saturating_projection_affine_combination
    {X A Y : ℕ} (y₀ : Fin Y)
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
    (hnonzero : ∃ f, ell y₀ f ≠ 0)
    (v : ReducedCoord X A Y y₀) :
    ∃ a : SaturatingStrategy g ell → ℝ,
      (∑ q, a q) = 1 ∧
      v = ∑ q, a q • saturatingPoint y₀ q := by
  classical
  have htop := saturating_projection_affineSpan_top y₀ F₀ F g ell
    hbase hzero hrank hF hnonzero
  have hv : v ∈ affineSpan ℝ
      (Set.range (saturatingPoint y₀ (g := g) (ell := ell))) := by
    rw [htop]
    trivial
  obtain ⟨a, ha, hvEq⟩ :=
    eq_affineCombination_of_mem_affineSpan_of_fintype hv
  refine ⟨a, ha, ?_⟩
  simpa only [Finset.affineCombination_eq_linear_combination
    Finset.univ (saturatingPoint y₀ (g := g) (ell := ell)) a ha]
    using hvEq

end QuantumBell
