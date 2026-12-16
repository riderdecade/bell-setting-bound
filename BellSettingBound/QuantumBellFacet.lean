import BellSettingBound.QuantumBellLocal
/-!
The affine-coordinate ingredients of the facet argument. An additive function
of Alice's deterministic string is a constant plus one contribution per
Alice setting. This is the exact function class used in the Bell inequality's
annihilator criterion.
-/

namespace QuantumBell

def IsAdditive {X A : ℕ}
    (h : (Fin X → Fin (A + 1)) → ℝ) : Prop :=
  ∃ (c : ℝ) (u : Fin X → Fin (A + 1) → ℝ),
    ∀ f, h f = c + ∑ x, u x (f x)

theorem IsAdditive.neg {X A : ℕ}
    {h : (Fin X → Fin (A + 1)) → ℝ}
    (hh : IsAdditive h) :
    IsAdditive (fun f => -h f) := by
  obtain ⟨c, u, hu⟩ := hh
  refine ⟨-c, fun x a => -u x a, ?_⟩
  intro f
  change -h f = -c + ∑ x, -u x (f x)
  rw [hu]
  simp [Finset.sum_neg_distrib]
  ring

theorem IsAdditive.add {X A : ℕ}
    {h k : (Fin X → Fin (A + 1)) → ℝ}
    (hh : IsAdditive h) (hk : IsAdditive k) :
    IsAdditive (fun f => h f + k f) := by
  obtain ⟨c, u, hu⟩ := hh
  obtain ⟨d, v, hv⟩ := hk
  refine ⟨c + d, fun x a => u x a + v x a, ?_⟩
  intro f
  change h f + k f = c + d + ∑ x, (u x (f x) + v x (f x))
  rw [hu, hv]
  simp [Finset.sum_add_distrib]
  ring

theorem IsAdditive.congr {X A : ℕ}
    {h k : (Fin X → Fin (A + 1)) → ℝ}
    (hh : IsAdditive h) (heq : ∀ f, h f = k f) :
    IsAdditive k := by
  obtain ⟨c, u, hu⟩ := hh
  exact ⟨c, u, fun f => (heq f).symm.trans (hu f)⟩

theorem deterministicCoord_zeroBob_expansion
    {X A Y : ℕ} (f : Fin X → Fin (A + 1)) :
    deterministicCoord f (zeroBob Y) =
      ∑ x : Fin X,
        ∑ a : {a : Fin (A + 1) // a ≠ 0},
          (if f x = a.1 then (1 : ℝ) else 0) •
            (Pi.single (CoordIndex.alice x a) (1 : ℝ) :
              BinaryCoord X A Y) := by
  classical
  funext i
  cases i with
  | alice z c =>
      simp [deterministicCoord, Finset.sum_apply, Pi.smul_apply,
        ite_apply, Pi.single_apply, ite_and,
        Finset.sum_ite_eq', eq_comm]
      rw [Finset.sum_eq_single z]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro a _ hne
          simp [hne.symm]
        · simp
      · intro x _ hne
        simp [hne.symm]
      · simp
  | bob z =>
      simp [deterministicCoord, zeroBob, Finset.sum_apply,
        Pi.smul_apply, ite_apply, Pi.single_apply]
  | joint z c y =>
      simp [deterministicCoord, zeroBob, Finset.sum_apply,
        Pi.smul_apply, ite_apply, Pi.single_apply]

theorem affineBaseline_additive
    {X A Y : ℕ} (k : ℝ)
    (L : BinaryCoord X A Y →ₗ[ℝ] ℝ) :
    IsAdditive (affineBaseline k L) := by
  classical
  refine ⟨k, (fun x a =>
    ∑ c : {c : Fin (A + 1) // c ≠ 0},
      if a = c.1 then
        L (Pi.single (CoordIndex.alice x c) (1 : ℝ))
      else 0), ?_⟩
  intro f
  simp only [affineBaseline, deterministicCoord_zeroBob_expansion,
    map_sum, map_smul, smul_eq_mul, ite_mul, one_mul, zero_mul]

theorem deterministicCoord_bob_increment_expansion
    {X A Y : ℕ} (f : Fin X → Fin (A + 1)) (y : Fin Y) :
    deterministicCoord f (singleBob y) -
      deterministicCoord f (zeroBob Y) =
        (Pi.single (CoordIndex.bob y) (1 : ℝ) : BinaryCoord X A Y) +
        ∑ x : Fin X,
          ∑ a : {a : Fin (A + 1) // a ≠ 0},
            (if f x = a.1 then (1 : ℝ) else 0) •
              (Pi.single (CoordIndex.joint x a y) (1 : ℝ) :
                BinaryCoord X A Y) := by
  classical
  funext i
  cases i with
  | alice z c =>
      simp [deterministicCoord, Finset.sum_apply, Pi.smul_apply,
        ite_apply, Pi.single_apply]
  | bob z =>
      simp [deterministicCoord, singleBob, zeroBob,
        Finset.sum_apply, Pi.smul_apply, ite_apply,
        Pi.single_apply]
  | joint z c w =>
      by_cases hwy : w = y
      · subst w
        simp [deterministicCoord, singleBob, zeroBob,
          Finset.sum_apply, Pi.smul_apply, ite_apply,
          Pi.single_apply, ite_and]
        rw [Finset.sum_eq_single z]
        · rw [Finset.sum_eq_single c]
          · simp
          · intro a _ hne
            simp [hne.symm]
          · simp
        · intro x _ hne
          simp [hne.symm]
        · simp
      · simp [deterministicCoord, singleBob, zeroBob,
          Finset.sum_apply, Pi.smul_apply, ite_apply,
          Pi.single_apply, hwy]

theorem affineBobCoefficient_additive
    {X A Y : ℕ} (L : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (y : Fin Y) :
    IsAdditive (fun f => affineBobCoefficient L f y) := by
  classical
  refine ⟨L (Pi.single (CoordIndex.bob y) (1 : ℝ)),
    (fun x a =>
      ∑ c : {c : Fin (A + 1) // c ≠ 0},
        if a = c.1 then
          L (Pi.single (CoordIndex.joint x c y) (1 : ℝ))
        else 0), ?_⟩
  intro f
  simp only [affineBobCoefficient,
    deterministicCoord_bob_increment_expansion,
    map_add, map_sum, map_smul, smul_eq_mul,
    ite_mul, one_mul, zero_mul]

noncomputable def negativePart (r : ℝ) : ℝ := if r < 0 then r else 0

noncomputable def minimizingBob {X A Y : ℕ}
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (f : Fin X → Fin (A + 1)) : Fin Y → Fin 2 :=
  fun y => if ell y f < 0 then 1 else 0

def bobSetAt {Y : ℕ} (β : Fin Y → Fin 2)
    (y : Fin Y) (b : Fin 2) : Fin Y → Fin 2 :=
  fun z => if z = y then b else β z

def BellScore {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (f : Fin X → Fin (A + 1)) (β : Fin Y → Fin 2) : ℝ :=
  g f + ∑ y, if β y = 1 then ell y f else 0

theorem bellScore_singleBob_sub_zeroBob
    {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (f : Fin X → Fin (A + 1)) (y : Fin Y) :
    BellScore g ell f (singleBob y) -
      BellScore g ell f (zeroBob Y) = ell y f := by
  simp [BellScore, singleBob, zeroBob]

theorem negativePart_le_bobTerm (r : ℝ) (b : Fin 2) :
    negativePart r ≤ if b = 1 then r else 0 := by
  fin_cases b <;> by_cases hr : r < 0 <;>
    simp [negativePart, hr] <;> linarith

theorem bellScore_nonneg
    {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (f : Fin X → Fin (A + 1)) (β : Fin Y → Fin 2) :
    0 ≤ BellScore g ell f β := by
  have hsum : (∑ y, negativePart (ell y f)) ≤
      ∑ y, if β y = 1 then ell y f else 0 := by
    apply Finset.sum_le_sum
    intro y _
    exact negativePart_le_bobTerm (ell y f) (β y)
  rw [BellScore, hbase f]
  linarith

theorem minimizingBob_term {X A Y : ℕ}
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (f : Fin X → Fin (A + 1)) (y : Fin Y) :
    (if minimizingBob ell f y = 1 then ell y f else 0) =
      negativePart (ell y f) := by
  by_cases h : ell y f < 0 <;>
    simp [minimizingBob, negativePart, h]

theorem minimizingBob_score_zero {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (f : Fin X → Fin (A + 1)) :
    BellScore g ell f (minimizingBob ell f) = 0 := by
  simp only [BellScore, minimizingBob_term, hbase f]
  ring

theorem bobSetAt_score_zero {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (f : Fin X → Fin (A + 1)) (y : Fin Y)
    (hy : ell y f = 0) (b : Fin 2) :
    BellScore g ell f (bobSetAt (minimizingBob ell f) y b) = 0 := by
  have hterm (z : Fin Y) :
      (if bobSetAt (minimizingBob ell f) y b z = 1 then ell z f else 0) =
        negativePart (ell z f) := by
    by_cases hzy : z = y
    · subst z
      simp [bobSetAt, hy, negativePart]
    · simp [bobSetAt, hzy, minimizingBob_term]
  simp only [BellScore, hterm, hbase f]
  ring

theorem annihilator_coefficient_zero
    {X A Y : ℕ}
    (g k : (Fin X → Fin (A + 1)) → ℝ)
    (ell h : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (hvan : ∀ f β, BellScore g ell f β = 0 →
      BellScore k h f β = 0)
    (f : Fin X → Fin (A + 1)) (y : Fin Y)
    (hy : ell y f = 0) : h y f = 0 := by
  let β := minimizingBob ell f
  have h0 : BellScore k h f (bobSetAt β y 0) = 0 :=
    hvan f _ (bobSetAt_score_zero g ell hbase f y hy 0)
  have h1 : BellScore k h f (bobSetAt β y 1) = 0 :=
    hvan f _ (bobSetAt_score_zero g ell hbase f y hy 1)
  have hterm (z : Fin Y) :
      (if bobSetAt β y 1 z = 1 then h z f else 0) =
        (if bobSetAt β y 0 z = 1 then h z f else 0) +
          (if z = y then h y f else 0) := by
    by_cases hzy : z = y
    · subst z
      simp [bobSetAt]
    · simp [bobSetAt, hzy]
  have hdiff :
      BellScore k h f (bobSetAt β y 1) =
        BellScore k h f (bobSetAt β y 0) + h y f := by
    simp only [BellScore, hterm]
    rw [Finset.sum_add_distrib]
    simp
    ring
  linarith

theorem annihilator_baseline_eq
    {X A Y : ℕ}
    (g k : (Fin X → Fin (A + 1)) → ℝ)
    (ell h : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (hvan : ∀ f β, BellScore g ell f β = 0 →
      BellScore k h f β = 0)
    (lam : Fin Y → ℝ)
    (hlam : ∀ y f, h y f = lam y * ell y f) :
    ∀ f, k f = -∑ y, lam y * negativePart (ell y f) := by
  intro f
  have hmin : BellScore k h f (minimizingBob ell f) = 0 :=
    hvan f _ (minimizingBob_score_zero g ell hbase f)
  have hterm (y : Fin Y) :
      (if minimizingBob ell f y = 1 then h y f else 0) =
        lam y * negativePart (ell y f) := by
    by_cases hr : ell y f < 0
    · simp [minimizingBob, negativePart, hr, hlam]
    · simp [minimizingBob, negativePart, hr]
  simp only [BellScore, hterm] at hmin
  linarith

theorem abstract_facet_annihilator
    {X A Y : ℕ}
    (g k : (Fin X → Fin (A + 1)) → ℝ)
    (ell h : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (hzero : ∀ y u, IsAdditive u →
      (∀ f, ell y f = 0 → u f = 0) →
      ∃ c : ℝ, ∀ f, u f = c * ell y f)
    (hrank : ∀ lam : Fin Y → ℝ,
      IsAdditive (fun f => ∑ y, lam y * negativePart (ell y f)) →
      ∀ y z, lam y = lam z)
    (hk : IsAdditive k) (hh : ∀ y, IsAdditive (h y))
    (y₀ : Fin Y)
    (hvan : ∀ f β, BellScore g ell f β = 0 →
      BellScore k h f β = 0) :
    ∃ c : ℝ, ∀ f β,
      BellScore k h f β = c * BellScore g ell f β := by
  classical
  have hprop (y : Fin Y) :
      ∃ c : ℝ, ∀ f, h y f = c * ell y f :=
    hzero y (h y) (hh y)
      (fun f hy => annihilator_coefficient_zero g k ell h hbase hvan f y hy)
  let lam : Fin Y → ℝ := fun y => Classical.choose (hprop y)
  have hlam (y : Fin Y) (f : Fin X → Fin (A + 1)) :
      h y f = lam y * ell y f :=
    Classical.choose_spec (hprop y) f
  have hkbase :=
    annihilator_baseline_eq g k ell h hbase hvan lam hlam
  have hweighted :
      IsAdditive (fun f => ∑ y, lam y * negativePart (ell y f)) :=
    IsAdditive.congr (IsAdditive.neg hk) (by
      intro f
      have hf := hkbase f
      linarith)
  have hconst (y : Fin Y) : lam y = lam y₀ :=
    hrank lam hweighted y y₀
  refine ⟨lam y₀, ?_⟩
  intro f β
  change k f + (∑ y, if β y = 1 then h y f else 0) =
    lam y₀ * (g f + ∑ y, if β y = 1 then ell y f else 0)
  rw [hkbase f]
  have hsum :
      (∑ y, if β y = 1 then h y f else 0) =
        ∑ y, lam y * (if β y = 1 then ell y f else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hβ : β y = 1 <;> simp [hβ, hlam]
  rw [hsum]
  simp_rw [hconst]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hbase f]
  ring

theorem affine_facet_annihilator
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
    (H₀ : ℝ) (H : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (hvan : ∀ f β, BellScore g ell f β = 0 →
      H₀ + H (deterministicCoord f β) = 0) :
    ∃ c : ℝ, H₀ = c * F₀ ∧ H = c • F := by
  have hvan' : ∀ f β, BellScore g ell f β = 0 →
      BellScore (affineBaseline H₀ H)
        (fun y f => affineBobCoefficient H f y) f β = 0 := by
    intro f β hsat
    change affineBaseline H₀ H f +
      (∑ y, if β y = 1 then affineBobCoefficient H f y else 0) = 0
    rw [← affine_eval_deterministic]
    exact hvan f β hsat
  obtain ⟨c, hc⟩ :=
    abstract_facet_annihilator g (affineBaseline H₀ H)
      ell (fun y f => affineBobCoefficient H f y) hbase hzero hrank
      (affineBaseline_additive H₀ H)
      (affineBobCoefficient_additive H) y₀ hvan'
  have hdet (f : Fin X → Fin (A + 1)) (β : Fin Y → Fin 2) :
      H₀ + H (deterministicCoord f β) =
        c * (F₀ + F (deterministicCoord f β)) := by
    calc
      H₀ + H (deterministicCoord f β) =
          BellScore (affineBaseline H₀ H)
            (fun y f => affineBobCoefficient H f y) f β := by
              exact affine_eval_deterministic H₀ H f β
      _ = c * BellScore g ell f β := hc f β
      _ = c * (F₀ + F (deterministicCoord f β)) := by
        rw [← hF f β]
  have hzeroDet : ∀ f β,
      (H₀ - c * F₀) +
        (H - c • F) (deterministicCoord f β) = 0 := by
    intro f β
    have hd := hdet f β
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨hconst, hlinear⟩ :=
    affine_vanish_on_deterministic X A Y
      (H₀ - c * F₀) (H - c • F) hzeroDet
  refine ⟨c, ?_, ?_⟩
  · linarith
  · exact sub_eq_zero.mp hlinear

end QuantumBell
