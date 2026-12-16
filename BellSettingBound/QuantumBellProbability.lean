import BellSettingBound.QuantumBellPushforward
/-!
Finite linear mixtures of normalized nonsignaling probability tables and
their exact binary-Bob affine coordinates. These results link coordinate
affine spanning to the original four-index behavior model.
-/

namespace QuantumBell

def weightedBehavior {X A Y B : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Behavior X A Y B) :
    Behavior X A Y B :=
  ∑ i, w i • p i

theorem weighted_sum_comm
    {ι δ : Type*} [Fintype ι] [Fintype δ]
    (w : ι → ℝ) (f : ι → δ → ℝ) :
    (∑ d, ∑ i, w i * f i d) =
      ∑ i, w i * (∑ d, f i d) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

theorem weightedBehavior_nonsignaling
    {X A Y B : ℕ} {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Behavior X A Y B)
    (hw : (∑ i, w i) = 1)
    (hp : ∀ i, IsNormalizedNoSignaling (p i)) :
    IsNormalizedNoSignaling (weightedBehavior w p) := by
  classical
  constructor
  · intro x y
    calc
      (∑ a, ∑ b, weightedBehavior w p x a y b) =
          ∑ a, ∑ i, w i * (∑ b, p i x a y b) := by
            simp only [weightedBehavior, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
            apply Finset.sum_congr rfl
            intro a _
            exact weighted_sum_comm w (fun i b => p i x a y b)
      _ = ∑ i, w i * (∑ a, ∑ b, p i x a y b) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      _ = ∑ i, w i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(hp i).1 x y]
        ring
      _ = 1 := hw
  constructor
  · intro x a y z
    simp only [weightedBehavior, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [weighted_sum_comm w (fun i b => p i x a y b),
      weighted_sum_comm w (fun i b => p i x a z b)]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hp i).2.1 x a y z]
  · intro x z y b
    simp only [weightedBehavior, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [weighted_sum_comm w (fun i a => p i x a y b),
      weighted_sum_comm w (fun i a => p i z a y b)]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hp i).2.2 x z y b]

theorem coordOfBehavior_weighted_sum
    {X A Y : ℕ} {ι : Type*} [Fintype ι]
    (x₀ : Fin X) (y₀ : Fin Y)
    (w : ι → ℝ) (p : ι → Behavior X (A + 1) Y 2) :
    coordOfBehavior x₀ y₀ (weightedBehavior w p) =
      ∑ i, w i • coordOfBehavior x₀ y₀ (p i) := by
  classical
  funext j
  cases j with
  | alice x a =>
      simp only [coordOfBehavior, weightedBehavior,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact weighted_sum_comm w (fun i b => p i x a.1 y₀ b)
  | bob y =>
      simp only [coordOfBehavior, weightedBehavior,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact weighted_sum_comm w (fun i a => p i x₀ a y 1)
  | joint x a y =>
      simp only [coordOfBehavior, weightedBehavior,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

def coordOfBehaviorLinear {X A Y : ℕ}
    (x₀ : Fin X) (yref : Fin Y) :
    Behavior X (A + 1) Y 2 →ₗ[ℝ] BinaryCoord X A Y where
  toFun := coordOfBehavior x₀ yref
  map_add' p q := by
    funext i
    cases i <;> simp [coordOfBehavior, Finset.sum_add_distrib]
  map_smul' t p := by
    funext i
    cases i <;> simp [coordOfBehavior, Finset.mul_sum,
      smul_eq_mul] <;> ring

theorem local_nonsignaling
    {X A Y B : ℕ} (p : Behavior X A Y B)
    (hp : IsLocal p) : IsNormalizedNoSignaling p := by
  classical
  obtain ⟨w, _, hw, hpEq⟩ :=
    local_weighted_deterministic_decomposition p hp
  let r : ((Fin X → Fin A) ×
      ({y : Fin Y // y ∈ (Finset.univ : Finset (Fin Y))} → Fin B)) →
        Behavior X A Y B :=
    fun pair => deterministicBehavior pair.1
      (univBobResponse pair.2)
  let wt : ((Fin X → Fin A) ×
      ({y : Fin Y // y ∈ (Finset.univ : Finset (Fin Y))} → Fin B)) →
        ℝ := fun pair => w pair.1 pair.2
  have hpWeighted : p = weightedBehavior wt r := by
    rw [hpEq]
    exact (Fintype.sum_prod_type
      (fun pair : (Fin X → Fin A) ×
        ({y : Fin Y // y ∈ (Finset.univ : Finset (Fin Y))} → Fin B) =>
          wt pair • r pair)).symm
  rw [hpWeighted]
  apply weightedBehavior_nonsignaling
  · rw [Fintype.sum_prod_type]
    exact hw
  · intro pair
    exact deterministicBehavior_nonsignaling pair.1
      (univBobResponse pair.2)

def totalAtLinear {X A Y B : ℕ}
    (x₀ : Fin X) (yref : Fin Y) :
    Behavior X A Y B →ₗ[ℝ] ℝ where
  toFun p := ∑ a, ∑ b, p x₀ a yref b
  map_add' p q := by
    simp [Finset.sum_add_distrib]
  map_smul' t p := by
    simp [Finset.mul_sum, smul_eq_mul]

theorem affine_score_nonneg_on_local
    {X A Y : ℕ} (x₀ : Fin X) (yref : Fin Y)
    (F₀ : ℝ) (F : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hbase : ∀ f, g f = -∑ y, negativePart (ell y f))
    (hF : ∀ f β, F₀ + F (deterministicCoord f β) =
      BellScore g ell f β)
    (p : Behavior X (A + 1) Y 2) (hp : IsLocal p) :
    0 ≤ F₀ + F (coordOfBehavior x₀ yref p) := by
  let L : Behavior X (A + 1) Y 2 →ₗ[ℝ] ℝ :=
    F.comp (coordOfBehaviorLinear x₀ yref) +
      F₀ • totalAtLinear x₀ yref
  have hLdet (f : Fin X → Fin (A + 1))
      (β : Fin Y → Fin 2) :
      0 ≤ L (deterministicBehavior f β) := by
    have hnorm :=
      (deterministicBehavior_nonsignaling f β).1 x₀ yref
    have hscore := hF f β
    have hnonneg := bellScore_nonneg g ell hbase f β
    change 0 ≤ F (coordOfBehavior x₀ yref
      (deterministicBehavior f β)) +
      F₀ * (∑ a, ∑ b,
        deterministicBehavior f β x₀ a yref b)
    rw [coordOf_deterministicBehavior, hnorm]
    linarith
  have hLp := linear_nonneg_on_local L hLdet p hp
  have hnorm := (local_nonsignaling p hp).1 x₀ yref
  change 0 ≤ F (coordOfBehavior x₀ yref p) +
    F₀ * (∑ a, ∑ b, p x₀ a yref b) at hLp
  rw [hnorm] at hLp
  linarith

noncomputable def saturatingCentroidBehavior {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ) :
    Behavior X (A + 1) Y 2 :=
  weightedBehavior
    (fun _ : SaturatingStrategy g ell =>
      (Fintype.card (SaturatingStrategy g ell) : ℝ)⁻¹)
    (fun q => deterministicBehavior q.1.1 q.1.2)

theorem coordOf_saturating_centroid
    {X A Y : ℕ} (x₀ : Fin X) (yref : Fin Y)
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ) :
    coordOfBehavior x₀ yref (saturatingCentroidBehavior g ell) =
      saturatingCentroidCoord g ell := by
  unfold saturatingCentroidBehavior saturatingCentroidCoord
  rw [coordOfBehavior_weighted_sum]
  simp_rw [coordOf_deterministicBehavior]
  exact (Finset.smul_sum).symm

theorem uniform_saturating_weights_sum
    {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hne : Nonempty (SaturatingStrategy g ell)) :
    (∑ _q : SaturatingStrategy g ell,
      (Fintype.card (SaturatingStrategy g ell) : ℝ)⁻¹) = 1 := by
  have hn : (Fintype.card (SaturatingStrategy g ell) : ℝ) ≠ 0 := by
    exact_mod_cast
      (Nat.ne_of_gt (Fintype.card_pos_iff.mpr hne :
        0 < Fintype.card (SaturatingStrategy g ell)))
  simp [hn]

theorem saturating_centroid_score_zero
    {X A Y : ℕ}
    (F₀ : ℝ) (F : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hF : ∀ f β, F₀ + F (deterministicCoord f β) =
      BellScore g ell f β)
    (hne : Nonempty (SaturatingStrategy g ell)) :
    F₀ + F (saturatingCentroidCoord g ell) = 0 := by
  let c : ℝ :=
    (Fintype.card (SaturatingStrategy g ell) : ℝ)⁻¹
  have hc : (∑ _q : SaturatingStrategy g ell, c) = 1 :=
    uniform_saturating_weights_sum g ell hne
  have hterm (q : SaturatingStrategy g ell) :
      F₀ + F (deterministicCoord q.1.1 q.1.2) = 0 := by
    rw [hF q.1.1 q.1.2]
    exact q.2
  change F₀ + F (c •
    ∑ q : SaturatingStrategy g ell,
      deterministicCoord q.1.1 q.1.2) = 0
  rw [map_smul, map_sum]
  have hsum :
      (∑ q : SaturatingStrategy g ell,
        F (deterministicCoord q.1.1 q.1.2)) =
        ∑ _q : SaturatingStrategy g ell, -F₀ := by
    apply Finset.sum_congr rfl
    intro q _
    linarith [hterm q]
  rw [hsum]
  have hcard : (∑ _q : SaturatingStrategy g ell, -F₀) =
      -(Fintype.card (SaturatingStrategy g ell) : ℝ) * F₀ := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  have hcn' : (Fintype.card (SaturatingStrategy g ell) : ℝ) * c = 1 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hc
  have hcn : c * (Fintype.card (SaturatingStrategy g ell) : ℝ) = 1 := by
    rw [mul_comm]
    exact hcn'
  simp only [smul_eq_mul]
  calc
    F₀ + c * (-(Fintype.card (SaturatingStrategy g ell) : ℝ) * F₀) =
        F₀ - (c * (Fintype.card (SaturatingStrategy g ell) : ℝ)) * F₀ := by ring
    _ = 0 := by rw [hcn]; ring

theorem saturatingCentroidBehavior_nonsignaling
    {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hne : Nonempty (SaturatingStrategy g ell)) :
    IsNormalizedNoSignaling (saturatingCentroidBehavior g ell) := by
  apply weightedBehavior_nonsignaling
  · exact uniform_saturating_weights_sum g ell hne
  · intro q
    exact deterministicBehavior_nonsignaling q.1.1 q.1.2

def binaryMix {X A Y B : ℕ}
    (t : ℝ) (p q : Behavior X A Y B) : Behavior X A Y B :=
  (1 - t) • p + t • q

theorem binaryMix_nonsignaling
    {X A Y B : ℕ} (t : ℝ)
    (p q : Behavior X A Y B)
    (hp : IsNormalizedNoSignaling p)
    (hq : IsNormalizedNoSignaling q) :
    IsNormalizedNoSignaling (binaryMix t p q) := by
  let w : Fin 2 → ℝ := fun i => if i = 0 then 1 - t else t
  let r : Fin 2 → Behavior X A Y B := fun i => if i = 0 then p else q
  have hEq : binaryMix t p q = weightedBehavior w r := by
    simp [binaryMix, weightedBehavior, w, r, Fin.sum_univ_two]
  rw [hEq]
  apply weightedBehavior_nonsignaling
  · simp [w, Fin.sum_univ_two]
  · intro i
    fin_cases i
    · exact hp
    · exact hq

theorem coordOf_binaryMix
    {X A Y : ℕ} (x₀ : Fin X) (yref : Fin Y)
    (t : ℝ) (p q : Behavior X (A + 1) Y 2) :
    coordOfBehavior x₀ yref (binaryMix t p q) =
      (1 - t) • coordOfBehavior x₀ yref p +
        t • coordOfBehavior x₀ yref q := by
  let w : Fin 2 → ℝ := fun i => if i = 0 then 1 - t else t
  let r : Fin 2 → Behavior X (A + 1) Y 2 :=
    fun i => if i = 0 then p else q
  have hEq : binaryMix t p q = weightedBehavior w r := by
    simp [binaryMix, weightedBehavior, w, r, Fin.sum_univ_two]
  rw [hEq, coordOfBehavior_weighted_sum]
  simp [w, r, Fin.sum_univ_two]

theorem binaryMix_strict_Bell_violation
    {X A Y : ℕ} (x₀ : Fin X) (yref : Fin Y)
    (F₀ : ℝ) (F : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hF : ∀ f β, F₀ + F (deterministicCoord f β) =
      BellScore g ell f β)
    (hne : Nonempty (SaturatingStrategy g ell))
    (Q : Behavior X (A + 1) Y 2)
    (hQ : F₀ + F (coordOfBehavior x₀ yref Q) < 0)
    (ε : ℝ) (hε : 0 < ε) :
    F₀ + F (coordOfBehavior x₀ yref
      (binaryMix ε (saturatingCentroidBehavior g ell) Q)) < 0 := by
  have hcentroid := saturating_centroid_score_zero F₀ F g ell hF hne
  have heq :
      F₀ + F (coordOfBehavior x₀ yref
        (binaryMix ε (saturatingCentroidBehavior g ell) Q)) =
      ε * (F₀ + F (coordOfBehavior x₀ yref Q)) := by
    rw [coordOf_binaryMix, map_add, map_smul, map_smul,
      coordOf_saturating_centroid]
    simp only [smul_eq_mul]
    nlinarith
  rw [heq]
  exact mul_neg_of_pos_of_neg hε hQ

end QuantumBell
