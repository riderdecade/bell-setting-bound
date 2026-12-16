import BellSettingBound.QuantumBellDeletion
/-!
Finite affine coefficients can be regularized with a uniform positive
background. This is the quantitative step used to turn projected affine
spanning into common-weight Bell-local models after each deletion.
-/

namespace QuantumBell

theorem positive_affine_regularization
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : (∑ i, a i) = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (∀ i, 0 < (1 - ε) / (Fintype.card ι : ℝ) + ε * a i) ∧
      (∑ i, ((1 - ε) / (Fintype.card ι : ℝ) + ε * a i)) = 1 := by
  classical
  let n : ℝ := Fintype.card ι
  let M : ℝ := ∑ i, |a i|
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
      0 < Fintype.card ι)
  have hM : 0 ≤ M := by
    dsimp [M]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg (a i))
  have hbound (i : ι) : -M ≤ a i := by
    have hsum : |a i| ≤ M :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a j))
        (Finset.mem_univ i)
    linarith [neg_abs_le (a i)]
  let ε : ℝ := 1 / (2 * (1 + n * M))
  have hden : 0 < 2 * (1 + n * M) := by positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    dsimp [ε]
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_nonneg (le_of_lt hn) hM]
  refine ⟨ε, hε, hε1, ?_, ?_⟩
  · intro i
    have hident : (1 - ε) / n + ε * a i =
        (1 + 2 * n * M + n * a i) / (2 * n * (1 + n * M)) := by
      dsimp [ε]
      field_simp
      ring
    change 0 < (1 - ε) / n + ε * a i
    rw [hident]
    apply div_pos
    · have h1 : 0 ≤ n * M := mul_nonneg (le_of_lt hn) hM
      have h2 : 0 ≤ n * (M + a i) := by
        apply mul_nonneg (le_of_lt hn)
        linarith [hbound i]
      nlinarith
    · positivity
  · change (∑ i, ((1 - ε) / n + ε * a i)) = 1
    calc
      (∑ i, ((1 - ε) / n + ε * a i)) =
          n * ((1 - ε) / n) + ε * (∑ i, a i) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, n]
      _ = 1 := by
        rw [ha]
        field_simp
        ring

theorem positive_affine_regularization_uniform
    {Y ι : Type*} [Fintype Y] [Fintype ι] [Nonempty ι]
    (a : Y → ι → ℝ) (ha : ∀ y, (∑ i, a y i) = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ y,
        (∀ i, 0 < (1 - ε) / (Fintype.card ι : ℝ) + ε * a y i) ∧
        (∑ i, ((1 - ε) / (Fintype.card ι : ℝ) + ε * a y i)) = 1 := by
  classical
  let n : ℝ := Fintype.card ι
  let M : ℝ := ∑ y, ∑ i, |a y i|
  have hn : 0 < n := by
    change 0 < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
      0 < Fintype.card ι)
  have hM : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro y _
    exact Finset.sum_nonneg (fun i _ => abs_nonneg (a y i))
  have hbound (y : Y) (i : ι) : -M ≤ a y i := by
    have hinner : |a y i| ≤ ∑ j, |a y j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a y j))
        (Finset.mem_univ i)
    have houter : (∑ j, |a y j|) ≤ M :=
      Finset.single_le_sum
        (fun z _ => Finset.sum_nonneg
          (fun j _ => abs_nonneg (a z j)))
        (Finset.mem_univ y)
    linarith [neg_abs_le (a y i)]
  let ε : ℝ := 1 / (2 * (1 + n * M))
  have hden : 0 < 2 * (1 + n * M) := by positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    dsimp [ε]
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_nonneg (le_of_lt hn) hM]
  refine ⟨ε, hε, hε1, ?_⟩
  intro y
  constructor
  · intro i
    have hident : (1 - ε) / n + ε * a y i =
        (1 + 2 * n * M + n * a y i) / (2 * n * (1 + n * M)) := by
      dsimp [ε]
      field_simp
      ring
    change 0 < (1 - ε) / n + ε * a y i
    rw [hident]
    apply div_pos
    · have h1 : 0 ≤ n * M := mul_nonneg (le_of_lt hn) hM
      have h2 : 0 ≤ n * (M + a y i) := by
        apply mul_nonneg (le_of_lt hn)
        linarith [hbound y i]
      nlinarith
    · positivity
  · change (∑ i, ((1 - ε) / n + ε * a y i)) = 1
    calc
      (∑ i, ((1 - ε) / n + ε * a y i)) =
          n * ((1 - ε) / n) + ε * (∑ i, a y i) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, n]
      _ = 1 := by
        rw [ha y]
        field_simp
        ring

theorem regularized_affine_combination
    {Y ι V : Type*} [Fintype Y] [Fintype ι] [Nonempty ι]
    [AddCommGroup V] [Module ℝ V]
    (pts : Y → ι → V) (anchor target : Y → V)
    (a : Y → ι → ℝ)
    (hanchor : ∀ y, anchor y =
      ((Fintype.card ι : ℝ)⁻¹) • ∑ i, pts y i)
    (htarget : ∀ y, target y = ∑ i, a y i • pts y i)
    (ha : ∀ y, (∑ i, a y i) = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∃ w : Y → ι → ℝ,
        (∀ y i, 0 < w y i) ∧
        (∀ y, (∑ i, w y i) = 1) ∧
        ∀ y, (1 - ε) • anchor y + ε • target y =
          ∑ i, w y i • pts y i := by
  obtain ⟨ε, hε, hε1, hrest⟩ :=
    positive_affine_regularization_uniform a ha
  let w : Y → ι → ℝ :=
    fun y i => (1 - ε) / (Fintype.card ι : ℝ) + ε * a y i
  refine ⟨ε, hε, hε1, w, ?_, ?_, ?_⟩
  · exact fun y i => (hrest y).1 i
  · exact fun y => (hrest y).2
  · intro y
    rw [hanchor y, htarget y]
    change (1 - ε) • ((Fintype.card ι : ℝ)⁻¹ • ∑ i, pts y i) +
        ε • (∑ i, a y i • pts y i) =
      ∑ i, (((1 - ε) / (Fintype.card ι : ℝ) + ε * a y i) • pts y i)
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [add_smul]
    congr 1

noncomputable def saturatingCentroidCoord {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ) :
    BinaryCoord X A Y :=
  ((Fintype.card (SaturatingStrategy g ell) : ℝ)⁻¹) •
    ∑ q : SaturatingStrategy g ell,
      deterministicCoord q.1.1 q.1.2

theorem project_saturating_centroid
    {X A Y : ℕ} (y₀ : Fin Y)
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ) :
    projectCoord y₀ (saturatingCentroidCoord g ell) =
      ((Fintype.card (SaturatingStrategy g ell) : ℝ)⁻¹) •
        ∑ q : SaturatingStrategy g ell, saturatingPoint y₀ q := by
  simp [saturatingCentroidCoord, map_smul, map_sum,
    saturatingPoint]

theorem all_deletions_positive_affine_models
    {X A Y : ℕ}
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
    (v : BinaryCoord X A Y) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ y₀ : Fin Y,
        ∃ w : SaturatingStrategy g ell → ℝ,
          (∀ q, 0 < w q) ∧
          (∑ q, w q) = 1 ∧
          projectCoord y₀
              ((1 - ε) • saturatingCentroidCoord g ell + ε • v) =
            ∑ q, w q • saturatingPoint y₀ q := by
  classical
  let f₀ := zeroAlice X A
  let q₀ : SaturatingStrategy g ell :=
    ⟨(f₀, minimizingBob ell f₀),
      minimizingBob_score_zero g ell hbase f₀⟩
  letI : Nonempty (SaturatingStrategy g ell) := ⟨q₀⟩
  have hex (y₀ : Fin Y) :=
    saturating_projection_affine_combination y₀ F₀ F g ell
      hbase hzero hrank hF (hnonzero y₀) (projectCoord y₀ v)
  let a : Fin Y → SaturatingStrategy g ell → ℝ :=
    fun y₀ => Classical.choose (hex y₀)
  have ha (y₀ : Fin Y) : (∑ q, a y₀ q) = 1 :=
    (Classical.choose_spec (hex y₀)).1
  have hv (y₀ : Fin Y) :
      projectCoord y₀ v = ∑ q, a y₀ q • saturatingPoint y₀ q :=
    (Classical.choose_spec (hex y₀)).2
  obtain ⟨ε, hε, hε1, hrest⟩ :=
    positive_affine_regularization_uniform a ha
  refine ⟨ε, hε, hε1, ?_⟩
  intro y₀
  let w : SaturatingStrategy g ell → ℝ := fun q =>
    (1 - ε) / (Fintype.card (SaturatingStrategy g ell) : ℝ) +
      ε * a y₀ q
  refine ⟨w, (hrest y₀).1, (hrest y₀).2, ?_⟩
  rw [map_add, map_smul, map_smul,
    project_saturating_centroid y₀ g ell, hv y₀]
  change (1 - ε) •
      ((Fintype.card (SaturatingStrategy g ell) : ℝ)⁻¹ •
        ∑ q, saturatingPoint y₀ q) +
      ε • (∑ q, a y₀ q • saturatingPoint y₀ q) =
    ∑ q, w q • saturatingPoint y₀ q
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [add_smul]
  congr 1

end QuantumBell
