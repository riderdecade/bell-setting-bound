import BellSettingBound.QuantumBellLineGeometry
/-!
Coefficient functions for the line/singleton Bell family. The first step
identifies the zero-mismatch strings with the geometric cells exactly.
-/

namespace QuantumBell

def lineFixedValue {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (i j : Fin X) : Fin A :=
  if j = cyclicSucc (by omega : 0 < X) i then
    ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem linePoint_apply {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (i : Fin X) (v : Fin A) (j : Fin X) :
    linePoint hX hA i v j =
      if j = i then v else lineFixedValue hX hA i j := by
  rfl

theorem lineCell_iff_fixed {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (i : Fin X) (α : Fin X → Fin A) :
    lineCellContains hX hA (Sum.inl i) α ↔
      ∀ j : Fin X, j ≠ i → α j = lineFixedValue hX hA i j := by
  constructor
  · rintro ⟨v, hv⟩ j hj
    have h := congrFun hv j
    simpa [linePoint_apply, hj] using h.symm
  · intro h
    refine ⟨α i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp [linePoint_self]
    · simpa [linePoint_apply, hj] using (h j hj).symm

def lineMismatchCount {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (s : LineSetting hX hA)
    (α : Fin X → Fin A) : ℕ :=
  match s with
  | .inl i =>
      ∑ j : Fin X,
        if j = i then 0
        else if α j = lineFixedValue hX hA i j then 0 else 1
  | .inr u =>
      ∑ j : Fin X, if α j = u.1 j then 0 else 1

theorem lineMismatchCount_zero_iff_cell {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : LineSetting hX hA) (α : Fin X → Fin A) :
    lineMismatchCount hX hA s α = 0 ↔
      lineCellContains hX hA s α := by
  cases s with
  | inl i =>
      rw [lineCell_iff_fixed]
      constructor
      · intro h j hj
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ)
          (f := fun j : Fin X =>
            if j = i then 0
            else if α j = lineFixedValue hX hA i j then 0 else 1)
          (by intro j _; exact Nat.zero_le _)).mp h
          j (Finset.mem_univ j)
        by_contra hne
        simp [lineMismatchCount, hj, hne] at hterm
      · intro h
        simp only [lineMismatchCount]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j = i
        · simp [hj]
        · simp [hj, h j hj]
  | inr u =>
      constructor
      · intro h
        funext j
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ)
          (f := fun j : Fin X => if α j = u.1 j then 0 else 1)
          (by intro j _; exact Nat.zero_le _)).mp h
          j (Finset.mem_univ j)
        by_contra hne
        simp [lineMismatchCount, hne] at hterm
        exact hne hterm.symm
      · intro h
        simp only [lineMismatchCount]
        apply Finset.sum_eq_zero
        intro j _
        have hj : α j = u.1 j := congrFun h.symm j
        simp [hj]

def lineEll {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : LineSetting hX hA) (α : Fin X → Fin A) : ℝ :=
  (lineMismatchCount hX hA s α : ℝ) - 1

theorem lineEll_min {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (s : LineSetting hX hA)
    (α : Fin X → Fin A) :
    min 0 (lineEll hX hA s α) =
      lineMin hX hA s α := by
  by_cases hz : lineMismatchCount hX hA s α = 0
  · have hc := (lineMismatchCount_zero_iff_cell hX hA s α).mp hz
    simp [lineEll, lineMin, hz, hc]
  · have hc : ¬ lineCellContains hX hA s α := by
      intro hc
      exact hz ((lineMismatchCount_zero_iff_cell hX hA s α).mpr hc)
    have hn : 1 ≤ lineMismatchCount hX hA s α :=
      Nat.one_le_iff_ne_zero.mpr hz
    have hr : 0 ≤ (lineMismatchCount hX hA s α : ℝ) - 1 := by
      have hcast : (1 : ℝ) ≤ lineMismatchCount hX hA s α := by
        exact_mod_cast hn
      linarith
    simp [lineEll, lineMin, hc, min_eq_left hr]

theorem negativePart_eq_min (r : ℝ) : negativePart r = min 0 r := by
  by_cases hr : r < 0
  · simp [negativePart, hr, min_eq_right (le_of_lt hr)]
  · have hnonneg : 0 ≤ r := le_of_not_gt hr
    simp [negativePart, hr, min_eq_left hnonneg]

theorem lineEll_negativePart {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (s : LineSetting hX hA)
    (α : Fin X → Fin A) :
    negativePart (lineEll hX hA s α) =
      lineMin hX hA s α := by
  rw [negativePart_eq_min, lineEll_min]

theorem lineEll_base {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (α : Fin X → Fin A) :
    (1 : ℝ) +
      (∑ s : LineSetting hX hA, min 0 (lineEll hX hA s α)) = 0 := by
  simp_rw [lineEll_min hX hA]
  rw [lineMin_sum hX hA α]
  ring

theorem lineEll_base_negativePart {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (α : Fin X → Fin A) :
    (1 : ℝ) =
      -(∑ s : LineSetting hX hA,
        negativePart (lineEll hX hA s α)) := by
  simp_rw [lineEll_negativePart hX hA]
  rw [lineMin_sum hX hA α]
  ring

theorem lineEll_additive {X a : ℕ} (hX : 3 ≤ X)
    (ha : 0 < a) (s : LineSetting hX (by omega : 2 ≤ a + 1)) :
    IsAdditive (lineEll hX (by omega : 2 ≤ a + 1) s) := by
  let u : Fin X → Fin (a + 1) → ℝ := fun j v =>
    match s with
    | .inl i =>
        if j = i then 0
        else if v = lineFixedValue hX (by omega : 2 ≤ a + 1) i j
          then 0 else 1
    | .inr t => if v = t.1 j then 0 else 1
  refine ⟨-1, u, ?_⟩
  intro f
  cases s with
  | inl i =>
      simp only [lineEll, lineMismatchCount, u,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      ring
  | inr t =>
      simp only [lineEll, lineMismatchCount, u,
        Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
      ring

theorem lineMin_weighted_at_cell {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (lam : LineSetting hX hA → ℝ)
    (s : LineSetting hX hA) (α : Fin X → Fin A)
    (hs : lineCellContains hX hA s α) :
    (∑ t : LineSetting hX hA, lam t * lineMin hX hA t α) =
      -lam s := by
  classical
  obtain ⟨u, hu, huniq⟩ := lineCell_partition hX hA α
  have hsu : s = u := huniq s hs
  rw [Finset.sum_eq_single s]
  · simp [lineMin, hs]
  · intro t _ hne
    have ht : ¬ lineCellContains hX hA t α := by
      intro ht
      exact hne ((huniq t ht).trans hsu.symm)
    simp [lineMin, ht]
  · simp

theorem additive_constant_of_line_constant {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a)
    (h : (Fin X → Fin (a + 1)) → ℝ)
    (hadd : IsAdditive h)
    (hline : ∀ (i : Fin X) (v w : Fin (a + 1)),
      h (linePoint hX (by omega : 2 ≤ a + 1) i v) =
      h (linePoint hX (by omega : 2 ≤ a + 1) i w)) :
    ∀ α β, h α = h β := by
  obtain ⟨c, u, hu⟩ := hadd
  have hsum (i : Fin X) (v w : Fin (a + 1)) :
      (∑ j : Fin X,
        u j (linePoint hX (by omega : 2 ≤ a + 1) i v j)) -
      (∑ j : Fin X,
        u j (linePoint hX (by omega : 2 ≤ a + 1) i w j)) =
      u i v - u i w := by
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ j : Fin X,
        (u j (linePoint hX (by omega : 2 ≤ a + 1) i v j) -
          u j (linePoint hX (by omega : 2 ≤ a + 1) i w j))) =
          ∑ j : Fin X, if j = i then u i v - u i w else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j = i
            · subst j
              simp [linePoint_self]
            · simp [linePoint_apply, hj]
      _ = u i v - u i w := by simp
  have huconst (i : Fin X) (v w : Fin (a + 1)) :
      u i v = u i w := by
    have heq := hline i v w
    rw [hu, hu] at heq
    have hs := hsum i v w
    linarith
  intro α β
  rw [hu α, hu β]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact huconst j (α j) (β j)

theorem lineMin_weight_rank {X a : ℕ} (hX : 3 ≤ X)
    (ha : 0 < a)
    (lam : LineSetting hX (by omega : 2 ≤ a + 1) → ℝ)
    (hadd : IsAdditive (fun f : Fin X → Fin (a + 1) =>
      ∑ s, lam s * negativePart
        (lineEll hX (by omega : 2 ≤ a + 1) s f))) :
    ∀ s t, lam s = lam t := by
  let hA : 2 ≤ a + 1 := by omega
  let h : (Fin X → Fin (a + 1)) → ℝ :=
    fun f => ∑ s, lam s * lineMin hX hA s f
  have hadd' : IsAdditive h := by
    apply IsAdditive.congr hadd
    intro f
    simp only [h]
    simp_rw [lineEll_negativePart hX hA]
  have hline (i : Fin X) (v w : Fin (a + 1)) :
      h (linePoint hX hA i v) =
      h (linePoint hX hA i w) := by
    dsimp [h]
    rw [lineMin_weighted_at_cell hX hA lam (Sum.inl i)
        (linePoint hX hA i v) ⟨v, rfl⟩,
      lineMin_weighted_at_cell hX hA lam (Sum.inl i)
        (linePoint hX hA i w) ⟨w, rfl⟩]
  have hconst := additive_constant_of_line_constant hX ha h hadd' hline
  intro s t
  obtain ⟨α, hα⟩ := lineCell_nonempty hX hA s
  obtain ⟨β, hβ⟩ := lineCell_nonempty hX hA t
  have heq := hconst α β
  change (∑ u, lam u * lineMin hX hA u α) =
    (∑ u, lam u * lineMin hX hA u β) at heq
  rw [lineMin_weighted_at_cell hX hA lam s α hα,
    lineMin_weighted_at_cell hX hA lam t β hβ] at heq
  linarith

theorem additive_base_decomposition {X a : ℕ}
    (h : (Fin X → Fin (a + 1)) → ℝ)
    (hadd : IsAdditive h)
    (base f : Fin X → Fin (a + 1)) :
    h f = h base +
      ∑ j : Fin X,
        (h (Function.update base j (f j)) - h base) := by
  classical
  obtain ⟨c, u, hu⟩ := hadd
  have hsum (j : Fin X) (v : Fin (a + 1)) :
      (∑ k : Fin X, u k (Function.update base j v k)) -
      (∑ k : Fin X, u k (base k)) =
      u j v - u j (base j) := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Function.update, hkj]
    · simp
  have hupd (j : Fin X) (v : Fin (a + 1)) :
      h (Function.update base j v) - h base =
      u j v - u j (base j) := by
    rw [hu, hu]
    linarith [hsum j v]
  simp_rw [hupd]
  rw [hu f, hu base]
  rw [Finset.sum_sub_distrib]
  ring

theorem additive_update_rectangle {X a : ℕ}
    (h : (Fin X → Fin (a + 1)) → ℝ)
    (hadd : IsAdditive h)
    (base : Fin X → Fin (a + 1))
    (i k : Fin X) (hik : i ≠ k)
    (vi vk : Fin (a + 1)) :
    h (Function.update (Function.update base k vk) i vi) + h base =
      h (Function.update base k vk) +
        h (Function.update base i vi) := by
  classical
  obtain ⟨c, u, hu⟩ := hadd
  rw [hu, hu, hu, hu]
  have hsum :
      (∑ j : Fin X,
        u j (Function.update (Function.update base k vk) i vi j)) +
      (∑ j : Fin X, u j (base j)) =
      (∑ j : Fin X, u j (Function.update base k vk j)) +
      (∑ j : Fin X, u j (Function.update base i vi j)) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp [Function.update, hik] <;> ring
    · by_cases hjk : j = k
      · subst j
        simp [Function.update, hji, hik] <;> ring
      · simp [Function.update, hji, hjk] <;> ring
  linarith

theorem lineSingleton_mismatch_update {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (u : {α : Fin X → Fin A // ¬ IsLinePoint hX hA α})
    (j : Fin X) (v : Fin A) (hv : v ≠ u.1 j) :
    lineMismatchCount hX hA (Sum.inr u)
      (Function.update u.1 j v) = 1 := by
  classical
  change (∑ x : Fin X,
    if Function.update u.1 j v x = u.1 x then 0 else 1) = 1
  rw [Finset.sum_eq_single j]
  · simp [hv]
  · intro k _ hkj
    simp [Function.update, hkj]
  · simp

theorem lineSingleton_zero_proportional {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a)
    (u : {α : Fin X → Fin (a + 1) //
      ¬ IsLinePoint hX (by omega : 2 ≤ a + 1) α})
    (h : (Fin X → Fin (a + 1)) → ℝ)
    (hadd : IsAdditive h)
    (hz : ∀ f,
      lineEll hX (by omega : 2 ≤ a + 1) (Sum.inr u) f = 0 →
      h f = 0) :
    ∃ c : ℝ, ∀ f,
      h f = c * lineEll hX (by omega : 2 ≤ a + 1)
        (Sum.inr u) f := by
  classical
  let hA : 2 ≤ a + 1 := by omega
  refine ⟨-h u.1, ?_⟩
  intro f
  have hterm (j : Fin X) :
      h (Function.update u.1 j (f j)) - h u.1 =
        if f j = u.1 j then 0 else -h u.1 := by
    by_cases hj : f j = u.1 j
    · simp [hj]
    · have hc := lineSingleton_mismatch_update hX hA u j (f j) hj
      have hzero : h (Function.update u.1 j (f j)) = 0 :=
        hz _ (by simp [lineEll, hc])
      simp [hj, hzero]
  have hsum :
      (∑ j : Fin X,
        if f j = u.1 j then (0 : ℝ) else -h u.1) =
      -h u.1 *
        (∑ j : Fin X, if f j = u.1 j then (0 : ℝ) else 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hcast :
      (lineMismatchCount hX hA (Sum.inr u) f : ℝ) =
        ∑ j : Fin X, if f j = u.1 j then (0 : ℝ) else 1 := by
    simp [lineMismatchCount]
  rw [additive_base_decomposition h hadd u.1 f]
  simp_rw [hterm]
  rw [hsum, ← hcast]
  simp only [lineEll]
  ring

theorem linePoint_update_free {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (i : Fin X) (v w : Fin A) :
    Function.update (linePoint hX hA i v) i w =
      linePoint hX hA i w := by
  classical
  funext j
  by_cases hj : j = i
  · subst j
    simp [linePoint_self]
  · simp [Function.update, linePoint_apply, hj]

theorem lineLine_mismatch_update {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (i j : Fin X) (hj : j ≠ i)
    (w v : Fin A)
    (hv : v ≠ lineFixedValue hX hA i j) :
    lineMismatchCount hX hA (Sum.inl i)
      (Function.update (linePoint hX hA i w) j v) = 1 := by
  classical
  change (∑ k : Fin X,
    if k = i then 0
    else if Function.update (linePoint hX hA i w) j v k =
      lineFixedValue hX hA i k then 0 else 1) = 1
  rw [Finset.sum_eq_single j]
  · simp [hj, hv]
  · intro k _ hkj
    by_cases hki : k = i
    · simp [hki]
    · simp [Function.update, hkj, hki, linePoint_apply]
  · simp

theorem lineLine_mismatch_free_after_fixed {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (i : Fin X) (w : Fin A) :
    let k := cyclicSucc (by omega : 0 < X) i
    lineMismatchCount hX hA (Sum.inl i)
      (Function.update
        (Function.update (linePoint hX hA i ⟨0, by omega⟩)
          k ⟨0, by omega⟩)
        i w) = 1 := by
  dsimp
  let k := cyclicSucc (by omega : 0 < X) i
  have hk : k ≠ i := cyclicSucc_ne_self (by omega : 2 ≤ X) i
  have hv : (⟨0, by omega⟩ : Fin A) ≠
      lineFixedValue hX hA i k := by
    simp [lineFixedValue, k]
  rw [Function.update_comm hk]
  rw [linePoint_update_free hX hA i]
  exact lineLine_mismatch_update hX hA i k hk w
    ⟨0, by omega⟩ hv

theorem lineLine_zero_proportional {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a)
    (i : Fin X)
    (h : (Fin X → Fin (a + 1)) → ℝ)
    (hadd : IsAdditive h)
    (hz : ∀ f,
      lineEll hX (by omega : 2 ≤ a + 1) (Sum.inl i) f = 0 →
      h f = 0) :
    ∃ c : ℝ, ∀ f,
      h f = c * lineEll hX (by omega : 2 ≤ a + 1)
        (Sum.inl i) f := by
  classical
  let hA : 2 ≤ a + 1 := by omega
  let z : Fin (a + 1) := ⟨0, by omega⟩
  let base := linePoint hX hA i z
  refine ⟨-h base, ?_⟩
  intro f
  have hterm (j : Fin X) :
      h (Function.update base j (f j)) - h base =
        if j = i then 0
        else if f j = lineFixedValue hX hA i j then 0
        else -h base := by
    by_cases hji : j = i
    · subst j
      let k := cyclicSucc (by omega : 0 < X) i
      have hk : k ≠ i := cyclicSucc_ne_self (by omega : 2 ≤ X) i
      have hv : z ≠ lineFixedValue hX hA i k := by
        simp [z, lineFixedValue, k]
      have hcount := lineLine_mismatch_update hX hA i k hk z z hv
      have hbad : h (Function.update base k z) = 0 :=
        hz _ (by simp [base, lineEll, hcount])
      have hcount' := lineLine_mismatch_free_after_fixed hX hA i (f i)
      have hcount'' :
          lineMismatchCount hX hA (Sum.inl i)
            (Function.update (Function.update base k z) i (f i)) = 1 := by
        simpa only [base, z, k] using hcount'
      have hbadfree :
          h (Function.update (Function.update base k z) i (f i)) = 0 :=
        hz _ (by simp [lineEll, hcount''])
      have hrect := additive_update_rectangle h hadd base i k hk.symm
        (f i) z
      rw [hbadfree, hbad] at hrect
      have hfree : h (Function.update base i (f i)) = h base := by
        simpa using hrect.symm
      simp [hfree]
    · by_cases hv : f j = lineFixedValue hX hA i j
      · have hbase : f j = base j := by
          simpa [base, linePoint_apply, hji] using hv
        have heqbase : base j = lineFixedValue hX hA i j := by
          simp [base, linePoint_apply, hji]
        have hsame : Function.update base j (f j) = base := by
          rw [hbase]
          exact Function.update_eq_self j base
        rw [hsame]
        simp [hji, hv]
      · have hcount := lineLine_mismatch_update hX hA i j hji z
          (f j) hv
        have hzero : h (Function.update base j (f j)) = 0 :=
          hz _ (by simp [base, lineEll, hcount])
        simp [hji, hv, hzero]
  have hsum :
      (∑ j : Fin X,
        if j = i then (0 : ℝ)
        else if f j = lineFixedValue hX hA i j then 0
        else -h base) =
      -h base *
        (∑ j : Fin X,
          if j = i then (0 : ℝ)
          else if f j = lineFixedValue hX hA i j then 0
          else 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  have hcast :
      (lineMismatchCount hX hA (Sum.inl i) f : ℝ) =
        ∑ j : Fin X,
          if j = i then (0 : ℝ)
          else if f j = lineFixedValue hX hA i j then 0
          else 1 := by
    simp [lineMismatchCount]
  rw [additive_base_decomposition h hadd base f]
  simp_rw [hterm]
  rw [hsum, ← hcast]
  simp only [lineEll]
  ring

theorem lineEll_zero_proportional {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a)
    (s : LineSetting hX (by omega : 2 ≤ a + 1))
    (h : (Fin X → Fin (a + 1)) → ℝ)
    (hadd : IsAdditive h)
    (hz : ∀ f,
      lineEll hX (by omega : 2 ≤ a + 1) s f = 0 → h f = 0) :
    ∃ c : ℝ, ∀ f,
      h f = c * lineEll hX (by omega : 2 ≤ a + 1) s f := by
  cases s with
  | inl i => exact lineLine_zero_proportional hX ha i h hadd hz
  | inr u => exact lineSingleton_zero_proportional hX ha u h hadd hz

theorem lineEll_nonzero {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : LineSetting hX hA) :
    ∃ α : Fin X → Fin A, lineEll hX hA s α ≠ 0 := by
  obtain ⟨α, hα⟩ := lineCell_nonempty hX hA s
  have hc := (lineMismatchCount_zero_iff_cell hX hA s α).mpr hα
  refine ⟨α, ?_⟩
  simp [lineEll, hc]

noncomputable def lineEllFin {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (y : Fin (A ^ X - X * (A - 1)))
    (f : Fin X → Fin A) : ℝ :=
  lineEll hX hA ((lineSettingOriginalEquiv hX hA).symm y) f

theorem lineEllFin_base {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (f : Fin X → Fin A) :
    (1 : ℝ) =
      -(∑ y : Fin (A ^ X - X * (A - 1)),
        negativePart (lineEllFin hX hA y f)) := by
  rw [lineEll_base_negativePart hX hA f]
  congr 1
  exact (Fintype.sum_equiv (lineSettingOriginalEquiv hX hA).symm
    (fun y => negativePart (lineEllFin hX hA y f))
    (fun s => negativePart (lineEll hX hA s f))
    (fun y => by simp [lineEllFin])).symm

theorem lineEllFin_zero_proportional {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a)
    (y : Fin ((a + 1) ^ X - X * ((a + 1) - 1)))
    (h : (Fin X → Fin (a + 1)) → ℝ)
    (hadd : IsAdditive h)
    (hz : ∀ f,
      lineEllFin hX (by omega : 2 ≤ a + 1) y f = 0 → h f = 0) :
    ∃ c : ℝ, ∀ f,
      h f = c * lineEllFin hX (by omega : 2 ≤ a + 1) y f := by
  exact lineEll_zero_proportional hX ha
    ((lineSettingOriginalEquiv hX (by omega : 2 ≤ a + 1)).symm y)
    h hadd hz

theorem lineEllFin_weight_rank {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a)
    (lam : Fin ((a + 1) ^ X - X * ((a + 1) - 1)) → ℝ)
    (hadd : IsAdditive (fun f : Fin X → Fin (a + 1) =>
      ∑ y, lam y * negativePart
        (lineEllFin hX (by omega : 2 ≤ a + 1) y f))) :
    ∀ y z, lam y = lam z := by
  let hA : 2 ≤ a + 1 := by omega
  let e := lineSettingOriginalEquiv hX hA
  let lam' : LineSetting hX hA → ℝ := fun s => lam (e s)
  have heq (f : Fin X → Fin (a + 1)) :
      (∑ s : LineSetting hX hA,
        lam' s * negativePart (lineEll hX hA s f)) =
      ∑ y : Fin ((a + 1) ^ X - X * ((a + 1) - 1)),
        lam y * negativePart (lineEllFin hX hA y f) := by
    exact Fintype.sum_equiv e
      (fun s => lam (e s) * negativePart (lineEll hX hA s f))
      (fun y => lam y * negativePart (lineEllFin hX hA y f))
      (fun s => by simp [e, lineEllFin])
  have hadd' : IsAdditive (fun f : Fin X → Fin (a + 1) =>
      ∑ s : LineSetting hX hA,
        lam' s * negativePart (lineEll hX hA s f)) := by
    apply IsAdditive.congr hadd
    intro f
    exact (heq f).symm
  intro y z
  have h := lineMin_weight_rank hX ha lam' hadd' (e.symm y) (e.symm z)
  simpa [lam', e] using h

theorem lineEllFin_additive {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a)
    (y : Fin ((a + 1) ^ X - X * ((a + 1) - 1))) :
    IsAdditive (lineEllFin hX (by omega : 2 ≤ a + 1) y) :=
  lineEll_additive hX ha
    ((lineSettingOriginalEquiv hX (by omega : 2 ≤ a + 1)).symm y)

theorem lineEllFin_nonzero {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (y : Fin (A ^ X - X * (A - 1))) :
    ∃ f : Fin X → Fin A, lineEllFin hX hA y f ≠ 0 :=
  lineEll_nonzero hX hA ((lineSettingOriginalEquiv hX hA).symm y)

theorem lineConstant_additive {X a : ℕ} :
    IsAdditive (fun _ : Fin X → Fin (a + 1) => (1 : ℝ)) := by
  refine ⟨1, fun _ _ => 0, ?_⟩
  intro f
  simp

theorem line_bell_affine_representation {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a) :
    ∃ (F₀ : ℝ)
      (F : BinaryCoord X a ((a + 1) ^ X - X * ((a + 1) - 1))
        →ₗ[ℝ] ℝ),
      ∀ f β,
        F₀ + F (deterministicCoord f β) =
          BellScore (fun _ => (1 : ℝ))
            (lineEllFin hX (by omega : 2 ≤ a + 1)) f β :=
  additive_bell_affine_representation
    (fun _ => (1 : ℝ))
    (lineEllFin hX (by omega : 2 ≤ a + 1))
    lineConstant_additive (lineEllFin_additive hX ha)

theorem line_ready_for_strict_witness {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a) :
    ∃ (F₀ : ℝ)
      (F : BinaryCoord X a ((a + 1) ^ X - X * ((a + 1) - 1))
        →ₗ[ℝ] ℝ),
      (∀ f β,
        F₀ + F (deterministicCoord f β) =
          BellScore (fun _ => (1 : ℝ))
            (lineEllFin hX (by omega : 2 ≤ a + 1)) f β) ∧
      ∀ Q : Behavior X (a + 1)
          ((a + 1) ^ X - X * ((a + 1) - 1)) 2,
        IsQuantum Q →
        F₀ + F (coordOfBehavior ⟨0, by omega⟩
          ((lineSettingOriginalEquiv hX
            (by omega : 2 ≤ a + 1))
            (Sum.inl ⟨0, by omega⟩)) Q) < 0 →
        ∃ p : Behavior X (a + 1)
            ((a + 1) ^ X - X * ((a + 1) - 1)) 2,
          IsQuantum p ∧ ¬ IsLocal p ∧
          ∀ y, LocalOn p (Finset.univ.erase y) := by
  obtain ⟨F₀, F, hF⟩ := line_bell_affine_representation hX ha
  refine ⟨F₀, F, hF, ?_⟩
  intro Q hQ hneg
  exact quantum_facet_witness_to_all_local_deletions
    (⟨0, by omega⟩ : Fin X)
    ((lineSettingOriginalEquiv hX (by omega : 2 ≤ a + 1))
      (Sum.inl ⟨0, by omega⟩))
    F₀ F (fun _ => 1)
    (lineEllFin hX (by omega : 2 ≤ a + 1))
    (lineEllFin_base hX (by omega : 2 ≤ a + 1))
    (lineEllFin_zero_proportional hX ha)
    (lineEllFin_weight_rank hX ha) hF
    (lineEllFin_nonzero hX (by omega : 2 ≤ a + 1))
    Q hQ hneg

end QuantumBell
