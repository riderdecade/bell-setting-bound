import BellSettingBound.QuantumBellTwoWitness
/-!
The cyclic coordinate lines used by the Bell family for three or more
Alice settings. A line has one free coordinate and fixes its successor
to output one; all remaining coordinates are zero.
-/

namespace QuantumBell

def cyclicSucc {X : ℕ} (hX : 0 < X) (i : Fin X) : Fin X :=
  ⟨(i.val + 1) % X, Nat.mod_lt _ hX⟩

theorem cyclicSucc_ne_self {X : ℕ} (hX : 2 ≤ X)
    (i : Fin X) : cyclicSucc (by omega : 0 < X) i ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  change (i.val + 1) % X = i.val at hv
  by_cases h : i.val + 1 < X
  · rw [Nat.mod_eq_of_lt h] at hv
    omega
  · have heqX : i.val + 1 = X := by omega
    rw [heqX, Nat.mod_self] at hv
    omega

theorem cyclicSucc_injective {X : ℕ} (hX : 0 < X) :
    Function.Injective (cyclicSucc hX) := by
  intro i j heq
  have hv := congrArg Fin.val heq
  change (i.val + 1) % X = (j.val + 1) % X at hv
  by_cases hi : i.val + 1 < X
  · by_cases hj : j.val + 1 < X
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv
      exact Fin.ext (by omega)
    · have hjX : j.val + 1 = X := by omega
      rw [Nat.mod_eq_of_lt hi, hjX, Nat.mod_self] at hv
      omega
  · have hiX : i.val + 1 = X := by omega
    by_cases hj : j.val + 1 < X
    · rw [hiX, Nat.mod_self, Nat.mod_eq_of_lt hj] at hv
      omega
    · have hjX : j.val + 1 = X := by omega
      exact Fin.ext (by omega)

theorem cyclicSucc_twice_ne_self {X : ℕ} (hX : 3 ≤ X)
    (i : Fin X) :
    cyclicSucc (by omega : 0 < X)
      (cyclicSucc (by omega : 0 < X) i) ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  change (((i.val + 1) % X + 1) % X) = i.val at hv
  by_cases hi : i.val + 1 < X
  · rw [Nat.mod_eq_of_lt hi] at hv
    by_cases hii : i.val + 2 < X
    · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < X)] at hv
      omega
    · have hiiX : i.val + 2 = X := by omega
      have hs : i.val + 1 + 1 = X := by omega
      rw [hs, Nat.mod_self] at hv
      omega
  · have hiX : i.val + 1 = X := by omega
    rw [hiX, Nat.mod_self] at hv
    have h1 : 1 < X := by omega
    rw [Nat.mod_eq_of_lt h1] at hv
    omega

def linePoint {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (i : Fin X) (v : Fin A) : Fin X → Fin A :=
  fun j =>
    if j = i then v
    else if j = cyclicSucc (by omega : 0 < X) i then
      ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem linePoint_self {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (i : Fin X) (v : Fin A) : linePoint hX hA i v i = v := by
  simp [linePoint]

theorem linePoint_successor {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (i : Fin X) (v : Fin A) :
    linePoint hX hA i v (cyclicSucc (by omega : 0 < X) i) =
      (⟨1, by omega⟩ : Fin A) := by
  simp [linePoint, cyclicSucc_ne_self (by omega : 2 ≤ X) i]

theorem linePoint_injective {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) :
    Function.Injective
      (fun iv : Fin X × Fin A => linePoint hX hA iv.1 iv.2) := by
  rintro ⟨i, v⟩ ⟨j, w⟩ heq
  by_cases hij : i = j
  · subst j
    have hv := congrFun heq i
    simp only [linePoint_self] at hv
    exact Prod.ext rfl hv
  · by_cases hs : cyclicSucc (by omega : 0 < X) i = j
    · subst j
      have hv := congrFun heq
        (cyclicSucc (by omega : 0 < X)
          (cyclicSucc (by omega : 0 < X) i))
      have ht := cyclicSucc_twice_ne_self hX i
      have hn := cyclicSucc_ne_self (by omega : 2 ≤ X)
        (cyclicSucc (by omega : 0 < X) i)
      simp [linePoint, ht, hn] at hv
    · have hv := congrFun heq
        (cyclicSucc (by omega : 0 < X) i)
      have hn := cyclicSucc_ne_self (by omega : 2 ≤ X) i
      have hss : cyclicSucc (by omega : 0 < X) i ≠
          cyclicSucc (by omega : 0 < X) j := by
        intro h
        exact hij (cyclicSucc_injective (by omega : 0 < X) h)
      simp [linePoint, hn, hs, hss] at hv

def IsLinePoint {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (α : Fin X → Fin A) : Prop :=
  ∃ iv : Fin X × Fin A, linePoint hX hA iv.1 iv.2 = α

noncomputable instance isLinePointFintype {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A) :
    Fintype {α : Fin X → Fin A // IsLinePoint hX hA α} :=
  Fintype.ofFinite _

noncomputable instance notIsLinePointFintype {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A) :
    Fintype {α : Fin X → Fin A // ¬ IsLinePoint hX hA α} :=
  Fintype.ofFinite _

abbrev LineSetting {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A) :=
  Fin X ⊕ {α : Fin X → Fin A // ¬ IsLinePoint hX hA α}

noncomputable def linePointEquiv {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A) :
    (Fin X × Fin A) ≃
      {α : Fin X → Fin A // IsLinePoint hX hA α} :=
  Equiv.ofBijective
    (fun iv =>
      (⟨linePoint hX hA iv.1 iv.2, ⟨iv, rfl⟩⟩ :
        {α : Fin X → Fin A // IsLinePoint hX hA α}))
    ⟨by
      intro iv jw h
      exact linePoint_injective hX hA (congrArg Subtype.val h),
     by
      rintro ⟨α, iv, hα⟩
      exact ⟨iv, Subtype.ext hα⟩⟩

theorem linePoint_card {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) :
    Fintype.card {α : Fin X → Fin A // IsLinePoint hX hA α} =
      X * A := by
  classical
  rw [← Fintype.card_congr (linePointEquiv hX hA)]
  simp

theorem lineSetting_card {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) :
    Fintype.card (LineSetting hX hA) =
      A ^ X - X * (A - 1) := by
  classical
  have hcard := Fintype.card_subtype_compl
    (IsLinePoint hX hA)
  have hle : X * A ≤ A ^ X := by
    have h := Fintype.card_le_of_injective
      (fun iv : Fin X × Fin A => linePoint hX hA iv.1 iv.2)
      (linePoint_injective hX hA)
    simpa using h
  simp only [LineSetting, Fintype.card_sum, Fintype.card_fin]
  rw [hcard, linePoint_card hX hA]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hm' : X * (A - 1) + X = X * A := by
    calc
      X * (A - 1) + X = X * ((A - 1) + 1) := by ring
      _ = X * A := by congr 1; omega
  have hm : X * (A - 1) = X * A - X := by
    omega
  rw [hm]
  omega

noncomputable def lineSettingOriginalEquiv {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A) :
    LineSetting hX hA ≃ Fin (A ^ X - X * (A - 1)) := by
  simpa only [lineSetting_card hX hA] using
    (Fintype.equivFin (LineSetting hX hA))

def lineCellContains {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (s : LineSetting hX hA)
    (α : Fin X → Fin A) : Prop :=
  match s with
  | .inl i => ∃ v : Fin A, linePoint hX hA i v = α
  | .inr u => u.1 = α

theorem lineCell_partition {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (α : Fin X → Fin A) :
    ∃! s : LineSetting hX hA, lineCellContains hX hA s α := by
  by_cases h : IsLinePoint hX hA α
  · obtain ⟨⟨i, v⟩, hv⟩ := h
    refine ⟨Sum.inl i, ⟨v, hv⟩, ?_⟩
    intro s hs
    cases s with
    | inl j =>
        obtain ⟨w, hw⟩ := hs
        have hij : (i, v) = (j, w) :=
          linePoint_injective hX hA (hv.trans hw.symm)
        exact congrArg Sum.inl (congrArg Prod.fst hij).symm
    | inr u =>
        have hu : IsLinePoint hX hA u.1 := by
          rw [hs]
          exact ⟨(i, v), hv⟩
        exact False.elim (u.property hu)
  · let u : {α : Fin X → Fin A // ¬ IsLinePoint hX hA α} :=
      ⟨α, h⟩
    refine ⟨Sum.inr u, rfl, ?_⟩
    intro s hs
    cases s with
    | inl i =>
        obtain ⟨v, hv⟩ := hs
        exact False.elim (h ⟨(i, v), hv⟩)
    | inr t =>
        have ht : t = u := Subtype.ext hs
        exact congrArg Sum.inr ht

theorem lineCell_nonempty {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (s : LineSetting hX hA) :
    ∃ α : Fin X → Fin A, lineCellContains hX hA s α := by
  cases s with
  | inl i =>
      exact ⟨linePoint hX hA i ⟨0, by omega⟩,
        ⟨⟨0, by omega⟩, rfl⟩⟩
  | inr u =>
      exact ⟨u.1, rfl⟩

noncomputable def lineMin {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : LineSetting hX hA) (α : Fin X → Fin A) : ℝ :=
  by classical exact if lineCellContains hX hA s α then -1 else 0

theorem lineMin_sum {X A : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ A) (α : Fin X → Fin A) :
    (∑ s : LineSetting hX hA, lineMin hX hA s α) = -1 := by
  classical
  obtain ⟨s, hs, hu⟩ := lineCell_partition hX hA α
  rw [Finset.sum_eq_single s]
  · simp [lineMin, hs]
  · intro t _ hne
    have ht : ¬ lineCellContains hX hA t α := by
      intro ht
      exact hne (hu t ht)
    simp [lineMin, ht]
  · simp

def lineZeroWord {X A : ℕ} (hA : 2 ≤ A) :
    Fin X → Fin A := fun _ => ⟨0, by omega⟩

theorem lineZeroWord_uncovered {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A) :
    ¬ IsLinePoint hX hA (lineZeroWord hA) := by
  rintro ⟨⟨i, v⟩, hv⟩
  have h := congrFun hv (cyclicSucc (by omega : 0 < X) i)
  rw [linePoint_successor hX hA i v] at h
  simp [lineZeroWord] at h

def lineZeroSingleton {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A) :
    {α : Fin X → Fin A // ¬ IsLinePoint hX hA α} :=
  ⟨lineZeroWord hA, lineZeroWord_uncovered hX hA⟩

end QuantumBell
