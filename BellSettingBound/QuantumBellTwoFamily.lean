import BellSettingBound.QuantumBellConvex
import BellSettingBound.QuantumBellFamilyAffine
/-!
The two-Alice-setting family. Its Bob settings are
the nonzero-output pairs together with one distinguished setting. The first
lemmas verify the actual coefficients before reindexing this finite type to
the required `Fin (A ^ 2 - 2 * (A - 1))`.
-/

namespace QuantumBell

abbrev TwoSettingIndex (a : ℕ) := (Fin a × Fin a) ⊕ Unit

def twoRow {a : ℕ} (f : Fin 2 → Fin (a + 1)) (i : Fin a) : ℝ :=
  if f 0 = Fin.succ i then 1 else 0

def twoCol {a : ℕ} (f : Fin 2 → Fin (a + 1)) (j : Fin a) : ℝ :=
  if f 1 = Fin.succ j then 1 else 0

def twoRowActive {a : ℕ} (f : Fin 2 → Fin (a + 1)) : ℝ :=
  if f 0 = 0 then 0 else 1

def twoColActive {a : ℕ} (f : Fin 2 → Fin (a + 1)) : ℝ :=
  if f 1 = 0 then 0 else 1

def twoSettingEll {a : ℕ} (y : TwoSettingIndex a)
    (f : Fin 2 → Fin (a + 1)) : ℝ :=
  match y with
  | .inl (i, j) => -twoRow f i + twoCol f j
  | .inr _ => twoRowActive f + twoColActive f - 1

def twoWord {a : ℕ} (r c : Fin (a + 1)) :
    Fin 2 → Fin (a + 1) :=
  fun x => if x = 0 then r else c

theorem twoWord_eta {a : ℕ} (f : Fin 2 → Fin (a + 1)) :
    twoWord (f 0) (f 1) = f := by
  funext x
  fin_cases x <;> simp [twoWord]

theorem additive_twoWord_rectangle {a : ℕ}
    (u : (Fin 2 → Fin (a + 1)) → ℝ)
    (hu : IsAdditive u) (r c : Fin (a + 1)) :
    u (twoWord r c) =
      u (twoWord r 0) + u (twoWord 0 c) - u (twoWord 0 0) := by
  obtain ⟨d, v, hv⟩ := hu
  rw [hv (twoWord r c), hv (twoWord r 0),
    hv (twoWord 0 c), hv (twoWord 0 0)]
  simp [twoWord, Fin.sum_univ_two]
  ring

theorem twoSetting_star_zero_proportional {a : ℕ}
    (u : (Fin 2 → Fin (a + 1)) → ℝ)
    (hu : IsAdditive u)
    (hz : ∀ f, twoSettingEll (Sum.inr ()) f = 0 → u f = 0) :
    ∃ c : ℝ, ∀ f, u f = c * twoSettingEll (Sum.inr ()) f := by
  let d := u (twoWord (0 : Fin (a + 1)) 0)
  refine ⟨-d, ?_⟩
  intro f
  suffices h : ∀ r c : Fin (a + 1),
      u (twoWord r c) =
        -d * twoSettingEll (Sum.inr ()) (twoWord r c) by
    simpa only [twoWord_eta] using h (f 0) (f 1)
  intro r c
  have hrect := additive_twoWord_rectangle u hu r c
  by_cases hr : r = 0
  · by_cases hc : c = 0
    · subst r
      subst c
      simp [d, twoSettingEll, twoRowActive, twoColActive, twoWord]
    · subst r
      have hcol : u (twoWord (0 : Fin (a + 1)) c) = 0 :=
        hz _ (by simp [twoSettingEll, twoRowActive,
          twoColActive, twoWord, hc])
      simpa [twoSettingEll, twoRowActive, twoColActive,
        twoWord, hc] using hcol
  · by_cases hc : c = 0
    · subst c
      have hrow : u (twoWord r (0 : Fin (a + 1))) = 0 :=
        hz _ (by simp [twoSettingEll, twoRowActive,
          twoColActive, twoWord, hr])
      simpa [twoSettingEll, twoRowActive, twoColActive,
        twoWord, hr] using hrow
    · have hrow : u (twoWord r (0 : Fin (a + 1))) = 0 :=
        hz _ (by simp [twoSettingEll, twoRowActive,
          twoColActive, twoWord, hr])
      have hcol : u (twoWord (0 : Fin (a + 1)) c) = 0 :=
        hz _ (by simp [twoSettingEll, twoRowActive,
          twoColActive, twoWord, hc])
      rw [hrect, hrow, hcol]
      simp [d, twoSettingEll, twoRowActive, twoColActive,
        twoWord, hr, hc]

@[simp] theorem zero_ne_fin_succ {a : ℕ} (i : Fin a) :
    (0 : Fin (a + 1)) ≠ Fin.succ i := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

theorem twoSetting_pair_zero_proportional {a : ℕ}
    (i j : Fin a)
    (u : (Fin 2 → Fin (a + 1)) → ℝ)
    (hu : IsAdditive u)
    (hz : ∀ f, twoSettingEll (Sum.inl (i, j)) f = 0 → u f = 0) :
    ∃ c : ℝ, ∀ f, u f = c * twoSettingEll (Sum.inl (i, j)) f := by
  let k := u (twoWord 0 (Fin.succ j))
  have h00 : u (twoWord 0 0) = 0 :=
    hz _ (by simp [twoSettingEll, twoRow, twoCol, twoWord])
  have hcorner : u (twoWord (Fin.succ i) (Fin.succ j)) = 0 :=
    hz _ (by simp [twoSettingEll, twoRow, twoCol, twoWord])
  have hrow : u (twoWord (Fin.succ i) 0) = -k := by
    have hrect := additive_twoWord_rectangle u hu (Fin.succ i) (Fin.succ j)
    rw [hcorner, h00] at hrect
    dsimp [k]
    linarith
  refine ⟨k, ?_⟩
  intro f
  suffices h : ∀ r c : Fin (a + 1),
      u (twoWord r c) =
        k * twoSettingEll (Sum.inl (i, j)) (twoWord r c) by
    simpa only [twoWord_eta] using h (f 0) (f 1)
  intro r c
  by_cases hr : r = Fin.succ i
  · subst r
    by_cases hc : c = Fin.succ j
    · subst c
      simpa [twoSettingEll, twoRow, twoCol, twoWord] using hcorner
    · have hcol : u (twoWord 0 c) = 0 :=
        hz _ (by simp [twoSettingEll, twoRow, twoCol,
          twoWord, hc])
      rw [additive_twoWord_rectangle u hu, hrow, hcol, h00]
      simp [twoSettingEll, twoRow, twoCol, twoWord, hc]
  · by_cases hc : c = Fin.succ j
    · subst c
      have hrow0 : u (twoWord r 0) = 0 :=
        hz _ (by simp [twoSettingEll, twoRow, twoCol,
          twoWord, hr])
      rw [additive_twoWord_rectangle u hu, hrow0, h00]
      simp [twoSettingEll, twoRow, twoCol, twoWord, hr, k]
    · have hzero : u (twoWord r c) = 0 :=
        hz _ (by simp [twoSettingEll, twoRow, twoCol,
          twoWord, hr, hc])
      simpa [twoSettingEll, twoRow, twoCol,
        twoWord, hr, hc] using hzero

theorem twoSetting_zero_proportional {a : ℕ}
    (y : TwoSettingIndex a)
    (u : (Fin 2 → Fin (a + 1)) → ℝ)
    (hu : IsAdditive u)
    (hz : ∀ f, twoSettingEll y f = 0 → u f = 0) :
    ∃ c : ℝ, ∀ f, u f = c * twoSettingEll y f := by
  cases y with
  | inl ij =>
      rcases ij with ⟨i, j⟩
      exact twoSetting_pair_zero_proportional i j u hu hz
  | inr u₀ =>
      cases u₀
      exact twoSetting_star_zero_proportional u hu hz

noncomputable def twoNegativeRectangle {a : ℕ} (y : TwoSettingIndex a)
    (i j : Fin a) : ℝ :=
  negativePart (twoSettingEll y (twoWord (Fin.succ i) (Fin.succ j))) -
  negativePart (twoSettingEll y (twoWord (Fin.succ i) 0)) -
  negativePart (twoSettingEll y (twoWord 0 (Fin.succ j))) +
  negativePart (twoSettingEll y (twoWord 0 0))

theorem twoNegativeRectangle_pair {a : ℕ}
    (i j k l : Fin a) :
    twoNegativeRectangle (Sum.inl (k, l)) i j =
      if i = k ∧ j = l then 1 else 0 := by
  by_cases hik : i = k <;> by_cases hjl : j = l <;>
    simp [twoNegativeRectangle, twoSettingEll, twoRow,
      twoCol, twoWord, negativePart, hik, hjl, Fin.succ_inj]

theorem twoNegativeRectangle_star {a : ℕ} (i j : Fin a) :
    twoNegativeRectangle (Sum.inr ()) i j = -1 := by
  simp [twoNegativeRectangle, twoSettingEll, twoRowActive,
    twoColActive, twoWord, negativePart]

noncomputable def twoWeightedNegative {a : ℕ}
    (lam : TwoSettingIndex a → ℝ)
    (f : Fin 2 → Fin (a + 1)) : ℝ :=
  ∑ y, lam y * negativePart (twoSettingEll y f)

theorem twoWeightedNegative_rectangle {a : ℕ}
    (lam : TwoSettingIndex a → ℝ) (i j : Fin a) :
    twoWeightedNegative lam (twoWord (Fin.succ i) (Fin.succ j)) -
    twoWeightedNegative lam (twoWord (Fin.succ i) 0) -
    twoWeightedNegative lam (twoWord 0 (Fin.succ j)) +
    twoWeightedNegative lam (twoWord 0 0) =
      lam (Sum.inl (i, j)) - lam (Sum.inr ()) := by
  calc
    _ = ∑ y : TwoSettingIndex a,
          lam y * twoNegativeRectangle y i j := by
          simp [twoWeightedNegative, twoNegativeRectangle,
            Finset.sum_sub_distrib, Finset.sum_add_distrib,
            mul_sub, mul_add]
    _ = _ := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type,
        twoNegativeRectangle_pair, twoNegativeRectangle_star,
        ite_and, eq_comm] <;> ring

theorem twoSetting_weight_rank {a : ℕ}
    (lam : TwoSettingIndex a → ℝ)
    (hadd : IsAdditive (twoWeightedNegative lam)) :
    ∀ y z, lam y = lam z := by
  have hpairs (i j : Fin a) :
      lam (Sum.inl (i, j)) = lam (Sum.inr ()) := by
    have hr := additive_twoWord_rectangle
      (twoWeightedNegative lam) hadd (Fin.succ i) (Fin.succ j)
    have hd := twoWeightedNegative_rectangle lam i j
    linarith
  intro y z
  cases y with
  | inl ij =>
      rcases ij with ⟨i, j⟩
      cases z with
      | inl kl =>
          rcases kl with ⟨k, l⟩
          exact (hpairs i j).trans (hpairs k l).symm
      | inr u => cases u; exact hpairs i j
  | inr u =>
      cases u
      cases z with
      | inl kl =>
          rcases kl with ⟨k, l⟩
          exact (hpairs k l).symm
      | inr v => cases v; rfl

def twoSettingG {a : ℕ} (f : Fin 2 → Fin (a + 1)) : ℝ :=
  1 + ((a : ℝ) - 1) * twoRowActive f - twoColActive f

theorem twoRow_sum {a : ℕ} (f : Fin 2 → Fin (a + 1)) :
    (∑ i : Fin a, twoRow f i) = twoRowActive f := by
  by_cases h : f 0 = 0
  · simp only [twoRow, twoRowActive]
    simp [h, eq_comm]
  · obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero h
    simp only [twoRow, twoRowActive]
    rw [← hi]
    simp [Fin.succ_inj]

theorem twoCol_sum {a : ℕ} (f : Fin 2 → Fin (a + 1)) :
    (∑ j : Fin a, twoCol f j) = twoColActive f := by
  by_cases h : f 1 = 0
  · simp only [twoCol, twoColActive]
    simp [h, eq_comm]
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero h
    simp only [twoCol, twoColActive]
    rw [← hj]
    simp [Fin.succ_inj]

theorem negativePart_two_pair {a : ℕ}
    (f : Fin 2 → Fin (a + 1)) (i j : Fin a) :
    negativePart (-twoRow f i + twoCol f j) =
      -twoRow f i * (1 - twoCol f j) := by
  by_cases hi : f 0 = Fin.succ i <;>
    by_cases hj : f 1 = Fin.succ j <;>
    simp [negativePart, twoRow, twoCol, hi, hj]

theorem negativePart_two_star {a : ℕ}
    (f : Fin 2 → Fin (a + 1)) :
    negativePart (twoRowActive f + twoColActive f - 1) =
      -(1 - twoRowActive f) * (1 - twoColActive f) := by
  by_cases hr : f 0 = 0 <;>
    by_cases hc : f 1 = 0 <;>
    simp [negativePart, twoRowActive, twoColActive, hr, hc]

theorem twoSettingG_base {a : ℕ}
    (f : Fin 2 → Fin (a + 1)) :
    twoSettingG f =
      -∑ y : TwoSettingIndex a, negativePart (twoSettingEll y f) := by
  classical
  have hpairs :
      (∑ i : Fin a, ∑ j : Fin a,
        negativePart (twoSettingEll (Sum.inl (i, j)) f)) =
        -twoRowActive f * ((a : ℝ) - twoColActive f) := by
    simp_rw [twoSettingEll, negativePart_two_pair]
    calc
      (∑ i : Fin a, ∑ j : Fin a,
          -twoRow f i * (1 - twoCol f j)) =
          (∑ i : Fin a, -twoRow f i) *
            (∑ j : Fin a, ((1 : ℝ) - twoCol f j)) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.mul_sum]
      _ = -twoRowActive f * ((a : ℝ) - twoColActive f) := by
        simp [Finset.sum_neg_distrib, Finset.sum_sub_distrib,
          twoRow_sum, twoCol_sum]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rw [hpairs]
  simp [twoSettingEll, negativePart_two_star, twoSettingG] <;> ring

theorem twoSettingG_additive {a : ℕ} :
    IsAdditive (twoSettingG (a := a)) := by
  refine ⟨1, (fun x v => if x = 0 then
      ((a : ℝ) - 1) * (if v = 0 then 0 else 1)
    else -(if v = 0 then 0 else 1)), ?_⟩
  intro f
  simp [twoSettingG, twoRowActive, twoColActive,
    Fin.sum_univ_two] <;> ring

theorem twoSettingEll_additive {a : ℕ} (y : TwoSettingIndex a) :
    IsAdditive (twoSettingEll y) := by
  cases y with
  | inl ij =>
      rcases ij with ⟨i, j⟩
      refine ⟨0, (fun x v => if x = 0 then
        -(if v = Fin.succ i then (1 : ℝ) else 0)
        else (if v = Fin.succ j then (1 : ℝ) else 0)), ?_⟩
      intro f
      simp [twoSettingEll, twoRow, twoCol, Fin.sum_univ_two]
  | inr u =>
      cases u
      refine ⟨-1, (fun x v => if v = 0 then (0 : ℝ) else 1), ?_⟩
      intro f
      simp [twoSettingEll, twoRowActive, twoColActive,
        Fin.sum_univ_two] <;> ring

theorem twoSetting_count (a : ℕ) :
    (a + 1) ^ 2 - 2 * ((a + 1) - 1) = a * a + 1 := by
  simp [pow_two, Nat.add_mul, Nat.mul_add]
  omega

noncomputable def twoSettingIndexEquiv (a : ℕ) :
    TwoSettingIndex a ≃ Fin (a * a + 1) := by
  simpa [TwoSettingIndex, Fintype.card_sum,
    Fintype.card_prod] using
    (Fintype.equivFin (TwoSettingIndex a))

abbrev TwoSettingCount (a : ℕ) :=
  (a + 1) ^ 2 - 2 * ((a + 1) - 1)

noncomputable def twoSettingOriginalEquiv (a : ℕ) :
    TwoSettingIndex a ≃ Fin (TwoSettingCount a) := by
  unfold TwoSettingCount
  rw [twoSetting_count a]
  exact twoSettingIndexEquiv a

noncomputable def twoSettingEllFin {a : ℕ}
    (y : Fin (TwoSettingCount a))
    (f : Fin 2 → Fin (a + 1)) : ℝ :=
  twoSettingEll ((twoSettingOriginalEquiv a).symm y) f

theorem twoSettingG_base_fin {a : ℕ}
    (f : Fin 2 → Fin (a + 1)) :
    twoSettingG f =
      -∑ y : Fin (TwoSettingCount a),
        negativePart (twoSettingEllFin y f) := by
  rw [twoSettingG_base]
  congr 1
  exact (Fintype.sum_equiv (twoSettingOriginalEquiv a).symm
    (fun y => negativePart (twoSettingEllFin y f))
    (fun y => negativePart (twoSettingEll y f))
    (fun y => by simp [twoSettingEllFin])).symm

theorem twoSetting_zero_proportional_fin {a : ℕ}
    (y : Fin (TwoSettingCount a))
    (u : (Fin 2 → Fin (a + 1)) → ℝ)
    (hu : IsAdditive u)
    (hz : ∀ f, twoSettingEllFin y f = 0 → u f = 0) :
    ∃ c : ℝ, ∀ f, u f = c * twoSettingEllFin y f := by
  exact twoSetting_zero_proportional
    ((twoSettingOriginalEquiv a).symm y) u hu hz

theorem twoSetting_weight_rank_fin {a : ℕ}
    (lam : Fin (TwoSettingCount a) → ℝ)
    (hadd : IsAdditive (fun f : Fin 2 → Fin (a + 1) =>
      ∑ y, lam y * negativePart (twoSettingEllFin y f))) :
    ∀ y z, lam y = lam z := by
  let e := twoSettingOriginalEquiv a
  let lam' : TwoSettingIndex a → ℝ := fun y => lam (e y)
  have heq (f : Fin 2 → Fin (a + 1)) :
      twoWeightedNegative lam' f =
        ∑ y : Fin (TwoSettingCount a),
          lam y * negativePart (twoSettingEllFin y f) := by
    change (∑ y : TwoSettingIndex a,
      lam (e y) * negativePart (twoSettingEll y f)) = _
    exact Fintype.sum_equiv e
      (fun y => lam (e y) * negativePart (twoSettingEll y f))
      (fun y => lam y * negativePart (twoSettingEllFin y f))
      (fun y => by simp [e, twoSettingEllFin])
  have hadd' : IsAdditive (twoWeightedNegative lam') := by
    rw [show twoWeightedNegative lam' =
      (fun f => ∑ y : Fin (TwoSettingCount a),
        lam y * negativePart (twoSettingEllFin y f)) from funext heq]
    exact hadd
  intro y z
  have h := twoSetting_weight_rank lam' hadd' (e.symm y) (e.symm z)
  simpa [lam', e] using h

theorem twoSettingEllFin_additive {a : ℕ}
    (y : Fin (TwoSettingCount a)) :
    IsAdditive (twoSettingEllFin y) :=
  twoSettingEll_additive ((twoSettingOriginalEquiv a).symm y)

theorem twoSetting_bell_affine_representation (a : ℕ) :
    ∃ (F₀ : ℝ)
      (F : BinaryCoord 2 a (TwoSettingCount a) →ₗ[ℝ] ℝ),
      ∀ f β,
        F₀ + F (deterministicCoord f β) =
          BellScore twoSettingG twoSettingEllFin f β :=
  additive_bell_affine_representation
    twoSettingG twoSettingEllFin twoSettingG_additive
    twoSettingEllFin_additive

theorem twoSettingEll_pair_witness {a : ℕ} (i j : Fin a) :
    twoSettingEll (Sum.inl (i, j))
      (fun x : Fin 2 => if x = 0 then Fin.succ i else 0) = -1 := by
  simp [twoSettingEll, twoRow, twoCol]

theorem twoSettingEll_star_zero {a : ℕ} :
    twoSettingEll (Sum.inr ())
      (fun _ : Fin 2 => (0 : Fin (a + 1))) = -1 := by
  simp [twoSettingEll, twoRowActive, twoColActive]

theorem twoSettingEll_nonzero {a : ℕ} (y : TwoSettingIndex a) :
    ∃ f : Fin 2 → Fin (a + 1), twoSettingEll y f ≠ 0 := by
  cases y with
  | inl ij =>
      rcases ij with ⟨i, j⟩
      refine ⟨fun x => if x = 0 then Fin.succ i else 0, ?_⟩
      rw [twoSettingEll_pair_witness]
      norm_num
  | inr u =>
      cases u
      refine ⟨fun _ => 0, ?_⟩
      rw [twoSettingEll_star_zero]
      norm_num

theorem twoSettingEllFin_nonzero {a : ℕ}
    (y : Fin (TwoSettingCount a)) :
    ∃ f : Fin 2 → Fin (a + 1), twoSettingEllFin y f ≠ 0 := by
  obtain ⟨f, hf⟩ := twoSettingEll_nonzero
    ((twoSettingOriginalEquiv a).symm y)
  exact ⟨f, hf⟩

theorem twoSetting_ready_for_strict_witness (a : ℕ) :
    ∃ (F₀ : ℝ)
      (F : BinaryCoord 2 a (TwoSettingCount a) →ₗ[ℝ] ℝ),
      (∀ f β, F₀ + F (deterministicCoord f β) =
        BellScore twoSettingG twoSettingEllFin f β) ∧
      ∀ Q : Behavior 2 (a + 1) (TwoSettingCount a) 2,
        IsQuantum Q →
        F₀ + F (coordOfBehavior 0
          ((twoSettingOriginalEquiv a) (Sum.inr ())) Q) < 0 →
        ∃ p : Behavior 2 (a + 1) (TwoSettingCount a) 2,
          IsQuantum p ∧ ¬ IsLocal p ∧
          ∀ y : Fin (TwoSettingCount a),
            LocalOn p (Finset.univ.erase y) := by
  obtain ⟨F₀, F, hF⟩ := twoSetting_bell_affine_representation a
  refine ⟨F₀, F, hF, ?_⟩
  intro Q hQ hneg
  exact quantum_facet_witness_to_all_local_deletions
    (0 : Fin 2) ((twoSettingOriginalEquiv a) (Sum.inr ()))
    F₀ F twoSettingG twoSettingEllFin
    twoSettingG_base_fin twoSetting_zero_proportional_fin
    twoSetting_weight_rank_fin hF twoSettingEllFin_nonzero
    Q hQ hneg

end QuantumBell
