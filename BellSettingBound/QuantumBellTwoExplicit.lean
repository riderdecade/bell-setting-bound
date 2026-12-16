import BellSettingBound.QuantumBellTwoFamily
/-!
An explicit coordinate functional for the two-setting Bell family. Unlike
an existential affine extension, this functional can be evaluated on the
qubit Born behavior in the strict-witness step.
-/

namespace QuantumBell

private abbrev NonzeroOutput (a : ℕ) :=
  {v : Fin (a + 1) // v ≠ 0}

theorem nonzero_select_zero {a : ℕ}
    (w : NonzeroOutput a → ℝ) :
    (∑ o : NonzeroOutput a,
      w o * (if (0 : Fin (a + 1)) = o.1 then 1 else 0)) = 0 := by
  apply Finset.sum_eq_zero
  intro o _
  have ho : (0 : Fin (a + 1)) ≠ o.1 := Ne.symm o.property
  simp [ho]

theorem nonzero_select_nonzero {a : ℕ}
    (v : Fin (a + 1)) (hv : v ≠ 0)
    (w : NonzeroOutput a → ℝ) :
    (∑ o : NonzeroOutput a,
      w o * (if v = o.1 then 1 else 0)) = w ⟨v, hv⟩ := by
  let ov : NonzeroOutput a := ⟨v, hv⟩
  rw [Finset.sum_eq_single ov]
  · simp [ov]
  · intro o _ hne
    have hvo : v ≠ o.1 := by
      intro heq
      exact hne (Subtype.ext heq.symm)
    simp [hvo]
  · simp

theorem nonzero_select_indicator {a : ℕ}
    (v : Fin (a + 1)) :
    (∑ o : NonzeroOutput a,
      (if v = o.1 then (1 : ℝ) else 0)) =
        if v = 0 then 0 else 1 := by
  by_cases hv : v = 0
  · subst v
    simpa using nonzero_select_zero (fun _ : NonzeroOutput a => 1)
  · simpa [hv] using nonzero_select_nonzero v hv
      (fun _ : NonzeroOutput a => 1)

theorem nonzero_select_succ {a : ℕ}
    (v : Fin (a + 1)) (i : Fin a) :
    (∑ o : NonzeroOutput a,
      (if o.1 = Fin.succ i then (1 : ℝ) else 0) *
        (if v = o.1 then 1 else 0)) =
      if v = Fin.succ i then 1 else 0 := by
  by_cases hv : v = 0
  · subst v
    simpa using nonzero_select_zero
      (fun o : NonzeroOutput a =>
        if o.1 = Fin.succ i then (1 : ℝ) else 0)
  · simpa using nonzero_select_nonzero v hv
      (fun o : NonzeroOutput a =>
        if o.1 = Fin.succ i then (1 : ℝ) else 0)

def twoGCoord {a : ℕ}
    (x : Fin 2) (_ : NonzeroOutput a) : ℝ :=
  if x = 0 then (a : ℝ) - 1 else -1

def twoEllBaseIndex {a : ℕ} (s : TwoSettingIndex a) : ℝ :=
  match s with
  | .inl _ => 0
  | .inr _ => -1

def twoEllCoordIndex {a : ℕ} (s : TwoSettingIndex a)
    (x : Fin 2) (o : NonzeroOutput a) : ℝ :=
  match s with
  | .inl (i, j) =>
      if x = 0 then
        -(if o.1 = Fin.succ i then 1 else 0)
      else if o.1 = Fin.succ j then 1 else 0
  | .inr _ => 1

theorem twoGCoord_expansion {a : ℕ}
    (f : Fin 2 → Fin (a + 1)) :
    twoSettingG f =
      1 + ∑ x : Fin 2, ∑ o : NonzeroOutput a,
        twoGCoord x o *
          (if f x = o.1 then (1 : ℝ) else 0) := by
  have h₀ :
      (∑ o : NonzeroOutput a,
        twoGCoord (0 : Fin 2) o *
          (if f 0 = o.1 then (1 : ℝ) else 0)) =
        ((a : ℝ) - 1) * twoRowActive f := by
    by_cases hv : f 0 = 0
    · simpa [twoGCoord, twoRowActive, hv] using
        nonzero_select_zero
          (fun _ : NonzeroOutput a => (a : ℝ) - 1)
    · simpa [twoGCoord, twoRowActive, hv] using
        nonzero_select_nonzero (f 0) hv
          (fun _ : NonzeroOutput a => (a : ℝ) - 1)
  have h₁ :
      (∑ o : NonzeroOutput a,
        twoGCoord (1 : Fin 2) o *
          (if f 1 = o.1 then (1 : ℝ) else 0)) =
        -twoColActive f := by
    by_cases hv : f 1 = 0
    · simpa [twoGCoord, twoColActive, hv] using
        nonzero_select_zero
          (fun _ : NonzeroOutput a => (-1 : ℝ))
    · simpa [twoGCoord, twoColActive, hv] using
        nonzero_select_nonzero (f 1) hv
          (fun _ : NonzeroOutput a => (-1 : ℝ))
  simp only [Fin.sum_univ_two]
  rw [h₀, h₁]
  simp [twoSettingG]
  ring

theorem twoEllCoordIndex_expansion {a : ℕ}
    (s : TwoSettingIndex a)
    (f : Fin 2 → Fin (a + 1)) :
    twoSettingEll s f =
      twoEllBaseIndex s +
        ∑ x : Fin 2, ∑ o : NonzeroOutput a,
          twoEllCoordIndex s x o *
            (if f x = o.1 then (1 : ℝ) else 0) := by
  cases s with
  | inl ij =>
      rcases ij with ⟨i, j⟩
      have hr :
          (∑ o : NonzeroOutput a,
            twoEllCoordIndex (Sum.inl (i, j)) (0 : Fin 2) o *
              (if f 0 = o.1 then (1 : ℝ) else 0)) =
            -twoRow f i := by
        by_cases hv : f 0 = 0
        · simpa [twoEllCoordIndex, twoRow, hv] using
            nonzero_select_zero (fun o : NonzeroOutput a =>
              -(if o.1 = Fin.succ i then (1 : ℝ) else 0))
        · simpa [twoEllCoordIndex, twoRow, hv] using
            nonzero_select_nonzero (f 0) hv
              (fun o : NonzeroOutput a =>
                -(if o.1 = Fin.succ i then (1 : ℝ) else 0))
      have hc :
          (∑ o : NonzeroOutput a,
            twoEllCoordIndex (Sum.inl (i, j)) (1 : Fin 2) o *
              (if f 1 = o.1 then (1 : ℝ) else 0)) =
            twoCol f j := by
        by_cases hv : f 1 = 0
        · simpa [twoEllCoordIndex, twoCol, hv] using
            nonzero_select_zero (fun o : NonzeroOutput a =>
              if o.1 = Fin.succ j then (1 : ℝ) else 0)
        · simpa [twoEllCoordIndex, twoCol, hv] using
            nonzero_select_nonzero (f 1) hv
              (fun o : NonzeroOutput a =>
                if o.1 = Fin.succ j then (1 : ℝ) else 0)
      simp only [Fin.sum_univ_two]
      rw [hr, hc]
      simp [twoSettingEll, twoEllBaseIndex]
  | inr u =>
      cases u
      have hr := nonzero_select_indicator (f 0)
      have hc := nonzero_select_indicator (f 1)
      simp only [Fin.sum_univ_two]
      simp [twoSettingEll, twoEllBaseIndex, twoEllCoordIndex,
        twoRowActive, twoColActive, hr, hc]
      ring

noncomputable def twoEllBaseFin {a : ℕ}
    (y : Fin (TwoSettingCount a)) : ℝ :=
  twoEllBaseIndex ((twoSettingOriginalEquiv a).symm y)

noncomputable def twoEllCoordFin {a : ℕ}
    (y : Fin (TwoSettingCount a))
    (x : Fin 2) (o : NonzeroOutput a) : ℝ :=
  twoEllCoordIndex ((twoSettingOriginalEquiv a).symm y) x o

theorem twoEllCoordFin_expansion {a : ℕ}
    (y : Fin (TwoSettingCount a))
    (f : Fin 2 → Fin (a + 1)) :
    twoSettingEllFin y f =
      twoEllBaseFin y + ∑ x : Fin 2, ∑ o : NonzeroOutput a,
        twoEllCoordFin y x o *
          (if f x = o.1 then (1 : ℝ) else 0) :=
  twoEllCoordIndex_expansion ((twoSettingOriginalEquiv a).symm y) f

noncomputable def twoBellLinear (a : ℕ) :
    BinaryCoord 2 a (TwoSettingCount a) →ₗ[ℝ] ℝ :=
  additiveFamilyLinear twoGCoord twoEllBaseFin twoEllCoordFin

theorem twoBellLinear_deterministic (a : ℕ)
    (f : Fin 2 → Fin (a + 1))
    (β : Fin (TwoSettingCount a) → Fin 2) :
    (1 : ℝ) + twoBellLinear a (deterministicCoord f β) =
      BellScore twoSettingG twoSettingEllFin f β := by
  rw [twoBellLinear, additiveFamilyLinear_deterministic]
  simp only [BellScore]
  rw [twoGCoord_expansion f]
  simp_rw [twoEllCoordFin_expansion]
  ring

theorem twoSetting_explicit_transfer (a : ℕ)
    (Q : Behavior 2 (a + 1) (TwoSettingCount a) 2)
    (hQ : IsQuantum Q)
    (hneg : (1 : ℝ) + twoBellLinear a
      (coordOfBehavior 0
        ((twoSettingOriginalEquiv a) (Sum.inr ())) Q) < 0) :
    ∃ p : Behavior 2 (a + 1) (TwoSettingCount a) 2,
      IsQuantum p ∧ ¬ IsLocal p ∧
      ∀ y : Fin (TwoSettingCount a),
        LocalOn p (Finset.univ.erase y) :=
  quantum_facet_witness_to_all_local_deletions
    (0 : Fin 2) ((twoSettingOriginalEquiv a) (Sum.inr ()))
    1 (twoBellLinear a) twoSettingG twoSettingEllFin
    twoSettingG_base_fin twoSetting_zero_proportional_fin
    twoSetting_weight_rank_fin
    (twoBellLinear_deterministic a) twoSettingEllFin_nonzero
    Q hQ hneg

noncomputable def ValidBobEffect.plusMinus : ValidBobEffect where
  val := effectPlusMinus
  posSemidef := effectPlusMinus_posSemidef
  complementPosSemidef := by
    have heq : 1 - effectPlusMinus = effectMinusPlus := by
      rw [← effectPlusMinus_complement]
      abel
    rw [heq]
    exact effectMinusPlus_posSemidef

noncomputable def ValidBobEffect.minusMinus : ValidBobEffect where
  val := effectMinusMinus
  posSemidef := effectMinusMinus_posSemidef
  complementPosSemidef := by
    have heq : 1 - effectMinusMinus = effectPlusPlus := by
      rw [← effectPlusPlus_complement]
      abel
    rw [heq]
    exact effectPlusPlus_posSemidef

noncomputable def twoBobChoice {a : ℕ} (ha : 0 < a)
    (y : Fin (TwoSettingCount a)) : ValidBobEffect := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  exact match (twoSettingOriginalEquiv a).symm y with
  | .inl (i, j) =>
      if i = 0 then
        if j = 0 then ValidBobEffect.plusMinus
        else ValidBobEffect.one
      else ValidBobEffect.zero
  | .inr _ => ValidBobEffect.minusMinus

noncomputable def twoQubitBehavior {a : ℕ} (ha : 0 < a) :
    Behavior 2 (a + 1) (TwoSettingCount a) 2 :=
  qubitChoiceBehavior (by omega : 2 ≤ a + 1)
    (twoBobChoice ha)

theorem twoQubitBehavior_quantum {a : ℕ} (ha : 0 < a) :
    IsQuantum (twoQubitBehavior ha) :=
  qubitChoiceBehavior_quantum _ _

end QuantumBell
