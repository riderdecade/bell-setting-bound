import BellSettingBound.QuantumBellFacet
/-!
Every Alice-additive family of deterministic Bell coefficients can be
represented by one affine functional on the original nonsignaling
coordinates. This is shared by the two-setting and line/singleton families.
-/

namespace QuantumBell

theorem additive_coordinate_expansion {X A : ℕ}
    (h : (Fin X → Fin (A + 1)) → ℝ)
    (hh : IsAdditive h) :
    ∃ (c : ℝ)
      (v : Fin X → {a : Fin (A + 1) // a ≠ 0} → ℝ),
      ∀ f : Fin X → Fin (A + 1),
        h f = c + ∑ x, ∑ a, v x a *
          (if f x = a.1 then (1 : ℝ) else 0) := by
  classical
  obtain ⟨c, u, hu⟩ := hh
  refine ⟨c + ∑ x, u x 0,
    (fun x a => u x a.1 - u x 0), ?_⟩
  intro f
  have hpick (x : Fin X) :
      (∑ a : {a : Fin (A + 1) // a ≠ 0},
        (u x a.1 - u x 0) *
          (if f x = a.1 then (1 : ℝ) else 0)) =
        u x (f x) - u x 0 := by
    by_cases h0 : f x = 0
    · simp only [h0, sub_self]
      apply Finset.sum_eq_zero
      intro a _
      have ha : (0 : Fin (A + 1)) ≠ a.1 := Ne.symm a.property
      simp [ha]
    · let aa : {a : Fin (A + 1) // a ≠ 0} := ⟨f x, h0⟩
      rw [Finset.sum_eq_single aa]
      · simp [aa]
      · intro a _ hne
        have hfa : f x ≠ a.1 := by
          intro heq
          exact hne (Subtype.ext heq.symm)
        simp [hfa]
      · simp
  rw [hu f]
  simp_rw [hpick]
  simp [Finset.sum_sub_distrib]

private def coordProjection {X A Y : ℕ}
    (i : CoordIndex X A Y) : BinaryCoord X A Y →ₗ[ℝ] ℝ :=
  LinearMap.proj i

noncomputable def additiveFamilyLinear {X A Y : ℕ}
    (vg : Fin X → {a : Fin (A + 1) // a ≠ 0} → ℝ)
    (ce : Fin Y → ℝ)
    (ve : Fin Y → Fin X →
      {a : Fin (A + 1) // a ≠ 0} → ℝ) :
    BinaryCoord X A Y →ₗ[ℝ] ℝ :=
  (∑ x, ∑ a, (vg x a) •
    coordProjection (CoordIndex.alice x a)) +
  (∑ y, (ce y) • coordProjection (CoordIndex.bob y)) +
  (∑ y, ∑ x, ∑ a, (ve y x a) •
    coordProjection (CoordIndex.joint x a y))

theorem additiveFamilyLinear_apply {X A Y : ℕ}
    (vg : Fin X → {a : Fin (A + 1) // a ≠ 0} → ℝ)
    (ce : Fin Y → ℝ)
    (ve : Fin Y → Fin X →
      {a : Fin (A + 1) // a ≠ 0} → ℝ)
    (v : BinaryCoord X A Y) :
    additiveFamilyLinear vg ce ve v =
      (∑ x, ∑ a, vg x a * v (CoordIndex.alice x a)) +
      (∑ y, ce y * v (CoordIndex.bob y)) +
      (∑ y, ∑ x, ∑ a,
        ve y x a * v (CoordIndex.joint x a y)) := by
  simp [additiveFamilyLinear, coordProjection,
    Finset.sum_apply, smul_eq_mul]

theorem additiveFamilyLinear_deterministic {X A Y : ℕ}
    (vg : Fin X → {a : Fin (A + 1) // a ≠ 0} → ℝ)
    (ce : Fin Y → ℝ)
    (ve : Fin Y → Fin X →
      {a : Fin (A + 1) // a ≠ 0} → ℝ)
    (f : Fin X → Fin (A + 1)) (β : Fin Y → Fin 2) :
    additiveFamilyLinear vg ce ve (deterministicCoord f β) =
      (∑ x, ∑ a, vg x a *
        (if f x = a.1 then (1 : ℝ) else 0)) +
      ∑ y, if β y = 1 then
        ce y + ∑ x, ∑ a, ve y x a *
          (if f x = a.1 then (1 : ℝ) else 0)
        else 0 := by
  rw [additiveFamilyLinear_apply]
  simp [deterministicCoord, ite_and, mul_ite]
  have hfactor (y : Fin Y) :
      (∑ x, ∑ a : {a : Fin (A + 1) // a ≠ 0},
        if f x = a.1 then
          (if β y = 1 then ve y x a else 0) else 0) =
      if β y = 1 then
        (∑ x, ∑ a : {a : Fin (A + 1) // a ≠ 0},
          if f x = a.1 then ve y x a else 0) else 0 := by
    by_cases hy : β y = 1 <;> simp [hy]
  simp_rw [hfactor]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : β y = 1 <;> simp [hy]

theorem additive_bell_affine_representation {X A Y : ℕ}
    (g : (Fin X → Fin (A + 1)) → ℝ)
    (ell : Fin Y → (Fin X → Fin (A + 1)) → ℝ)
    (hg : IsAdditive g)
    (hell : ∀ y, IsAdditive (ell y)) :
    ∃ (F₀ : ℝ) (F : BinaryCoord X A Y →ₗ[ℝ] ℝ),
      ∀ f β,
        F₀ + F (deterministicCoord f β) =
          BellScore g ell f β := by
  classical
  obtain ⟨cg, vg, hgexp⟩ := additive_coordinate_expansion g hg
  choose ce ve he using
    (fun y => additive_coordinate_expansion (ell y) (hell y))
  refine ⟨cg, additiveFamilyLinear vg ce ve, ?_⟩
  intro f β
  rw [additiveFamilyLinear_deterministic]
  simp only [BellScore]
  rw [hgexp f]
  simp_rw [he]
  ring

end QuantumBell
