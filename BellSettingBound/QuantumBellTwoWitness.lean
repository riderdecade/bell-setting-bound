import BellSettingBound.QuantumBellTwoExplicit
/-!
Reduction of the all-output two-setting qubit behavior to its two active
Alice effects and the three matrix traces in the strict Bell violation.
-/

namespace QuantumBell

open scoped ComplexOrder

theorem qubitAliceEffects_succ {X a : ℕ} (ha : 0 < a)
    (x : Fin X) (i : Fin a) :
    qubitAliceEffects (by omega : 2 ≤ a + 1) x (Fin.succ i) =
      if i.val = 0 then qubitAliceCore x 1 else 0 := by
  let hA : 2 ≤ a + 1 := by omega
  have h0 : (Fin.castLE hA (0 : Fin 2) : Fin (a + 1)) ≠
      Fin.succ i := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have h1 : (Fin.castLE hA (1 : Fin 2) : Fin (a + 1)) =
      Fin.succ i ↔ i.val = 0 := by
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simpa using hv.symm
    · intro hi
      apply Fin.ext
      simpa [hi]
  simp [qubitAliceEffects, Fin.sum_univ_two, h0, h1]

theorem qubitAliceCore_first_one :
    qubitAliceCore (0 : Fin 2) 1 = aliceZOne := by
  simp [qubitAliceCore]

theorem qubitAliceCore_second_one :
    qubitAliceCore (1 : Fin 2) 1 = aliceXOne := by
  simp [qubitAliceCore]

noncomputable def nonzeroOutputEquiv (a : ℕ) :
    Fin a ≃ {o : Fin (a + 1) // o ≠ 0} :=
  Equiv.ofBijective
    (fun i : Fin a =>
      (⟨Fin.succ i, Fin.succ_ne_zero i⟩ :
        {o : Fin (a + 1) // o ≠ 0}))
    ⟨by
      intro i j h
      exact Fin.succ_injective a (congrArg Subtype.val h),
     by
      intro o
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero o.property
      exact ⟨i, Subtype.ext hi⟩⟩

theorem sum_nonzero_qubitAlice_effect {X a : ℕ} (ha : 0 < a)
    (x : Fin X) :
    (∑ o : {o : Fin (a + 1) // o ≠ 0},
      qubitAliceEffects (by omega : 2 ≤ a + 1) x o.1) =
        qubitAliceCore x 1 := by
  let e := nonzeroOutputEquiv a
  have hsum :
      (∑ o : {o : Fin (a + 1) // o ≠ 0},
        qubitAliceEffects (by omega : 2 ≤ a + 1) x o.1) =
      ∑ i : Fin a,
        qubitAliceEffects (by omega : 2 ≤ a + 1) x (Fin.succ i) := by
    exact (Fintype.sum_equiv e
      (fun i => qubitAliceEffects (by omega : 2 ≤ a + 1)
        x (Fin.succ i))
      (fun o => qubitAliceEffects (by omega : 2 ≤ a + 1)
        x o.1)
      (fun i => rfl)).symm
  rw [hsum]
  simp_rw [qubitAliceEffects_succ ha x]
  let i₀ : Fin a := ⟨0, ha⟩
  have hiff (i : Fin a) : i.val = 0 ↔ i = i₀ := by
    simp [i₀, Fin.ext_iff]
  simp_rw [hiff]
  simp

theorem qubitChoice_born {X A Y : ℕ}
    (hA : 2 ≤ A) (choice : Fin Y → ValidBobEffect)
    (x : Fin X) (a : Fin A) (y : Fin Y) (b : Fin 2) :
    ((qubitChoiceBehavior hA choice x a y b : ℝ) : ℂ) =
      Matrix.trace (bellState * Matrix.kronecker
        (qubitAliceEffects hA x a)
        (qubitBobEffects (fun y => (choice y).val) y b)) := by
  change (((Matrix.trace (bellState * Matrix.kronecker
    (qubitAliceEffects hA x a)
    (qubitBobEffects (fun y => (choice y).val) y b))).re : ℝ) : ℂ) = _
  apply born_trace_real
  · exact bellState_posSemidef
  · exact qubitAliceEffects_posSemidef hA x a
  · exact qubitBobEffects_posSemidef _
      (fun y => (choice y).posSemidef)
      (fun y => (choice y).complementPosSemidef) y b

theorem qubitChoice_joint_succ {X a Y : ℕ} (ha : 0 < a)
    (choice : Fin Y → ValidBobEffect)
    (x : Fin X) (i : Fin a) (y : Fin Y) :
    qubitChoiceBehavior (by omega : 2 ≤ a + 1) choice
      x (Fin.succ i) y 1 =
      if i.val = 0 then
        (Matrix.trace (bellState * Matrix.kronecker
          (qubitAliceCore x 1) (choice y).val)).re
      else 0 := by
  by_cases hi : i.val = 0 <;>
    simp [qubitChoiceBehavior, bornRealBehavior,
      qubitBobEffects, qubitAliceEffects_succ ha, hi,
      Matrix.kroneckerMap_apply]

theorem qubitChoice_alice_marginal {X A Y : ℕ}
    (hA : 2 ≤ A) (choice : Fin Y → ValidBobEffect)
    (x : Fin X) (a : Fin A) (y : Fin Y) :
    (∑ b : Fin 2, qubitChoiceBehavior hA choice x a y b) =
      (Matrix.trace (bellState * Matrix.kronecker
        (qubitAliceEffects hA x a) 1)).re := by
  have hc :
      (((∑ b : Fin 2,
        qubitChoiceBehavior hA choice x a y b : ℝ) : ℝ) : ℂ) =
      Matrix.trace (bellState * Matrix.kronecker
        (qubitAliceEffects hA x a) 1) := by
    calc
      _ = ∑ b : Fin 2,
          (qubitChoiceBehavior hA choice x a y b : ℂ) := by norm_cast
      _ = ∑ b : Fin 2, Matrix.trace (bellState * Matrix.kronecker
          (qubitAliceEffects hA x a)
          (qubitBobEffects (fun y => (choice y).val) y b)) := by
        apply Finset.sum_congr rfl
        intro b _
        exact qubitChoice_born hA choice x a y b
      _ = _ := trace_born_sum_right bellState
        (qubitAliceEffects hA x a)
        (qubitBobEffects (fun y => (choice y).val) y)
        (qubitBobEffects_complete _ y)
  have hr := congrArg Complex.re hc
  simpa using hr

theorem qubitChoice_bob_marginal {X A Y : ℕ}
    (hA : 2 ≤ A) (choice : Fin Y → ValidBobEffect)
    (x : Fin X) (y : Fin Y) :
    (∑ a : Fin A, qubitChoiceBehavior hA choice x a y 1) =
      (Matrix.trace (bellState * Matrix.kronecker
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (choice y).val)).re := by
  have hc :
      (((∑ a : Fin A,
        qubitChoiceBehavior hA choice x a y 1 : ℝ) : ℝ) : ℂ) =
      Matrix.trace (bellState * Matrix.kronecker
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (choice y).val) := by
    calc
      _ = ∑ a : Fin A,
          (qubitChoiceBehavior hA choice x a y 1 : ℂ) := by norm_cast
      _ = ∑ a : Fin A, Matrix.trace (bellState * Matrix.kronecker
          (qubitAliceEffects hA x a)
          (qubitBobEffects (fun y => (choice y).val) y 1)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact qubitChoice_born hA choice x a y 1
      _ = Matrix.trace (bellState * Matrix.kronecker 1
          (qubitBobEffects (fun y => (choice y).val) y 1)) :=
        trace_born_sum_left bellState
          (qubitAliceEffects hA x)
          (qubitBobEffects (fun y => (choice y).val) y 1)
          (qubitAliceEffects_complete hA x)
      _ = _ := by simp [qubitBobEffects]
  have hr := congrArg Complex.re hc
  simpa using hr

theorem twoBobChoice_pair_val {a : ℕ} (ha : 0 < a)
    (i j : Fin a) :
    (twoBobChoice ha
      ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))).val =
      if i.val = 0 then
        if j.val = 0 then effectPlusMinus else 1
      else 0 := by
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  simp [twoBobChoice, ValidBobEffect.plusMinus,
    ValidBobEffect.one, ValidBobEffect.zero]
  split_ifs <;> rfl

theorem twoBobChoice_star_val {a : ℕ} (ha : 0 < a) :
    (twoBobChoice ha
      ((twoSettingOriginalEquiv a) (Sum.inr ()))).val =
      effectMinusMinus := by
  simp [twoBobChoice, ValidBobEffect.minusMinus]

def nonzeroSucc {a : ℕ} (i : Fin a) :
    {o : Fin (a + 1) // o ≠ 0} :=
  ⟨Fin.succ i, Fin.succ_ne_zero i⟩

theorem sum_nonzero_pick {a : ℕ} (i : Fin a)
    (w : {o : Fin (a + 1) // o ≠ 0} → ℝ) :
    (∑ o, (if o.1 = Fin.succ i then (1 : ℝ) else 0) * w o) =
      w (nonzeroSucc i) := by
  classical
  rw [Finset.sum_eq_single (nonzeroSucc i)]
  · simp [nonzeroSucc]
  · intro o _ hne
    have hval : o.1 ≠ Fin.succ i := by
      intro hv
      exact hne (Subtype.ext hv)
    simp [hval]
  · simp

theorem twoEllCoord_pair_apply {a : ℕ}
    (v : BinaryCoord 2 a (TwoSettingCount a))
    (i j : Fin a) :
    (∑ x : Fin 2,
      ∑ o : {o : Fin (a + 1) // o ≠ 0},
        twoEllCoordFin
          ((twoSettingOriginalEquiv a) (Sum.inl (i, j))) x o *
          v (CoordIndex.joint x o
            ((twoSettingOriginalEquiv a) (Sum.inl (i, j))))) =
      -v (CoordIndex.joint 0 (nonzeroSucc i)
        ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))) +
       v (CoordIndex.joint 1 (nonzeroSucc j)
        ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))) := by
  simp only [Fin.sum_univ_two]
  have hrow := sum_nonzero_pick i
    (fun o => v (CoordIndex.joint 0 o
      ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))))
  have hcol := sum_nonzero_pick j
    (fun o => v (CoordIndex.joint 1 o
      ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))))
  simp only [ite_mul, one_mul, zero_mul] at hrow hcol
  simp [twoEllCoordFin, twoEllCoordIndex, Finset.sum_neg_distrib]
  rw [hrow, hcol]

theorem twoEllCoord_star_apply {a : ℕ}
    (v : BinaryCoord 2 a (TwoSettingCount a)) :
    (∑ x : Fin 2,
      ∑ o : {o : Fin (a + 1) // o ≠ 0},
        twoEllCoordFin
          ((twoSettingOriginalEquiv a) (Sum.inr ())) x o *
          v (CoordIndex.joint x o
            ((twoSettingOriginalEquiv a) (Sum.inr ()))) ) =
      (∑ o : {o : Fin (a + 1) // o ≠ 0},
        v (CoordIndex.joint 0 o
          ((twoSettingOriginalEquiv a) (Sum.inr ())))) +
      (∑ o : {o : Fin (a + 1) // o ≠ 0},
        v (CoordIndex.joint 1 o
          ((twoSettingOriginalEquiv a) (Sum.inr ())))) := by
  simp [twoEllCoordFin, twoEllCoordIndex, Fin.sum_univ_two]

theorem twoGCoord_apply {a : ℕ}
    (v : BinaryCoord 2 a (TwoSettingCount a)) :
    (∑ x : Fin 2,
      ∑ o : {o : Fin (a + 1) // o ≠ 0},
        twoGCoord x o * v (CoordIndex.alice x o)) =
      ((a : ℝ) - 1) *
        (∑ o : {o : Fin (a + 1) // o ≠ 0},
          v (CoordIndex.alice 0 o)) -
        (∑ o : {o : Fin (a + 1) // o ≠ 0},
          v (CoordIndex.alice 1 o)) := by
  simp only [Fin.sum_univ_two]
  simp [twoGCoord, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

theorem twoEllBaseFin_apply {a : ℕ}
    (v : BinaryCoord 2 a (TwoSettingCount a)) :
    (∑ y : Fin (TwoSettingCount a),
      twoEllBaseFin y * v (CoordIndex.bob y)) =
      -v (CoordIndex.bob
        ((twoSettingOriginalEquiv a) (Sum.inr ()))) := by
  let e := twoSettingOriginalEquiv a
  have hsum := Fintype.sum_equiv e
    (fun s : TwoSettingIndex a =>
      twoEllBaseFin (e s) * v (CoordIndex.bob (e s)))
    (fun y : Fin (TwoSettingCount a) =>
      twoEllBaseFin y * v (CoordIndex.bob y))
    (fun _ => rfl)
  rw [← hsum]
  simp [e, twoEllBaseFin, twoEllBaseIndex,
    Fintype.sum_sum_type]

theorem twoEllCoordFin_apply {a : ℕ}
    (v : BinaryCoord 2 a (TwoSettingCount a)) :
    (∑ y : Fin (TwoSettingCount a),
      ∑ x : Fin 2,
        ∑ o : {o : Fin (a + 1) // o ≠ 0},
          twoEllCoordFin y x o * v (CoordIndex.joint x o y)) =
      (∑ i : Fin a, ∑ j : Fin a,
        (-v (CoordIndex.joint 0 (nonzeroSucc i)
            ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))) +
          v (CoordIndex.joint 1 (nonzeroSucc j)
            ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))))) +
      ((∑ o : {o : Fin (a + 1) // o ≠ 0},
        v (CoordIndex.joint 0 o
          ((twoSettingOriginalEquiv a) (Sum.inr ())))) +
       (∑ o : {o : Fin (a + 1) // o ≠ 0},
        v (CoordIndex.joint 1 o
          ((twoSettingOriginalEquiv a) (Sum.inr ()))))) := by
  let e := twoSettingOriginalEquiv a
  have hsum := Fintype.sum_equiv e
    (fun s : TwoSettingIndex a =>
      ∑ x : Fin 2,
        ∑ o : {o : Fin (a + 1) // o ≠ 0},
          twoEllCoordFin (e s) x o *
            v (CoordIndex.joint x o (e s)))
    (fun y : Fin (TwoSettingCount a) =>
      ∑ x : Fin 2,
        ∑ o : {o : Fin (a + 1) // o ≠ 0},
          twoEllCoordFin y x o * v (CoordIndex.joint x o y))
    (fun _ => rfl)
  rw [← hsum]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [show e = twoSettingOriginalEquiv a from rfl,
    twoEllCoord_pair_apply, twoEllCoord_star_apply,
    Fintype.sum_unique]

theorem twoBellLinear_apply_explicit {a : ℕ}
    (v : BinaryCoord 2 a (TwoSettingCount a)) :
    twoBellLinear a v =
      (((a : ℝ) - 1) *
        (∑ o : {o : Fin (a + 1) // o ≠ 0},
          v (CoordIndex.alice 0 o)) -
        (∑ o : {o : Fin (a + 1) // o ≠ 0},
          v (CoordIndex.alice 1 o))) +
      (-v (CoordIndex.bob
        ((twoSettingOriginalEquiv a) (Sum.inr ())))) +
      ((∑ i : Fin a, ∑ j : Fin a,
        (-v (CoordIndex.joint 0 (nonzeroSucc i)
            ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))) +
          v (CoordIndex.joint 1 (nonzeroSucc j)
            ((twoSettingOriginalEquiv a) (Sum.inl (i, j)))))) +
      ((∑ o : {o : Fin (a + 1) // o ≠ 0},
        v (CoordIndex.joint 0 o
          ((twoSettingOriginalEquiv a) (Sum.inr ())))) +
       (∑ o : {o : Fin (a + 1) // o ≠ 0},
        v (CoordIndex.joint 1 o
          ((twoSettingOriginalEquiv a) (Sum.inr ())))))) := by
  rw [twoBellLinear, additiveFamilyLinear_apply,
    twoGCoord_apply, twoEllBaseFin_apply, twoEllCoordFin_apply]

theorem sum_nonzero_qubitChoice_joint {X a Y : ℕ} (ha : 0 < a)
    (choice : Fin Y → ValidBobEffect)
    (x : Fin X) (y : Fin Y) :
    (∑ o : {o : Fin (a + 1) // o ≠ 0},
      qubitChoiceBehavior (by omega : 2 ≤ a + 1) choice
        x o.1 y 1) =
      (Matrix.trace (bellState * Matrix.kronecker
        (qubitAliceCore x 1) (choice y).val)).re := by
  let e := nonzeroOutputEquiv a
  have hsum := Fintype.sum_equiv e
    (fun i : Fin a =>
      qubitChoiceBehavior (by omega : 2 ≤ a + 1) choice
        x (Fin.succ i) y 1)
    (fun o : {o : Fin (a + 1) // o ≠ 0} =>
      qubitChoiceBehavior (by omega : 2 ≤ a + 1) choice
        x o.1 y 1)
    (fun _ => rfl)
  rw [← hsum]
  simp_rw [qubitChoice_joint_succ ha choice x]
  let i₀ : Fin a := ⟨0, ha⟩
  have hiff (i : Fin a) : i.val = 0 ↔ i = i₀ := by
    simp [i₀, Fin.ext_iff]
  simp_rw [hiff]
  simp

theorem sum_nonzero_qubitChoice_alice {X a Y : ℕ} (ha : 0 < a)
    (choice : Fin Y → ValidBobEffect)
    (x : Fin X) (y : Fin Y) :
    (∑ o : {o : Fin (a + 1) // o ≠ 0},
      ∑ b : Fin 2,
        qubitChoiceBehavior (by omega : 2 ≤ a + 1) choice
          x o.1 y b) =
      (Matrix.trace (bellState * Matrix.kronecker
        (qubitAliceCore x 1) 1)).re := by
  let e := nonzeroOutputEquiv a
  have hsum := Fintype.sum_equiv e
    (fun i : Fin a =>
      ∑ b : Fin 2,
        qubitChoiceBehavior (by omega : 2 ≤ a + 1) choice
          x (Fin.succ i) y b)
    (fun o : {o : Fin (a + 1) // o ≠ 0} =>
      ∑ b : Fin 2,
        qubitChoiceBehavior (by omega : 2 ≤ a + 1) choice
          x o.1 y b)
    (fun _ => rfl)
  rw [← hsum]
  simp_rw [qubitChoice_alice_marginal,
    qubitAliceEffects_succ ha x]
  let i₀ : Fin a := ⟨0, ha⟩
  have hiff (i : Fin a) : i.val = 0 ↔ i = i₀ := by
    simp [i₀, Fin.ext_iff]
  simp_rw [hiff]
  have hz : Matrix.kronecker
      (0 : Matrix (Fin 2) (Fin 2) ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext i j
    simp [Matrix.kroneckerMap_apply]
  have hterm (i : Fin a) :
      (Matrix.trace (bellState * Matrix.kronecker
        (if i = i₀ then qubitAliceCore x 1 else 0)
        (1 : Matrix (Fin 2) (Fin 2) ℂ))).re =
      if i = i₀ then
        (Matrix.trace (bellState * Matrix.kronecker
          (qubitAliceCore x 1) 1)).re else 0 := by
    split_ifs <;> simp [hz]
  simp_rw [hterm]
  simp [hz]

theorem twoQubit_pair_term {a : ℕ} (ha : 0 < a)
    (i j : Fin a) :
    let y := (twoSettingOriginalEquiv a) (Sum.inl (i, j));
    -twoQubitBehavior ha 0 (Fin.succ i) y 1 +
      twoQubitBehavior ha 1 (Fin.succ j) y 1 =
    if i.val = 0 then
      if j.val = 0 then
        -(Matrix.trace (bellState * Matrix.kronecker
          aliceZOne effectPlusMinus)).re +
        (Matrix.trace (bellState * Matrix.kronecker
          aliceXOne effectPlusMinus)).re
      else
        -(Matrix.trace (bellState * Matrix.kronecker
          aliceZOne (1 : Matrix (Fin 2) (Fin 2) ℂ))).re
    else 0 := by
  dsimp
  rw [show twoQubitBehavior ha =
    qubitChoiceBehavior (by omega : 2 ≤ a + 1)
      (twoBobChoice ha) from rfl]
  rw [qubitChoice_joint_succ ha (twoBobChoice ha) 0 i,
    qubitChoice_joint_succ ha (twoBobChoice ha) 1 j,
    twoBobChoice_pair_val ha i j]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
    simp [hi, hj, qubitAliceCore_first_one,
      qubitAliceCore_second_one, Matrix.kroneckerMap_apply]

theorem twoPair_sum_arithmetic {a : ℕ} (ha : 0 < a)
    (C M : ℝ) :
    (∑ i : Fin a, ∑ j : Fin a,
      if i.val = 0 then
        if j.val = 0 then C else -M
      else 0) = C - ((a : ℝ) - 1) * M := by
  let i₀ : Fin a := ⟨0, ha⟩
  have hiff (i : Fin a) : i.val = 0 ↔ i = i₀ := by
    simp [i₀, Fin.ext_iff]
  simp_rw [hiff]
  have houter :
      (∑ i : Fin a, ∑ j : Fin a,
        if i = i₀ then if j = i₀ then C else -M else 0) =
      ∑ j : Fin a, if j = i₀ then C else -M := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hne
      simp [hne]
    · simp
  rw [houter]
  calc
    (∑ j : Fin a, if j = i₀ then C else -M) =
        ∑ j : Fin a, (-M + if j = i₀ then C + M else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> ring
    _ = -(a : ℝ) * M + (C + M) := by
          simp [Finset.sum_add_distrib]
    _ = C - ((a : ℝ) - 1) * M := by ring

theorem twoQubit_pair_sum {a : ℕ} (ha : 0 < a) :
    (∑ i : Fin a, ∑ j : Fin a,
      (-twoQubitBehavior ha 0 (Fin.succ i)
          ((twoSettingOriginalEquiv a) (Sum.inl (i, j))) 1 +
        twoQubitBehavior ha 1 (Fin.succ j)
          ((twoSettingOriginalEquiv a) (Sum.inl (i, j))) 1)) =
      (-(Matrix.trace (bellState * Matrix.kronecker
          aliceZOne effectPlusMinus)).re +
        (Matrix.trace (bellState * Matrix.kronecker
          aliceXOne effectPlusMinus)).re) -
      ((a : ℝ) - 1) *
        (Matrix.trace (bellState * Matrix.kronecker
          aliceZOne (1 : Matrix (Fin 2) (Fin 2) ℂ))).re := by
  simp_rw [twoQubit_pair_term ha]
  exact twoPair_sum_arithmetic ha _ _

theorem twoQubit_strict_value {a : ℕ} (ha : 0 < a) :
    (1 : ℝ) + twoBellLinear a
      (coordOfBehavior 0
        ((twoSettingOriginalEquiv a) (Sum.inr ()))
        (twoQubitBehavior ha)) = -1 / 6 := by
  rw [twoBellLinear_apply_explicit]
  simp only [coordOfBehavior]
  simp only [nonzeroSucc]
  rw [twoQubit_pair_sum ha]
  simp only [twoQubitBehavior]
  rw [sum_nonzero_qubitChoice_alice ha (twoBobChoice ha) 0,
    sum_nonzero_qubitChoice_alice ha (twoBobChoice ha) 1,
    sum_nonzero_qubitChoice_joint ha (twoBobChoice ha) 0,
    sum_nonzero_qubitChoice_joint ha (twoBobChoice ha) 1,
    qubitChoice_bob_marginal
      (by omega : 2 ≤ a + 1) (twoBobChoice ha) 0]
  rw [twoBobChoice_star_val ha]
  simp only [qubitAliceCore_first_one,
    qubitAliceCore_second_one]
  rw [← twoQubit_trace_value]
  ring

theorem twoSetting_sharp_quantum_witness {a : ℕ} (ha : 0 < a) :
    ∃ p : Behavior 2 (a + 1) (TwoSettingCount a) 2,
      IsQuantum p ∧ ¬ IsLocal p ∧
      ∀ y : Fin (TwoSettingCount a),
        LocalOn p (Finset.univ.erase y) := by
  exact twoSetting_explicit_transfer a (twoQubitBehavior ha)
    (twoQubitBehavior_quantum ha) (by
      rw [twoQubit_strict_value ha]
      norm_num)

theorem twoSetting_sharp_all_bob_outputs {a B : ℕ}
    (ha : 0 < a) (hB : 2 ≤ B) :
    SharpBobSettingBound 2 (a + 1) B := by
  obtain ⟨p, hpQ, hpN, hpD⟩ :=
    twoSetting_sharp_quantum_witness ha
  let e := embedBinaryBob hB
  let q : Behavior 2 (a + 1) (TwoSettingCount a) B :=
    mapBobBehavior e p
  refine ⟨q, ?_, ?_, ?_⟩
  · exact binaryBobExtension_quantum hB p hpQ
  · exact binaryBobExtension_nonlocal hB p hpN
  · intro y
    exact binaryBobExtension_localOn hB p
      (Finset.univ.erase y) (hpD y)

end QuantumBell
