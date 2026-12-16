import BellSettingBound.QuantumBellLineFamily
/-!
Explicit binary-coordinate Bell coefficients for the line/singleton family.
They preserve every Alice output and the original `Fin K` setting type.
-/

namespace QuantumBell

def lineMismatchConst {a : ℕ} (c : Fin (a + 1)) : ℝ :=
  if c = 0 then 0 else 1

def lineMismatchCoord {a : ℕ} (c : Fin (a + 1))
    (o : {o : Fin (a + 1) // o ≠ 0}) : ℝ :=
  if c = 0 then 1 else if o.1 = c then -1 else 0

theorem lineMismatch_expansion {a : ℕ}
    (c v : Fin (a + 1)) :
    (if v = c then (0 : ℝ) else 1) =
      lineMismatchConst c +
        ∑ o : {o : Fin (a + 1) // o ≠ 0},
          lineMismatchCoord c o *
            (if v = o.1 then (1 : ℝ) else 0) := by
  by_cases hc : c = 0
  · subst c
    simp only [lineMismatchConst, lineMismatchCoord, if_pos,
      one_mul, zero_mul]
    rw [nonzero_select_indicator v]
    split_ifs <;> norm_num
  · by_cases hv : v = 0
    · subst v
      rw [nonzero_select_zero (fun o => lineMismatchCoord c o)]
      simp [lineMismatchConst, hc, Ne.symm hc]
    · rw [nonzero_select_nonzero v hv
        (fun o => lineMismatchCoord c o)]
      by_cases hvc : v = c <;>
        simp [lineMismatchConst, lineMismatchCoord, hc, hvc]

def linePattern {X A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : LineSetting hX hA) (x : Fin X) : Option (Fin A) :=
  match s with
  | .inl i => if x = i then none else some (lineFixedValue hX hA i x)
  | .inr u => some (u.1 x)

def lineMismatchAt {A : ℕ} (p : Option (Fin A)) (v : Fin A) : ℝ :=
  match p with
  | none => 0
  | some c => if v = c then 0 else 1

theorem lineEll_sum_mismatch {X A : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ A)
    (s : LineSetting hX hA) (f : Fin X → Fin A) :
    lineEll hX hA s f =
      -1 + ∑ x : Fin X,
        lineMismatchAt (linePattern hX hA s x) (f x) := by
  cases s with
  | inl i =>
      simp [lineEll, lineMismatchCount, lineMismatchAt,
        linePattern, Nat.cast_sum]
      have hterm (x : Fin X) :
          (match (if x = i then none else
              some (lineFixedValue hX hA i x)) with
            | none => (0 : ℝ)
            | some c => if f x = c then 0 else 1) =
          (if x = i then 0 else if f x = lineFixedValue hX hA i x
            then 0 else 1) := by
        by_cases hx : x = i <;> simp [hx]
      simp_rw [hterm]
      ring
  | inr u =>
      simp only [lineEll, lineMismatchCount, lineMismatchAt,
        linePattern, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_zero, Nat.cast_one]
      ring

def linePatternConst {a : ℕ} (p : Option (Fin (a + 1))) : ℝ :=
  match p with
  | none => 0
  | some c => lineMismatchConst c

def linePatternCoord {a : ℕ} (p : Option (Fin (a + 1)))
    (o : {o : Fin (a + 1) // o ≠ 0}) : ℝ :=
  match p with
  | none => 0
  | some c => lineMismatchCoord c o

theorem lineMismatchAt_expansion {a : ℕ}
    (p : Option (Fin (a + 1))) (v : Fin (a + 1)) :
    lineMismatchAt p v = linePatternConst p +
      ∑ o : {o : Fin (a + 1) // o ≠ 0},
        linePatternCoord p o *
          (if v = o.1 then (1 : ℝ) else 0) := by
  cases p with
  | none => simp [lineMismatchAt, linePatternConst, linePatternCoord]
  | some c =>
      simpa [lineMismatchAt, linePatternConst, linePatternCoord] using
        lineMismatch_expansion c v

def lineBaseIndex {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) (s : LineSetting hX hA) : ℝ :=
  -1 + ∑ x : Fin X, linePatternConst (linePattern hX hA s x)

def lineCoordIndex {X a : ℕ} (hX : 3 ≤ X)
    (hA : 2 ≤ a + 1) (s : LineSetting hX hA)
    (x : Fin X) (o : {o : Fin (a + 1) // o ≠ 0}) : ℝ :=
  linePatternCoord (linePattern hX hA s x) o

theorem lineEllIndex_expansion {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (s : LineSetting hX hA)
    (f : Fin X → Fin (a + 1)) :
    lineEll hX hA s f =
      lineBaseIndex hX hA s +
        ∑ x : Fin X,
          ∑ o : {o : Fin (a + 1) // o ≠ 0},
            lineCoordIndex hX hA s x o *
              (if f x = o.1 then (1 : ℝ) else 0) := by
  rw [lineEll_sum_mismatch]
  simp_rw [lineMismatchAt_expansion]
  simp only [Finset.sum_add_distrib]
  simp [lineBaseIndex, lineCoordIndex]
  ring

noncomputable def lineBaseFin {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (y : Fin ((a + 1) ^ X - X * ((a + 1) - 1))) : ℝ :=
  lineBaseIndex hX hA ((lineSettingOriginalEquiv hX hA).symm y)

noncomputable def lineCoordFin {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (y : Fin ((a + 1) ^ X - X * ((a + 1) - 1)))
    (x : Fin X) (o : {o : Fin (a + 1) // o ≠ 0}) : ℝ :=
  lineCoordIndex hX hA ((lineSettingOriginalEquiv hX hA).symm y) x o

theorem lineEllFin_expansion {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (y : Fin ((a + 1) ^ X - X * ((a + 1) - 1)))
    (f : Fin X → Fin (a + 1)) :
    lineEllFin hX hA y f =
      lineBaseFin hX hA y +
        ∑ x : Fin X,
          ∑ o : {o : Fin (a + 1) // o ≠ 0},
            lineCoordFin hX hA y x o *
              (if f x = o.1 then (1 : ℝ) else 0) :=
  lineEllIndex_expansion hX hA
    ((lineSettingOriginalEquiv hX hA).symm y) f

noncomputable def lineBellLinear {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1) :
    BinaryCoord X a ((a + 1) ^ X - X * ((a + 1) - 1))
      →ₗ[ℝ] ℝ :=
  additiveFamilyLinear (fun _ _ => 0)
    (lineBaseFin hX hA) (lineCoordFin hX hA)

theorem lineBellLinear_deterministic {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (f : Fin X → Fin (a + 1))
    (β : Fin ((a + 1) ^ X - X * ((a + 1) - 1)) → Fin 2) :
    (1 : ℝ) + lineBellLinear hX hA (deterministicCoord f β) =
      BellScore (fun _ => (1 : ℝ)) (lineEllFin hX hA) f β := by
  rw [lineBellLinear, additiveFamilyLinear_deterministic]
  simp only [BellScore]
  simp_rw [lineEllFin_expansion hX hA]
  simp

theorem line_explicit_transfer {X a : ℕ}
    (hX : 3 ≤ X) (ha : 0 < a)
    (Q : Behavior X (a + 1)
      ((a + 1) ^ X - X * ((a + 1) - 1)) 2)
    (hQ : IsQuantum Q)
    (hneg : (1 : ℝ) +
      lineBellLinear hX (by omega : 2 ≤ a + 1)
        (coordOfBehavior ⟨0, by omega⟩
          ((lineSettingOriginalEquiv hX
            (by omega : 2 ≤ a + 1))
            (Sum.inl ⟨0, by omega⟩)) Q) < 0) :
    ∃ p : Behavior X (a + 1)
        ((a + 1) ^ X - X * ((a + 1) - 1)) 2,
      IsQuantum p ∧ ¬ IsLocal p ∧
      ∀ y, LocalOn p (Finset.univ.erase y) :=
  quantum_facet_witness_to_all_local_deletions
    (⟨0, by omega⟩ : Fin X)
    ((lineSettingOriginalEquiv hX (by omega : 2 ≤ a + 1))
      (Sum.inl ⟨0, by omega⟩))
    1 (lineBellLinear hX (by omega : 2 ≤ a + 1))
    (fun _ => 1)
    (lineEllFin hX (by omega : 2 ≤ a + 1))
    (lineEllFin_base hX (by omega : 2 ≤ a + 1))
    (lineEllFin_zero_proportional hX ha)
    (lineEllFin_weight_rank hX ha)
    (lineBellLinear_deterministic hX (by omega : 2 ≤ a + 1))
    (lineEllFin_nonzero hX (by omega : 2 ≤ a + 1))
    Q hQ hneg

theorem lineBellLinear_apply_index {X a : ℕ}
    (hX : 3 ≤ X) (hA : 2 ≤ a + 1)
    (v : BinaryCoord X a ((a + 1) ^ X - X * ((a + 1) - 1))) :
    lineBellLinear hX hA v =
      ∑ s : LineSetting hX hA,
        (lineBaseIndex hX hA s *
          v (CoordIndex.bob ((lineSettingOriginalEquiv hX hA) s)) +
          ∑ x : Fin X,
            ∑ o : {o : Fin (a + 1) // o ≠ 0},
              lineCoordIndex hX hA s x o *
                v (CoordIndex.joint x o
                  ((lineSettingOriginalEquiv hX hA) s))) := by
  rw [lineBellLinear, additiveFamilyLinear_apply]
  simp only [zero_mul, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  let e := lineSettingOriginalEquiv hX hA
  have hsum := Fintype.sum_equiv e
    (fun s : LineSetting hX hA =>
      lineBaseIndex hX hA s * v (CoordIndex.bob (e s)) +
        ∑ x : Fin X,
          ∑ o : {o : Fin (a + 1) // o ≠ 0},
            lineCoordIndex hX hA s x o *
              v (CoordIndex.joint x o (e s)))
    (fun y : Fin ((a + 1) ^ X - X * ((a + 1) - 1)) =>
      lineBaseFin hX hA y * v (CoordIndex.bob y) +
        ∑ x : Fin X,
          ∑ o : {o : Fin (a + 1) // o ≠ 0},
            lineCoordFin hX hA y x o *
              v (CoordIndex.joint x o y))
    (fun s => by simp [e, lineBaseFin, lineCoordFin])
  simpa [e] using hsum.symm

end QuantumBell
