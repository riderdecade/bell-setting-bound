import BellSettingBound.QuantumBellModel
/-!
Real affine coordinates for normalized nonsignaling behaviors with binary Bob
outputs. The zero deterministic strategy is the origin; each coordinate is a
finite Alice marginal, Bob marginal, or joint marginal.
-/

namespace QuantumBell

inductive CoordIndex (X A Y : ℕ) where
  | alice (x : Fin X) (a : {a : Fin (A + 1) // a ≠ 0})
  | bob (y : Fin Y)
  | joint (x : Fin X) (a : {a : Fin (A + 1) // a ≠ 0}) (y : Fin Y)
  deriving DecidableEq, Fintype

abbrev BinaryCoord (X A Y : ℕ) := CoordIndex X A Y → ℝ

def deterministicCoord {X A Y : ℕ}
    (f : Fin X → Fin (A + 1)) (g : Fin Y → Fin 2) :
    BinaryCoord X A Y :=
  fun
    | .alice x a => if f x = a.1 then 1 else 0
    | .bob y => if g y = 1 then 1 else 0
    | .joint x a y => if f x = a.1 ∧ g y = 1 then 1 else 0

def zeroAlice (X A : ℕ) : Fin X → Fin (A + 1) := fun _ => 0
def zeroBob (Y : ℕ) : Fin Y → Fin 2 := fun _ => 0

def singleAlice {X A : ℕ} (x : Fin X) (a : Fin (A + 1)) :
    Fin X → Fin (A + 1) := fun z => if z = x then a else 0

def singleBob {Y : ℕ} (y : Fin Y) :
    Fin Y → Fin 2 := fun z => if z = y then 1 else 0

theorem deterministicCoord_zero (X A Y : ℕ) :
    deterministicCoord (zeroAlice X A) (zeroBob Y) =
      (0 : BinaryCoord X A Y) := by
  funext i
  cases i with
  | alice x a =>
      have h0 : (0 : Fin (A + 1)) ≠ a.1 := Ne.symm a.property
      simp [deterministicCoord, zeroAlice, h0]
  | bob y =>
      simp [deterministicCoord, zeroBob]
  | joint x a y =>
      simp [deterministicCoord, zeroAlice, zeroBob]

theorem deterministicCoord_singleAlice
    {X A Y : ℕ} (x : Fin X)
    (a : {a : Fin (A + 1) // a ≠ 0}) :
    deterministicCoord (singleAlice x a.1) (zeroBob Y) =
      (Pi.single (CoordIndex.alice x a) (1 : ℝ) :
        BinaryCoord X A Y) := by
  funext i
  cases i with
  | alice z c =>
      by_cases hzx : z = x
      · subst z
        by_cases hca : c = a
        · subst c
          simp [deterministicCoord, singleAlice]
        · have hca' : a.1 ≠ c.1 := by
            intro heq
            exact hca (Subtype.ext heq.symm)
          simp [deterministicCoord, singleAlice, hca, hca']
      · have hzero : (0 : Fin (A + 1)) ≠ c.1 := Ne.symm c.property
        simp [deterministicCoord, singleAlice, hzx, hzero]
  | bob z =>
      simp [deterministicCoord, zeroBob]
  | joint z c y =>
      simp [deterministicCoord, zeroBob]

theorem deterministicCoord_singleBob
    {X A Y : ℕ} (y : Fin Y) :
    deterministicCoord (zeroAlice X A) (singleBob y) =
      (Pi.single (CoordIndex.bob y) (1 : ℝ) :
        BinaryCoord X A Y) := by
  funext i
  cases i with
  | alice x a =>
      have hzero : (0 : Fin (A + 1)) ≠ a.1 := Ne.symm a.property
      simp [deterministicCoord, zeroAlice, hzero]
  | bob z =>
      by_cases hzy : z = y
      · subst z
        simp [deterministicCoord, singleBob]
      · simp [deterministicCoord, singleBob, hzy]
  | joint x a z =>
      have hzero : (0 : Fin (A + 1)) ≠ a.1 := Ne.symm a.property
      simp [deterministicCoord, zeroAlice, hzero]

theorem deterministicCoord_singleJoint
    {X A Y : ℕ} (x : Fin X)
    (a : {a : Fin (A + 1) // a ≠ 0}) (y : Fin Y) :
    deterministicCoord (singleAlice x a.1) (singleBob y) -
      deterministicCoord (singleAlice x a.1) (zeroBob Y) -
      deterministicCoord (zeroAlice X A) (singleBob y) =
        (Pi.single (CoordIndex.joint x a y) (1 : ℝ) :
          BinaryCoord X A Y) := by
  funext i
  cases i with
  | alice z c =>
      have hz : deterministicCoord (singleAlice x a.1) (singleBob y)
          (CoordIndex.alice z c) =
          deterministicCoord (singleAlice x a.1) (zeroBob Y)
            (CoordIndex.alice z c) := rfl
      simp [Pi.sub_apply, hz, deterministicCoord, zeroAlice,
        Ne.symm c.property]
  | bob z =>
      have hz : deterministicCoord (singleAlice x a.1) (singleBob y)
          (CoordIndex.bob z) =
          deterministicCoord (zeroAlice X A) (singleBob y)
            (CoordIndex.bob z) := rfl
      simp [Pi.sub_apply, hz, deterministicCoord, zeroBob]
  | joint z c w =>
      by_cases hzx : z = x
      · subst z
        by_cases hca : c = a
        · subst c
          by_cases hwy : w = y
          · subst w
            have hzero : (0 : Fin (A + 1)) ≠ a.1 := Ne.symm a.property
            simp [Pi.sub_apply, deterministicCoord, singleAlice,
              singleBob, zeroAlice, zeroBob, hzero]
          · have hzero : (0 : Fin (A + 1)) ≠ a.1 := Ne.symm a.property
            simp [Pi.sub_apply, deterministicCoord, singleAlice,
              singleBob, zeroAlice, zeroBob, hwy, hzero]
        · have hca' : a.1 ≠ c.1 := by
            intro heq
            exact hca (Subtype.ext heq.symm)
          have hzero : (0 : Fin (A + 1)) ≠ c.1 := Ne.symm c.property
          simp [Pi.sub_apply, deterministicCoord, singleAlice,
            singleBob, zeroAlice, zeroBob, hca, hca', hzero]
      · have hzero : (0 : Fin (A + 1)) ≠ c.1 := Ne.symm c.property
        simp [Pi.sub_apply, deterministicCoord, singleAlice,
          singleBob, zeroAlice, zeroBob, hzx, hzero]

def DeterministicCoords (X A Y : ℕ) : Set (BinaryCoord X A Y) :=
  {v | ∃ (f : Fin X → Fin (A + 1)) (g : Fin Y → Fin 2),
    v = deterministicCoord f g}

theorem deterministicCoord_mem
    {X A Y : ℕ} (f : Fin X → Fin (A + 1))
    (g : Fin Y → Fin 2) :
    deterministicCoord f g ∈ DeterministicCoords X A Y :=
  ⟨f, g, rfl⟩

theorem deterministicCoords_span_top (X A Y : ℕ) :
    Submodule.span ℝ (DeterministicCoords X A Y) = ⊤ := by
  let P := Submodule.span ℝ (DeterministicCoords X A Y)
  have hbasis (i : CoordIndex X A Y) :
      (Pi.single i (1 : ℝ) : BinaryCoord X A Y) ∈ P := by
    cases i with
    | alice x a =>
        rw [← deterministicCoord_singleAlice x a]
        exact Submodule.subset_span
          (deterministicCoord_mem (singleAlice x a.1) (zeroBob Y))
    | bob y =>
        rw [← deterministicCoord_singleBob y]
        exact Submodule.subset_span
          (deterministicCoord_mem (zeroAlice X A) (singleBob y))
    | joint x a y =>
        rw [← deterministicCoord_singleJoint x a y]
        have hBoth : deterministicCoord (singleAlice x a.1) (singleBob y) ∈ P :=
          Submodule.subset_span
            (deterministicCoord_mem (singleAlice x a.1) (singleBob y))
        have hAlice : deterministicCoord (singleAlice x a.1) (zeroBob Y) ∈ P :=
          Submodule.subset_span
            (deterministicCoord_mem (singleAlice x a.1) (zeroBob Y))
        have hBob : deterministicCoord (zeroAlice X A) (singleBob y) ∈ P :=
          Submodule.subset_span
            (deterministicCoord_mem (zeroAlice X A) (singleBob y))
        exact Submodule.sub_mem P (Submodule.sub_mem P hBoth hAlice) hBob
  apply top_unique
  intro v _
  rw [pi_eq_sum_univ' v]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem P _ (hbasis i)

theorem affine_vanish_on_deterministic
    (X A Y : ℕ) (k : ℝ)
    (L : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (h : ∀ (f : Fin X → Fin (A + 1)) (g : Fin Y → Fin 2),
      k + L (deterministicCoord f g) = 0) :
    k = 0 ∧ L = 0 := by
  have hk : k = 0 := by
    have h0 := h (zeroAlice X A) (zeroBob Y)
    rw [deterministicCoord_zero, map_zero] at h0
    linarith
  have hL : L = 0 := by
    have hker : DeterministicCoords X A Y ⊆ LinearMap.ker L := by
      rintro v ⟨f, g, rfl⟩
      have hv := h f g
      rw [hk] at hv
      simpa using hv
    have hspan : (⊤ : Submodule ℝ (BinaryCoord X A Y)) ≤
        LinearMap.ker L := by
      rw [← deterministicCoords_span_top X A Y]
      exact Submodule.span_le.mpr hker
    have htop : LinearMap.ker L = ⊤ := top_unique hspan
    apply LinearMap.ext
    intro v
    have hv : v ∈ LinearMap.ker L := by rw [htop]; trivial
    simpa using hv
  exact ⟨hk, hL⟩

theorem deterministicCoord_bob_decomposition
    {X A Y : ℕ} (f : Fin X → Fin (A + 1))
    (g : Fin Y → Fin 2) :
    deterministicCoord f g =
      deterministicCoord f (zeroBob Y) +
        ∑ y : Fin Y,
          (if g y = 1 then (1 : ℝ) else 0) •
            (deterministicCoord f (singleBob y) -
              deterministicCoord f (zeroBob Y)) := by
  funext i
  cases i with
  | alice x a =>
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.sub_apply]
      simp [deterministicCoord, zeroBob]
  | bob z =>
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.sub_apply]
      simp [deterministicCoord, zeroBob, singleBob]
  | joint x a z =>
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.sub_apply]
      simp [deterministicCoord, zeroBob, singleBob]
      by_cases hfa : f x = a.1 <;> simp [hfa]

def affineBaseline {X A Y : ℕ}
    (k : ℝ) (L : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (f : Fin X → Fin (A + 1)) : ℝ :=
  k + L (deterministicCoord f (zeroBob Y))

def affineBobCoefficient {X A Y : ℕ}
    (L : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (f : Fin X → Fin (A + 1)) (y : Fin Y) : ℝ :=
  L (deterministicCoord f (singleBob y) -
    deterministicCoord f (zeroBob Y))

theorem affine_eval_deterministic
    {X A Y : ℕ} (k : ℝ)
    (L : BinaryCoord X A Y →ₗ[ℝ] ℝ)
    (f : Fin X → Fin (A + 1)) (g : Fin Y → Fin 2) :
    k + L (deterministicCoord f g) =
      affineBaseline k L f +
        ∑ y : Fin Y,
          if g y = 1 then affineBobCoefficient L f y else 0 := by
  rw [deterministicCoord_bob_decomposition]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  simp [affineBaseline, affineBobCoefficient]
  ring

def deterministicBehavior {X A Y B : ℕ}
    (f : Fin X → Fin A) (g : Fin Y → Fin B) :
    Behavior X A Y B :=
  fun x a y b => if f x = a ∧ g y = b then 1 else 0

def IsNormalizedNoSignaling {X A Y B : ℕ}
    (p : Behavior X A Y B) : Prop :=
  (∀ x y, (∑ a, ∑ b, p x a y b) = 1) ∧
  (∀ x a y z, (∑ b, p x a y b) = ∑ b, p x a z b) ∧
  (∀ x z y b, (∑ a, p x a y b) = ∑ a, p z a y b)

theorem deterministicBehavior_nonsignaling
    {X A Y B : ℕ} (f : Fin X → Fin A) (g : Fin Y → Fin B) :
    IsNormalizedNoSignaling (deterministicBehavior f g) := by
  have hsum_b (x : Fin X) (a : Fin A) (y : Fin Y) :
      (∑ b : Fin B, deterministicBehavior f g x a y b) =
        if f x = a then (1 : ℝ) else 0 := by
    by_cases hfa : f x = a
    · simp [deterministicBehavior, hfa, eq_comm]
    · simp [deterministicBehavior, hfa]
  have hsum_a (x : Fin X) (y : Fin Y) (b : Fin B) :
      (∑ a : Fin A, deterministicBehavior f g x a y b) =
        if g y = b then (1 : ℝ) else 0 := by
    by_cases hgb : g y = b
    · simp [deterministicBehavior, hgb, eq_comm]
    · simp [deterministicBehavior, hgb]
  constructor
  · intro x y
    simp_rw [hsum_b]
    simp [eq_comm]
  constructor
  · intro x a y z
    rw [hsum_b, hsum_b]
  · intro x z y b
    rw [hsum_a, hsum_a]

theorem quantum_alice_nonsignaling
    {X A Y B : ℕ} (p : Behavior X A Y B)
    (hp : IsQuantum p) :
    ∀ x a y z, (∑ b, p x a y b) = ∑ b, p x a z b := by
  obtain ⟨dA, dB, _, _, ρ, M, N, _, _, _, _, _, hN, hBorn⟩ := hp
  have hsum (x : Fin X) (a : Fin A) (y : Fin Y) :
      ((∑ b, p x a y b : ℝ) : ℂ) =
        Matrix.trace (ρ * Matrix.kronecker (M x a) 1) := by
    calc
      ((∑ b, p x a y b : ℝ) : ℂ) =
          ∑ b, (p x a y b : ℂ) := by norm_cast
      _ = ∑ b, Matrix.trace
          (ρ * Matrix.kronecker (M x a) (N y b)) := by
        apply Finset.sum_congr rfl
        intro b _
        exact hBorn x a y b
      _ = Matrix.trace (ρ * Matrix.kronecker (M x a) 1) :=
        trace_born_sum_right ρ (M x a) (N y) (hN y)
  intro x a y z
  apply Complex.ofReal_injective
  rw [hsum x a y, hsum x a z]

theorem quantum_bob_nonsignaling
    {X A Y B : ℕ} (p : Behavior X A Y B)
    (hp : IsQuantum p) :
    ∀ x z y b, (∑ a, p x a y b) = ∑ a, p z a y b := by
  obtain ⟨dA, dB, _, _, ρ, M, N, _, _, _, _, hM, _, hBorn⟩ := hp
  have hsum (x : Fin X) (y : Fin Y) (b : Fin B) :
      ((∑ a, p x a y b : ℝ) : ℂ) =
        Matrix.trace (ρ * Matrix.kronecker 1 (N y b)) := by
    calc
      ((∑ a, p x a y b : ℝ) : ℂ) =
          ∑ a, (p x a y b : ℂ) := by norm_cast
      _ = ∑ a, Matrix.trace
          (ρ * Matrix.kronecker (M x a) (N y b)) := by
        apply Finset.sum_congr rfl
        intro a _
        exact hBorn x a y b
      _ = Matrix.trace (ρ * Matrix.kronecker 1 (N y b)) :=
        trace_born_sum_left ρ (M x) (N y b) (hM x)
  intro x z y b
  apply Complex.ofReal_injective
  rw [hsum x y b, hsum z y b]

theorem quantum_normalized
    {X A Y B : ℕ} (p : Behavior X A Y B)
    (hp : IsQuantum p) :
    ∀ x y, (∑ a, ∑ b, p x a y b) = 1 := by
  obtain ⟨dA, dB, _, _, ρ, M, N, _, hρtrace, _, _, hM, hN, hBorn⟩ := hp
  intro x y
  apply Complex.ofReal_injective
  calc
    (((∑ a, ∑ b, p x a y b) : ℝ) : ℂ) =
        ∑ a, ∑ b, (p x a y b : ℂ) := by norm_cast
    _ = ∑ a, ∑ b, Matrix.trace
        (ρ * Matrix.kronecker (M x a) (N y b)) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact hBorn x a y b
    _ = ∑ a, Matrix.trace (ρ * Matrix.kronecker (M x a) 1) := by
      apply Finset.sum_congr rfl
      intro a _
      exact trace_born_sum_right ρ (M x a) (N y) (hN y)
    _ = Matrix.trace (ρ * Matrix.kronecker 1 1) :=
      trace_born_sum_left ρ (M x) 1 (hM x)
    _ = (1 : ℂ) := by
      change Matrix.trace
        (ρ * Matrix.kroneckerMap (· * ·)
          (1 : Matrix (Fin dA) (Fin dA) ℂ)
          (1 : Matrix (Fin dB) (Fin dB) ℂ)) = 1
      rw [Matrix.one_kronecker_one, Matrix.mul_one]
      exact hρtrace

theorem quantum_nonsignaling
    {X A Y B : ℕ} (p : Behavior X A Y B)
    (hp : IsQuantum p) : IsNormalizedNoSignaling p :=
  ⟨quantum_normalized p hp,
    quantum_alice_nonsignaling p hp,
    quantum_bob_nonsignaling p hp⟩

def coordOfBehavior {X A Y : ℕ}
    (x₀ : Fin X) (y₀ : Fin Y)
    (p : Behavior X (A + 1) Y 2) : BinaryCoord X A Y :=
  fun
    | .alice x a => ∑ b : Fin 2, p x a.1 y₀ b
    | .bob y => ∑ a : Fin (A + 1), p x₀ a y 1
    | .joint x a y => p x a.1 y 1

theorem coordOf_deterministicBehavior
    {X A Y : ℕ} (x₀ : Fin X) (y₀ : Fin Y)
    (f : Fin X → Fin (A + 1)) (g : Fin Y → Fin 2) :
    coordOfBehavior x₀ y₀ (deterministicBehavior f g) =
      deterministicCoord f g := by
  funext i
  cases i with
  | alice x a =>
      by_cases hfa : f x = a.1
      · simp [coordOfBehavior, deterministicBehavior,
          deterministicCoord, hfa]
      · simp [coordOfBehavior, deterministicBehavior,
          deterministicCoord, hfa]
  | bob y =>
      by_cases hgy : g y = 1
      · simp [coordOfBehavior, deterministicBehavior,
          deterministicCoord, hgy]
      · simp [coordOfBehavior, deterministicBehavior,
          deterministicCoord, hgy]
  | joint x a y =>
      simp [coordOfBehavior, deterministicBehavior,
        deterministicCoord]

theorem coordOfBehavior_injective_on_nonsignaling
    {X A Y : ℕ} (x₀ : Fin X) (y₀ : Fin Y)
    (p q : Behavior X (A + 1) Y 2)
    (hp : IsNormalizedNoSignaling p)
    (hq : IsNormalizedNoSignaling q)
    (hcoord : coordOfBehavior x₀ y₀ p = coordOfBehavior x₀ y₀ q) :
    p = q := by
  funext x a y b
  have hnonzero (a : Fin (A + 1)) (ha : a ≠ 0) (b : Fin 2) :
      p x a y b = q x a y b := by
    have hjoint := congrFun hcoord (CoordIndex.joint x ⟨a, ha⟩ y)
    change p x a y 1 = q x a y 1 at hjoint
    have hAlice := congrFun hcoord (CoordIndex.alice x ⟨a, ha⟩)
    change (∑ b : Fin 2, p x a y₀ b) =
      ∑ b : Fin 2, q x a y₀ b at hAlice
    have hmarg : (∑ b : Fin 2, p x a y b) =
        ∑ b : Fin 2, q x a y b := by
      rw [hp.2.1 x a y y₀, hq.2.1 x a y y₀]
      exact hAlice
    by_cases hb : b = 1
    · subst b
      exact hjoint
    · have hb0 : b = 0 := by fin_cases b <;> simp_all
      subst b
      simp only [Fin.sum_univ_two] at hmarg
      linarith
  have hsum1 : (∑ a : Fin (A + 1), p x a y 1) =
      ∑ a : Fin (A + 1), q x a y 1 := by
    have hBob := congrFun hcoord (CoordIndex.bob y)
    change (∑ a : Fin (A + 1), p x₀ a y 1) =
      ∑ a : Fin (A + 1), q x₀ a y 1 at hBob
    rw [hp.2.2 x x₀ y 1, hq.2.2 x x₀ y 1]
    exact hBob
  have hsum0 : (∑ a : Fin (A + 1), p x a y 0) =
      ∑ a : Fin (A + 1), q x a y 0 := by
    have hpNorm : (∑ a : Fin (A + 1), p x a y 0) +
        (∑ a : Fin (A + 1), p x a y 1) = 1 := by
      simpa only [Fin.sum_univ_two, Finset.sum_add_distrib] using hp.1 x y
    have hqNorm : (∑ a : Fin (A + 1), q x a y 0) +
        (∑ a : Fin (A + 1), q x a y 1) = 1 := by
      simpa only [Fin.sum_univ_two, Finset.sum_add_distrib] using hq.1 x y
    linarith
  by_cases ha : a = 0
  · subst a
    have hother :
        (∑ c ∈ (Finset.univ : Finset (Fin (A + 1))).erase 0,
          p x c y b) =
        (∑ c ∈ (Finset.univ : Finset (Fin (A + 1))).erase 0,
          q x c y b) := by
      apply Finset.sum_congr rfl
      intro c hc
      exact hnonzero c (Finset.ne_of_mem_erase hc) b
    have hpDecomp := (Finset.univ : Finset (Fin (A + 1))).sum_erase_add
      (fun c => p x c y b) (Finset.mem_univ (0 : Fin (A + 1)))
    have hqDecomp := (Finset.univ : Finset (Fin (A + 1))).sum_erase_add
      (fun c => q x c y b) (Finset.mem_univ (0 : Fin (A + 1)))
    have hsum : (∑ c : Fin (A + 1), p x c y b) =
        ∑ c : Fin (A + 1), q x c y b := by
      by_cases hb : b = 0
      · subst b
        exact hsum0
      · have hb1 : b = 1 := by fin_cases b <;> simp_all
        subst b
        exact hsum1
    linarith [hsum]
  · exact hnonzero a ha b

end QuantumBell
