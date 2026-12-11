import Init.Data.Rat.Lemmas

/-!
  Formalization of the mathematical content of
  contrapositives.tex
  (https://github.com)

  Focus: Contrapositive unity, reciprocal resonance,
  halving, and residual horizon.
  (Pure Core Lean 4 — no Mathlib required)
-/

namespace JCRIN.Contrapositives

/-! ### 1. Core concrete values used throughout the document -/

/-- Primary state (9-decimal JCRIN anchor) -/
def x : Rat := 987654321 / 1000000000   -- 0.987654321

/-- Spatial complement -/
def x_comp : Rat := 1 - x               -- 0.012345679

/-- Halved primary -/
def half_x : Rat := x / 2               -- 0.4938271605

/-- Halved complement -/
def half_comp : Rat := x_comp / 2       -- 0.0061728395

/-! ### 2. Contrapositive / Equivalency (Unity) Identity
     “If state x exists, then the complement locks the field.”
     Algebraic contrapositive: x + (1 - x) = 1
-/

theorem contrapositive_unity (a : Rat) : a + (1 - a) = 1 := by
  rw [Rat.add_comm, Rat.sub_add_cancel]

theorem unity_primary : x + x_comp = 1 := by
  native_decide

theorem unity_halves : half_x + half_comp = (1 / 2 : Rat) := by
  native_decide

/-! ### 3. Exact reciprocal of the primary state
     Finite 9-decimal anchor vs. repeating 80/81 = 0.987654320987...
-/

theorem recip_primary : (1 / x) = (1000000000 / 987654321 : Rat) := by
  native_decide

theorem recip_half_primary : (1 / half_x) = (2000000000 / 987654321 : Rat) := by
  native_decide

theorem recip_repeating_exact : (1 / (80 / 81 : Rat)) = (81 / 80 : Rat) := by
  native_decide

theorem recip_half_repeating_exact : (1 / (40 / 81 : Rat)) = (81 / 40 : Rat) := by
  native_decide

/-! ### 4. Interaction products (Inversion Axis check)
     As performed numerically in reciprocal_halfs.py
-/

theorem primary_product : (1 / half_x) * half_x = 1 := by
  native_decide

theorem complement_product : (1 / half_comp) * half_comp = 1 := by
  native_decide

/-! ### 5. Scaling under halving (Multiplicative Inverse Resonance)
     The document observes that the complementary reciprocal
     scales linearly by the partition factor 2 (81 → 162 pattern).
-/

theorem complementary_reciprocal_scaling :
    (1 / half_comp) = 2 * (1 / x_comp) := by
  native_decide

/-! ### 6. Residual Horizon
     The product of reciprocal and half-complement approaches 1
     from below, leaving a residual of the form 10^{-P}.
-/

/-- Residual at a given precision depth -/
def residual (P : Nat) : Rat := 1 / ((10 ^ P : Nat) : Rat)

/-- Helper: 10^P ≥ P + 1 for all natural numbers P -/
theorem ten_pow_ge_succ (P : Nat) : P + 1 ≤ 10 ^ P := by
  induction P with
  | zero => simp
  | succ k ih =>
    have h1 : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
    omega

/-- The classic null-sequence statement used in the document -/
theorem residual_tends_to_zero :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ P : Nat, N ≤ P → residual P < ε := by
  intro ε hε
  refine ⟨ε.den, fun P hP => ?_⟩
  have hpow : P + 1 ≤ 10 ^ P := ten_pow_ge_succ P
  have hden : ε.den < 10 ^ P := by omega
  have hnum : (0 : Int) < ε.num := by
    rw [Rat.lt_iff] at hε
    simpa using hε
  have hpos : (0 : Int) < ((10 ^ P : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hne : ((10 ^ P : Nat) : Int) ≠ 0 := by omega
  unfold residual
  rw [Rat.div_def, Rat.one_mul, Rat.lt_iff]
  simp only [Rat.num_inv, Rat.den_inv, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, hne, ↓reduceIte]
  rw [Int.sign_eq_one_of_pos hpos]
  have hlt_int : (ε.den : Int) < ((10 ^ P : Nat) : Int) := Int.ofNat_lt.mpr hden
  have hmul : (1 : Int) * ((10 ^ P : Nat) : Int) ≤ ε.num * ((10 ^ P : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

theorem zero_residual_identity (a b : Rat) (h : a - b = 0) : a = b := by
  rw [← @Rat.sub_add_cancel a b, h, Rat.zero_add]

/-! ### 7. Field-closure summary claimed in the document -/

/-- The concrete primary pair is closed under the unity identity -/
theorem field_closure_unity : x + x_comp = 1 ∧ half_x + half_comp = 1 / 2 :=
  ⟨unity_primary, unity_halves⟩

end JCRIN.Contrapositives
