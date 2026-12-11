import Init.Data.Rat.Lemmas

/-!
  Integrated formalization

  Residual-to-zero chain that recovers 0.999… = 1 and 0.333… = 1/3
  together with the concrete contrapositive / reciprocal-halves
  constructions from:

    • contrapositives.tex
    • reciprocal_halfs.py
    • proofed_to1.tex
    • dividing_1and3.py
    • ⅓.tex
    • residual_subtraction.py

  Repository: https://github.com/TheAstrographer/Dividing-by-1-and-3
  (Pure Core Lean 4 — no Mathlib required)
-/

namespace DividingByOneAndThree

/-! ####################################################################
    Part I – Residual-to-zero argument (0.999… = 1 → 1/3)
##################################################################### -/

/-- Residual distance to 1: 10^{-n} -/
def residual (n : Nat) : Rat := 1 / ((10 ^ n : Nat) : Rat)

/-- Finite truncation with n nines: 1 - 10^{-n} -/
def s (n : Nat) : Rat := 1 - residual n

theorem residual_eq (n : Nat) : 1 - s n = residual n := by
  unfold s
  have h1 : (1 - residual n) + residual n = 1 := Rat.sub_add_cancel
  calc 1 - (1 - residual n)
      = ((1 - residual n) + residual n) - (1 - residual n) := by rw [h1]
    _ = (residual n + (1 - residual n)) - (1 - residual n) := by rw [Rat.add_comm]
    _ = residual n := Rat.add_sub_cancel

/-- Helper: 10^n ≥ n + 1 for all natural numbers n -/
theorem ten_pow_ge_succ (n : Nat) : n + 1 ≤ 10 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 10 ^ (k + 1) = 10 ^ k * 10 := Nat.pow_succ 10 k
    omega

/-- Residual tends to 0: ∀ ε > 0, ∃ N, ∀ n ≥ N, residual n < ε -/
theorem residual_tendsto_zero :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → residual n < ε := by
  intro ε hε
  refine ⟨ε.den, fun n hn => ?_⟩
  have hpow : n + 1 ≤ 10 ^ n := ten_pow_ge_succ n
  have hden : ε.den < 10 ^ n := by omega
  have hnum : (0 : Int) < ε.num := by
    rw [Rat.lt_iff] at hε
    simpa using hε
  have hpos : (0 : Int) < ((10 ^ n : Nat) : Int) :=
    Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  have hne : ((10 ^ n : Nat) : Int) ≠ 0 := by omega
  unfold residual
  rw [Rat.div_def, Rat.one_mul, Rat.lt_iff]
  simp only [Rat.num_inv, Rat.den_inv, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, hne, ↓reduceIte]
  rw [Int.sign_eq_one_of_pos hpos]
  have hlt_int : (ε.den : Int) < ((10 ^ n : Nat) : Int) := Int.ofNat_lt.mpr hden
  have hmul : (1 : Int) * ((10 ^ n : Nat) : Int) ≤ ε.num * ((10 ^ n : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

/-- Finite truncation s(n) tends to 1: ∀ ε > 0, ∃ N, ∀ n ≥ N, 1 - s n < ε -/
theorem s_tendsto_one :
    ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → 1 - s n < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := residual_tendsto_zero ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [residual_eq]
  exact hN n hn

theorem zero_residual_identity {a b : Rat} (h : a - b = 0) : a = b := by
  rw [← @Rat.sub_add_cancel a b, h, Rat.zero_add]

/-! Algebraic forms now justified by the residual argument -/

theorem classic_algebraic (x : Rat) (hx : 9 * x = 3) : x = 1 / 3 := by
  have h3 : x = 3 / 9 := by
    rw [← hx, Rat.mul_comm, Rat.mul_div_cancel (h := by native_decide)]
  rw [h3]
  native_decide

theorem scaled_algebraic (x : Rat) (hx : (9 / 10 : Rat) * x = 3 / 10) :
    x = 1 / 3 := by
  have h1 : x = (3 / 10 : Rat) / (9 / 10 : Rat) := by
    rw [← hx, Rat.mul_comm, Rat.mul_div_cancel (h := by native_decide)]
  rw [h1]
  native_decide

theorem scaled_exact : (9 / 10 : Rat) * (1 / 3) = 3 / 10 := by native_decide
theorem division_form : (3 / 10 : Rat) / (9 / 10) = 1 / 3 := by native_decide

/-! ####################################################################
    Part II – Concrete values & Contrapositive unity
              (from contrapositives.tex)
##################################################################### -/

/-- Primary 9-decimal anchor used in contrapositives.tex -/
def x : Rat := 987654321 / 1000000000          -- 0.987654321

/-- Spatial complement -/
def x_comp : Rat := 1 - x                      -- 0.012345679

/-- Halved values (also appear in reciprocal_halfs.py) -/
def half_x    : Rat := x / 2                   -- 0.4938271605
def half_comp : Rat := x_comp / 2              -- 0.0061728395

/-- Contrapositive / Equivalency identity
    “If state x exists, then the complement locks the field.” -/
theorem contrapositive_unity (a : Rat) : a + (1 - a) = 1 := by
  rw [Rat.add_comm, Rat.sub_add_cancel]

theorem unity_primary : x + x_comp = 1 := by
  native_decide

theorem unity_halves : half_x + half_comp = 1 / 2 := by
  native_decide

/-! ####################################################################
    Part III – Reciprocals & Halves
              (contrapositives.tex + reciprocal_halfs.py)
##################################################################### -/

/-- Reciprocal of the 9-decimal anchor vs. exact repeating 80/81 -/
theorem recip_primary : (1 / x) = (1000000000 / 987654321 : Rat) := by
  native_decide

theorem recip_repeating_exact : (1 / (80 / 81 : Rat)) = (81 / 80 : Rat) := by
  native_decide

theorem recip_half_primary : (1 / half_x) = (2000000000 / 987654321 : Rat) := by
  native_decide

theorem recip_half_repeating_exact : (1 / (40 / 81 : Rat)) = (81 / 40 : Rat) := by
  native_decide

/-- Interaction products (Inversion Axis check from reciprocal_halfs.py) -/
theorem primary_product    : (1 / half_x)    * half_x    = 1 := by native_decide
theorem complement_product : (1 / half_comp) * half_comp = 1 := by native_decide

/-- Linear scaling of the complementary reciprocal under halving
    (81 → 162 pattern noted in contrapositives.tex) -/
theorem complementary_reciprocal_scaling :
    (1 / half_comp) = 2 * (1 / x_comp) := by
  native_decide

/-! ####################################################################
    Part IV – Summary of the whole development
##################################################################### -/

theorem full_summary :
    -- Residual chain
    (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → residual n < ε)
    ∧ (∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → 1 - s n < ε)
    -- Concrete unity
    ∧ x + x_comp = 1
    ∧ half_x + half_comp = 1 / 2
    -- Reciprocal facts
    ∧ (1 / x) = 1000000000 / 987654321
    ∧ (1 / (80 / 81 : Rat)) = 81 / 80
    ∧ (1 / half_x) * half_x = 1
    -- Algebraic recovery of 1/3
    ∧ (9 / 10 : Rat) * (1 / 3) = 3 / 10
    ∧ (3 / 10 : Rat) / (9 / 10) = 1 / 3 :=
  ⟨ residual_tendsto_zero
  , s_tendsto_one
  , unity_primary
  , unity_halves
  , recip_primary
  , recip_repeating_exact
  , primary_product
  , scaled_exact
  , division_form
  ⟩

end DividingByOneAndThree
 
