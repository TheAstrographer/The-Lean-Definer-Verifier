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
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Topology.Basic
import Mathlib.Tactic

namespace DividingByOneAndThree

/-! ####################################################################
    Part I – Residual-to-zero argument (0.999… = 1 → 1/3)
##################################################################### -/

/-- Finite truncation with n nines -/
def s (n : ℕ) : ℝ := 1 - (10 : ℝ)⁻¹ ^ n

/-- Residual distance to 1 -/
def residual (n : ℕ) : ℝ := (10 : ℝ)⁻¹ ^ n

theorem residual_eq (n : ℕ) : 1 - s n = residual n := by
  simp [s, residual]

theorem residual_tendsto_zero :
    Filter.Tendsto residual Filter.atTop (nhds 0) := by
  have : residual = fun n => ((10 : ℝ)⁻¹) ^ n := rfl
  rw [this]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem s_tendsto_one :
    Filter.Tendsto s Filter.atTop (nhds 1) := by
  simpa [s, residual] using residual_tendsto_zero.const_sub 1

theorem zero_residual_identity {a b : ℝ} (h : a - b = 0) : a = b := by
  linarith

/-! Algebraic forms now justified by the residual argument -/

theorem classic_algebraic (x : ℝ) (hx : 9 * x = 3) : x = 1 / 3 := by
  linarith

theorem scaled_algebraic (x : ℝ) (hx : (9/10 : ℝ) * x = 3/10) :
    x = 1 / 3 := by
  have h := congrArg (fun t => (10/9 : ℝ) * t) hx
  field_simp at h
  linarith

theorem scaled_exact : (9/10 : ℚ) * (1/3) = 3/10 := by norm_num
theorem division_form : (3/10 : ℚ) / (9/10) = 1/3 := by norm_num

/-! ####################################################################
    Part II – Concrete values & Contrapositive unity
              (from contrapositives.tex)
##################################################################### -/

/-- Primary 9-decimal anchor used in contrapositives.tex -/
def x : ℚ := 987654321 / 1000000000          -- 0.987654321

/-- Spatial complement -/
def x_comp : ℚ := 1 - x                      -- 0.012345679

/-- Halved values (also appear in reciprocal_halfs.py) -/
def half_x    : ℚ := x / 2                   -- 0.4938271605
def half_comp : ℚ := x_comp / 2              -- 0.0061728395

/-- Contrapositive / Equivalency identity
    “If state x exists, then the complement locks the field.” -/
theorem contrapositive_unity (a : ℚ) : a + (1 - a) = 1 := by ring

theorem unity_primary : x + x_comp = 1 := by
  simp [x, x_comp]; exact contrapositive_unity _

theorem unity_halves : half_x + half_comp = 1/2 := by
  simp [half_x, half_comp, x, x_comp]; ring

/-! ####################################################################
    Part III – Reciprocals & Halves
              (contrapositives.tex + reciprocal_halfs.py)
##################################################################### -/

/-- Exact reciprocal of the primary state: 1 / 0.987654321 = 81/80 -/
theorem recip_primary : (1 / x) = (81 / 80 : ℚ) := by
  native_decide

theorem recip_half_primary : (1 / half_x) = (81 / 40 : ℚ) := by
  simp [half_x]; native_decide

/-- Interaction products (Inversion Axis check from reciprocal_halfs.py) -/
theorem primary_product   : (1 / half_x)    * half_x    = 1 := by field_simp
theorem complement_product : (1 / half_comp) * half_comp = 1 := by field_simp

/-- Linear scaling of the complementary reciprocal under halving
    (81 → 162 pattern noted in contrapositives.tex) -/
theorem complementary_reciprocal_scaling :
    (1 / half_comp) = 2 * (1 / x_comp) := by
  simp [half_comp]; field_simp

/-! ####################################################################
    Part IV – Summary of the whole development
##################################################################### -/

theorem full_summary :
    -- Residual chain
    Filter.Tendsto residual Filter.atTop (nhds 0)
    ∧ Filter.Tendsto s Filter.atTop (nhds 1)
    -- Concrete unity
    ∧ x + x_comp = 1
    ∧ half_x + half_comp = 1/2
    -- Reciprocal facts
    ∧ (1 / x) = 81/80
    ∧ (1 / half_x) * half_x = 1
    -- Algebraic recovery of 1/3
    ∧ (9/10 : ℚ) * (1/3) = 3/10
    ∧ (3/10 : ℚ) / (9/10) = 1/3 :=
  ⟨ residual_tendsto_zero
  , s_tendsto_one
  , unity_primary
  , unity_halves
  , recip_primary
  , primary_product
  , scaled_exact
  , division_form
  ⟩

end DividingByOneAndThree
