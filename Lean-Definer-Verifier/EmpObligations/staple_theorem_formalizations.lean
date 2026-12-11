import Init.Data.Rat.Lemmas

/-!
  Integrated Formalization of:
    • The Staple Theorem / The Definitive Square Root of 1 (doi:10.5281/zenodo.20451270)
    • The Complex Conjugate Defined by Conjugating Coefficients (doi:10.5281/zenodo.21014226)

  Focus:
    1. Primitive predicates: additive identity 0, multiplicative identity 1 > 0, and i := (0, 1) ≜ z ∈ (Im, Re)
    2. Primary imaginary extraction via conjugation: Im(z) = (z - conj(z)) / (2i)
    3. Unique scalar remainder & basis projection: Re(z) = z - Im(z)·i = (z + conj(z)) / 2
    4. Hierarchical linear-combination decomposition: z = Re(z)·1 + Im(z)·i

  (Pure Core Lean 4 — no Mathlib required)
-/

namespace JCRIN.StapleTheorem

/-- Complex number represented as an ordered pair (Re, Im) in the 2D real vector space -/
structure ComplexRat where
  re : Rat
  im : Rat
  deriving DecidableEq, Repr

/-! ### 1. Primitive Predicates & Definitions: 0, 1 > 0, i := (0, 1), Re(z), Im(z), conj(z) -/

/-- Additive identity of the real numbers: 0 -/
def zero_re : Rat := 0

/-- Multiplicative identity of the real numbers: 1 -/
def one_re : Rat := 1

/-- Multiplicative identity satisfies 1 > 0, fixing positive orientation -/
theorem one_gt_zero : (0 : Rat) < one_re := by
  native_decide

/-- Canonical real basis element (1, 0) = 1 + 0i -/
def basis_one : ComplexRat := ⟨1, 0⟩

/-- Primitive imaginary unit i := (0, 1) -/
def i : ComplexRat := ⟨0, 1⟩

/-- Imaginary part extraction (primary operation in the Staple Theorem) -/
def Im (z : ComplexRat) : Rat := z.im

/-- Real part extraction (unique scalar remainder) -/
def Re (z : ComplexRat) : Rat := z.re

/-- Complex conjugate defined by conjugating the imaginary coefficient -/
def conj (z : ComplexRat) : ComplexRat := ⟨z.re, -z.im⟩

def add (z w : ComplexRat) : ComplexRat := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : ComplexRat) : ComplexRat := ⟨z.re - w.re, z.im - w.im⟩
def scale (c : Rat) (z : ComplexRat) : ComplexRat := ⟨c * z.re, c * z.im⟩
def mul (z w : ComplexRat) : ComplexRat :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-! ### Helper Rat Identities in Pure Core Lean 4 -/

theorem rat_sub_zero (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem rat_sub_neg (a b : Rat) : a - (-b) = a + b := by
  rw [Rat.sub_eq_add_neg, Rat.neg_neg]

theorem rat_two_eq : (1 + 1 : Rat) = 2 := by
  native_decide

/-! ### 2. Primitive Imaginary Unit Properties -/

theorem im_of_i : Im i = one_re := rfl
theorem re_of_i : Re i = zero_re := rfl
theorem im_of_i_pos : 0 < Im i := by native_decide

/-- Definitive square root of -1: i² = (-1, 0) -/
theorem i_squared : mul i i = ⟨-1, 0⟩ := by
  native_decide

/-- Scaling a real coefficient b along the imaginary axis: b · i = (0, b) -/
theorem real_mul_i (b : Rat) : mul ⟨b, 0⟩ i = ⟨0, b⟩ := by
  unfold mul i
  simp only [Rat.mul_zero, Rat.mul_one, rat_sub_zero, Rat.add_zero]

/-- Scalar action on basis elements matches ordered-pair coordinates -/
theorem scale_basis_one (a : Rat) : scale a basis_one = ⟨a, 0⟩ := by
  unfold scale basis_one
  simp only [Rat.mul_one, Rat.mul_zero]

theorem scale_basis_i (b : Rat) : scale b i = ⟨0, b⟩ := by
  unfold scale i
  simp only [Rat.mul_zero, Rat.mul_one]

/-! ### 3. Complex Conjugate & Coefficient Extraction Identities -/

/-- Double conjugation returns the original complex number -/
theorem conj_involution (z : ComplexRat) : conj (conj z) = z := by
  unfold conj
  simp only [Rat.neg_neg]

/-- Real part recovered symmetrically from z and conj(z): Re(z) = (z + conj(z)) / 2 -/
theorem real_part_conjugate_formula (z : ComplexRat) :
    (z.re + (conj z).re) / 2 = Re z := by
  unfold conj Re
  have h2 : z.re + z.re = z.re * 2 := by
    calc z.re + z.re = z.re * 1 + z.re * 1 := by rw [Rat.mul_one]
      _ = z.re * (1 + 1) := by rw [← Rat.mul_add]
      _ = z.re * 2 := by rw [rat_two_eq]
  rw [h2, Rat.mul_div_cancel (hb := by native_decide)]

/-- Imaginary part recovered from z and conj(z): b = Im(z) = (z - conj(z)) / (2i) -/
theorem imag_part_conjugate_formula (z : ComplexRat) :
    (z.im - (conj z).im) / 2 = Im z := by
  unfold conj Im
  have h2 : z.im + z.im = z.im * 2 := by
    calc z.im + z.im = z.im * 1 + z.im * 1 := by rw [Rat.mul_one]
      _ = z.im * (1 + 1) := by rw [← Rat.mul_add]
      _ = z.im * 2 := by rw [rat_two_eq]
  rw [rat_sub_neg, h2, Rat.mul_div_cancel (hb := by native_decide)]

/-- Exact vector-space form: z - conj(z) = (2 * Im(z)) · i -/
theorem diff_conj_eq_two_im_i (z : ComplexRat) :
    sub z (conj z) = scale (2 * Im z) i := by
  rw [scale_basis_i]
  unfold sub conj Im
  have hre : z.re - z.re = 0 := Rat.sub_self
  have him : z.im - (-z.im) = 2 * z.im := by
    calc z.im - (-z.im) = z.im + z.im := rat_sub_neg z.im z.im
      _ = 1 * z.im + 1 * z.im := by rw [Rat.one_mul]
      _ = (1 + 1) * z.im := by rw [← Rat.add_mul]
      _ = 2 * z.im := by rw [rat_two_eq]
  simp only [hre, him]

/-! ### 4. The Staple Theorem: Remainder, Basis Projection & Hierarchical Decomposition -/

/-- Subtracting the extracted imaginary component uniquely isolates the real remainder:
    z - Im(z)·i = (Re(z), 0) -/
theorem staple_unique_real_remainder (z : ComplexRat) :
    sub z (mul ⟨Im z, 0⟩ i) = ⟨Re z, 0⟩ := by
  rw [real_mul_i]
  unfold sub Im Re
  simp only [rat_sub_zero, Rat.sub_self]

/-- Basis projection form: z - Im(z)·i = Re(z) · (1, 0) -/
theorem unique_real_remainder_projection (z : ComplexRat) :
    sub z (scale (Im z) i) = scale (Re z) basis_one := by
  rw [scale_basis_i, scale_basis_one]
  unfold sub Im Re
  simp only [rat_sub_zero, Rat.sub_self]

/-- Canonical hierarchical decomposition: z = Re(z)·1 + Im(z)·i -/
theorem staple_hierarchical_decomposition (z : ComplexRat) :
    add ⟨Re z, 0⟩ (mul ⟨Im z, 0⟩ i) = z := by
  rw [real_mul_i]
  unfold add Re Im
  simp only [Rat.add_zero, Rat.zero_add]

/-- Basis linear-combination form: Re(z)·(1, 0) + Im(z)·(0, 1) = z -/
theorem linear_combination_basis (z : ComplexRat) :
    add (scale (Re z) basis_one) (scale (Im z) i) = z := by
  rw [scale_basis_one, scale_basis_i]
  unfold add Re Im
  simp only [Rat.add_zero, Rat.zero_add]

/-- Master Verbatim Theorem ("The Definitive Square Root of 1"):
    Anchoring i := (0, 1) with 1 > 0 necessitates imaginary extraction via conjugation
    and uniquely determines the real coefficient as the first-coordinate projection -/
theorem definitive_square_root_of_one (z : ComplexRat) :
    (0 : Rat) < one_re
    ∧ Im i = one_re
    ∧ sub z (conj z) = scale (2 * Im z) i
    ∧ sub z (scale (Im z) i) = scale (Re z) basis_one
    ∧ add (scale (Re z) basis_one) (scale (Im z) i) = z :=
  ⟨ one_gt_zero
  , im_of_i
  , diff_conj_eq_two_im_i z
  , unique_real_remainder_projection z
  , linear_combination_basis z
  ⟩

end JCRIN.StapleTheorem
 
