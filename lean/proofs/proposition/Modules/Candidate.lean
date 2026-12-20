import Witnesses

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section
namespace QutritNeg

def marginal (x y : ℝ) : Matrix Q Q ℂ := Matrix.diagonal fun i =>
  if i = 0 then ((1-x-y : ℝ) : ℂ) else if i = 1 then (x : ℂ) else (y : ℂ)

def traceA (R : Joint) : Matrix Q Q ℂ := Matrix.of fun b d => ∑ a : Q, R (a,b) (a,d)
def traceB (R : Joint) : Matrix Q Q ℂ := Matrix.of fun a c => ∑ b : Q, R (a,b) (c,b)

def density (R : Joint) : Prop :=
  Rᴴ = R ∧ R.trace = 1 ∧
    ∀ z : I → ℂ, 0 ≤ (∑ i : I, ∑ j : I, star (z i) * R i j * z j).re

def negativity (R : Joint) : ℝ := (sSup (scores (pt R)) - 1) / 2

def amplitude (l₁ l₂ m₂ : ℝ) (i : I) : ℂ :=
  if i = (0,0) then (Real.sqrt (1-l₁-l₂) : ℂ)
  else if i = (1,1) then (Real.sqrt l₁ : ℂ)
  else if i = (2,2) then (Real.sqrt m₂ : ℂ) else 0

def correction (l₁ l₂ m₁ m₂ : ℝ) : Joint :=
  Matrix.diagonal fun i =>
    if i = (2,0) then ((l₁+l₂-(m₁+m₂) : ℝ) : ℂ)
    else if i = (2,1) then ((m₁-l₁ : ℝ) : ℂ) else 0

def candidate (l₁ l₂ m₁ m₂ : ℝ) : Joint :=
  (Matrix.of fun i j => amplitude l₁ l₂ m₂ i * star (amplitude l₁ l₂ m₂ j)) +
    correction l₁ l₂ m₁ m₂

private lemma sqrt_frac (a : ℝ) (ha : 0 ≤ a) :
    Real.sqrt (a^2 / 34) = a / Real.sqrt 34 := by
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ha]

private lemma amplitude_eq (i : I) :
    amplitude (9/34) (9/34) (1/34) i = (phi i : ℂ) / (Real.sqrt 34 : ℂ) := by
  have h₀ : Real.sqrt (1 - 9/34 - 9/34) = 4 / Real.sqrt 34 := by
    convert sqrt_frac 4 (by norm_num) using 2
    norm_num
  have h₁ : Real.sqrt (9/34) = 3 / Real.sqrt 34 := by
    convert sqrt_frac 3 (by norm_num) using 2
    norm_num
  have h₂ : Real.sqrt (1/34) = 1 / Real.sqrt 34 := by
    convert sqrt_frac 1 (by norm_num) using 2
    norm_num
  unfold amplitude
  rw [h₀, h₁, h₂]
  rcases i with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [phi, e, Complex.ofReal_div]

private lemma correction_eq :
    correction (9/34) (9/34) (16/34) (1/34) =
      complexMatrix (dyad (1/34) (e (2,0)) + dyad (7/34) (e (2,1))) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases h₀ : i = (2,0)
    · subst i
      norm_num [correction, dyad, rOuter, e]
    · by_cases h₁ : i = (2,1)
      · subst i
        norm_num [correction, dyad, rOuter, e]
      · simp [correction, dyad, rOuter, e, h₀, h₁]
  · by_cases h₀ : i = (2,0)
    · subst i
      by_cases h₁ : j = (2,1)
      · subst j
        norm_num [correction, dyad, rOuter, e]
      · simp_all [correction, dyad, rOuter, e, Ne.symm]
    · by_cases h₁ : i = (2,1)
      · subst i
        simp_all [correction, dyad, rOuter, e, Ne.symm]
      · simp [correction, dyad, rOuter, e, h₀, h₁, hij]

lemma candidate_eq : candidate (9/34) (9/34) (16/34) (1/34) = complexMatrix sigma := by
  unfold candidate sigma
  rw [add_assoc, map_add, ← correction_eq]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [amplitude_eq i, amplitude_eq j]
  simp [dyad, rOuter, complexMatrix_apply, smul_eq_mul]
  have hsq : (Real.sqrt (34 : ℝ) : ℂ) * (Real.sqrt (34 : ℝ) : ℂ) = 34 := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [div_mul_div_comm, hsq]
  ring

lemma rho_density : density (complexMatrix rho) := by
  refine ⟨rho_psd.isHermitian, ?_, ?_⟩
  · rw [complexMatrix_trace, rho_trace, Rat.cast_one]
  · intro z
    have h := rho_psd.dotProduct_mulVec_nonneg z
    apply (Complex.nonneg_iff.mp h).1.trans_eq
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

lemma rho_traceA : traceA (complexMatrix rho) = marginal (16/34) (1/34) := by
  rw [show traceA (complexMatrix rho) = complexMatrix (rA rho) from (complexMatrix_rA _).symm, rho_A]
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [marginal]
  · simp [marginal, Matrix.diagonal_apply_ne _ h]

lemma rho_traceB : traceB (complexMatrix rho) = marginal (9/34) (9/34) := by
  rw [show traceB (complexMatrix rho) = complexMatrix (rB rho) from (complexMatrix_rB _).symm, rho_B]
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [marginal]
  · simp [marginal, Matrix.diagonal_apply_ne _ h]

end QutritNeg
