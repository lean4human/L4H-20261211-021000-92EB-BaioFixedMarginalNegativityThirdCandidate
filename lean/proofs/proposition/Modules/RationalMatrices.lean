import NegativityCore

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section
namespace QutritNeg

abbrev RMatrix := Matrix I I ℚ
def complexMatrix {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℚ →+* Matrix n n ℂ := (Rat.castHom ℂ).mapMatrix

@[simp] lemma complexMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (i j : n) : complexMatrix A i j = (A i j : ℂ) := rfl

lemma complexMatrix_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) : (complexMatrix A).trace = (A.trace : ℂ) := by
  unfold Matrix.trace Matrix.diag
  simp [Rat.cast_sum]

lemma complexMatrix_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) : (complexMatrix A)ᴴ = complexMatrix Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

def rOuter (v : I → ℚ) : RMatrix := Matrix.of fun i j => v i * v j

def e (i : I) : I → ℚ := fun j => if j = i then 1 else 0

def dyad (c : ℚ) (v : I → ℚ) : RMatrix := c • rOuter v

lemma complexMatrix_dyad (c : ℚ) (v : I → ℚ) :
    complexMatrix (dyad c v) =
      (c : ℂ) • Matrix.vecMulVec (fun i => (v i : ℂ)) (star fun i => (v i : ℂ)) := by
  ext i j
  simp [dyad, rOuter, Matrix.vecMulVec_apply, Pi.star_apply]

lemma dyad_psd (c : ℚ) (v : I → ℚ) (hc : 0 ≤ c) :
    (complexMatrix (dyad c v)).PosSemidef := by
  rw [complexMatrix_dyad]
  apply (Matrix.posSemidef_vecMulVec_self_star (fun i => (v i : ℂ))).smul
  rw [Complex.nonneg_iff]
  exact ⟨by change 0 ≤ (c : ℝ); exact_mod_cast hc, by simp⟩

def rPt (A : RMatrix) : RMatrix := Matrix.of fun i j => A (i.1,j.2) (j.1,i.2)

lemma pt_complexMatrix (A : RMatrix) : pt (complexMatrix A) = complexMatrix (rPt A) := rfl

def rA (R : RMatrix) : Matrix Q Q ℚ := Matrix.of fun b d => ∑ a : Q, R (a,b) (a,d)
def rB (R : RMatrix) : Matrix Q Q ℚ := Matrix.of fun a c => ∑ b : Q, R (a,b) (c,b)

lemma complexMatrix_rA (R : RMatrix) : complexMatrix (rA R) =
    Matrix.of (fun b d => ∑ a : Q, complexMatrix R (a,b) (a,d)) := by
  ext b d
  simp [rA, Rat.cast_sum]

lemma complexMatrix_rB (R : RMatrix) : complexMatrix (rB R) =
    Matrix.of (fun a c => ∑ b : Q, complexMatrix R (a,b) (c,b)) := by
  ext a c
  simp [rB, Rat.cast_sum]

end QutritNeg
