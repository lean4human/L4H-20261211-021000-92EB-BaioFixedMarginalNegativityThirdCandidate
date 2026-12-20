import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

open Matrix Unitary
open scoped BigOperators ComplexOrder

noncomputable section
namespace QutritNeg

abbrev Q := Fin 3
abbrev I := Q × Q
abbrev Joint := Matrix I I ℂ

def pt (A : Joint) : Joint := Matrix.of fun i j => A (i.1,j.2) (j.1,i.2)
def scores (A : Joint) : Set ℝ :=
  {t | ∃ U : Joint,Uᴴ*U=1 ∧ U*Uᴴ=1 ∧ t=(Matrix.trace (U*A)).re}

lemma unitary_diag_bound {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (hU : Uᴴ*U=1) (i : n) : |(U i i).re|≤1 := by
  have h := congrArg (fun A : Matrix n n ℂ => (A i i).re) hU
  change (∑ j, star (U j i)*U j i).re= ((1:Matrix n n ℂ) i i).re at h
  simp only [Complex.re_sum,Matrix.one_apply_eq,Complex.one_re] at h
  have h' : (U i i).re^2 ≤ ∑ j : n, (star (U j i)*U j i).re := by
    apply le_trans _ (Finset.single_le_sum (f:=fun j => (star (U j i)*U j i).re) (fun j _ => by simp [Complex.mul_re]; nlinarith [sq_nonneg (U j i).re,sq_nonneg (U j i).im]) (Finset.mem_univ i))
    simp [Complex.mul_re]
    nlinarith [sq_nonneg (U i i).im]
  rw [h] at h'
  rw [abs_le]
  constructor <;> nlinarith

lemma trace_unitary_psd_bound {n : Type*} [Fintype n] [DecidableEq n]
    (U P : Matrix n n ℂ) (hU : Uᴴ*U=1) (hP : P.PosSemidef) :
    |(Matrix.trace (U*P)).re|≤(Matrix.trace P).re := by
  let V := hP.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i : n => (hP.isHermitian.eigenvalues i:ℂ))
  have hspec : P=(V.val : Matrix n n ℂ)*D*V.valᴴ := hP.isHermitian.spectral_theorem
  let W := V.valᴴ*U*V.val
  have hV : V.valᴴ*V.val=1 := Unitary.coe_star_mul_self V
  have hV' : V.val*V.valᴴ=1 := Unitary.coe_mul_star_self V
  have hW : Wᴴ*W=1 := by
    unfold W
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _ = V.valᴴ*Uᴴ*(V.val*V.valᴴ)*U*V.val := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hV',mul_one,show V.valᴴ*Uᴴ*U=V.valᴴ by rw [Matrix.mul_assoc,hU,mul_one],hV]
  have htrace : Matrix.trace (U*P)=Matrix.trace (W*D) := by
    rw [hspec]
    simp only [W]
    rw [show U*(V.val*D*V.valᴴ)=U*V.val*D*V.valᴴ by simp [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp [Matrix.mul_assoc]
  have htrace' : Matrix.trace P=Matrix.trace D := by
    rw [hspec,Matrix.trace_mul_cycle,hV,one_mul]
  rw [htrace,htrace']
  unfold D
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_diagonal,Matrix.diagonal_apply_eq,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (hP.eigenvalues_nonneg i)]
  exact (mul_le_mul_of_nonneg_right (unitary_diag_bound W hW i) (hP.eigenvalues_nonneg i)).trans_eq (one_mul _)

lemma scores_psd_split_le (A P N : Joint) (he : A=P-N) (hP : P.PosSemidef) (hN : N.PosSemidef) :
    ∀ x∈scores A, x≤P.trace.re+N.trace.re := by
  rintro x ⟨U,hU,_,rfl⟩
  rw [he,mul_sub,Matrix.trace_sub,Complex.sub_re]
  have h1 := trace_unitary_psd_bound U P hU hP
  have h2 := trace_unitary_psd_bound U N hU hN
  linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]

lemma scores_nonempty (A : Joint) : (scores A).Nonempty := by
  refine ⟨A.trace.re,1,by simp,by simp,by simp⟩

lemma scores_bdd_of_split (A P N : Joint) (he : A=P-N) (hP : P.PosSemidef) (hN : N.PosSemidef) :
    BddAbove (scores A) :=
  ⟨_,scores_psd_split_le A P N he hP hN⟩

end QutritNeg
