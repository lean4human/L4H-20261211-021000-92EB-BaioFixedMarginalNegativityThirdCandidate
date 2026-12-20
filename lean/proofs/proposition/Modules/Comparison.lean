import Candidate

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section
namespace QutritNeg

lemma sigma_bound : negativity (complexMatrix sigma) < 1/2 := by
  have h : pt (complexMatrix sigma) = complexMatrix sigmaP - complexMatrix sigmaN := by
    rw [pt_complexMatrix,sigma_split,map_sub]
  have hsup := csSup_le (scores_nonempty (pt (complexMatrix sigma)))
    (scores_psd_split_le _ _ _ h sigmaP_psd sigmaN_psd)
  have htr : (complexMatrix sigmaP).trace.re + (complexMatrix sigmaN).trace.re = 9689/4896 := by
    rw [complexMatrix_trace, complexMatrix_trace, ← Complex.add_re, ← Rat.cast_add, sigma_traces]
    norm_num
  rw [htr] at hsup
  unfold negativity
  linarith

lemma rho_bound : 1/2 ≤ negativity (complexMatrix rho) := by
  have h : pt (complexMatrix rho) = complexMatrix rhoP - complexMatrix rhoN := by
    rw [pt_complexMatrix,rho_split,map_sub]
  have hu : (complexMatrix reflection)ᴴ = complexMatrix reflection := by
    rw [complexMatrix_transpose, reflection_symm]
  have hu' : complexMatrix reflection * complexMatrix reflection = 1 := by
    rw [← map_mul, reflection_sq, map_one]
  have hmem : (2 : ℝ) ∈ scores (pt (complexMatrix rho)) := by
    refine ⟨complexMatrix reflection, by rw [hu,hu'], by rw [hu,hu'], ?_⟩
    rw [pt_complexMatrix, ← map_mul, complexMatrix_trace, rho_score]
    norm_num
  have hbound := scores_bdd_of_split _ _ _ h rhoP_psd rhoN_psd
  have hsup := le_csSup hbound hmem
  unfold negativity
  linarith

end QutritNeg
