import RationalMatrices

open Matrix
open scoped BigOperators ComplexOrder

namespace QutritNeg

def phi : I → ℚ := fun i => 4 * e (0,0) i + 3 * e (1,1) i + e (2,2) i
def chi : I → ℚ := fun i => 4 * e (0,1) i + 3 * e (1,0) i + e (2,2) i

def sigma : RMatrix :=
  dyad (1/34) phi + dyad (1/34) (e (2,0)) + dyad (7/34) (e (2,1))
def rho : RMatrix := dyad (1/34) chi + dyad (8/34) (e (2,0))

def sigmaN : RMatrix :=
  dyad (6/34) (e (0,1) - e (1,0)) +
  dyad (2/34) (e (0,2) - (7/8 : ℚ) • e (2,0)) +
  dyad (1/34) (e (1,2) - (1/3 : ℚ) • e (2,1))
def sigmaP : RMatrix :=
  dyad (6/34) (e (0,1) + e (1,0)) +
  dyad (2/34) (e (0,2) + (9/8 : ℚ) • e (2,0)) +
  dyad (1/34) (e (1,2) + (8/3 : ℚ) • e (2,1)) +
  dyad (16/34) (e (0,0)) + dyad (9/34) (e (1,1)) + dyad (1/34) (e (2,2))

def neg1 : I → ℚ := e (0,0) - e (1,1)
def neg2 : I → ℚ := e (0,2) - e (2,1)
def neg3 : I → ℚ := (3 : ℚ) • e (1,2) - e (2,0)

def rhoN : RMatrix := dyad (6/34) neg1 + dyad (2/34) neg2 + dyad (1/340) neg3
def rhoP : RMatrix :=
  dyad (6/34) (e (0,0) + e (1,1)) +
  dyad (2/34) (e (0,2) + e (2,1)) +
  dyad (9/340) (e (1,2) + (3 : ℚ) • e (2,0)) +
  dyad (16/34) (e (0,1)) + dyad (9/34) (e (1,0)) + dyad (1/34) (e (2,2))

def reflection : RMatrix := 1 - dyad 1 neg1 - dyad 1 neg2 - dyad (1/5) neg3

lemma sigma_split : rPt sigma = sigmaP - sigmaN := by decide +kernel
lemma rho_split : rPt rho = rhoP - rhoN := by decide +kernel
lemma reflection_symm : reflectionᵀ = reflection := by decide +kernel
lemma reflection_sq : reflection * reflection = 1 := by decide +kernel
lemma rho_score : (reflection * rPt rho).trace = 2 := by decide +kernel

lemma sigma_traces : sigmaP.trace + sigmaN.trace = 9689 / 4896 := by decide +kernel
lemma rho_trace : rho.trace = 1 := by decide +kernel

lemma rho_A : rA rho = Matrix.diagonal ![(17/34 : ℚ), 16/34, 1/34] := by decide +kernel
lemma rho_B : rB rho = Matrix.diagonal ![(16/34 : ℚ), 9/34, 9/34] := by decide +kernel

lemma rho_psd : (complexMatrix rho).PosSemidef := by
  simp only [rho, map_add]
  exact (dyad_psd _ _ (by norm_num)).add (dyad_psd _ _ (by norm_num))

lemma sigmaN_psd : (complexMatrix sigmaN).PosSemidef := by
  simp only [sigmaN, map_add]
  exact ((dyad_psd _ _ (by norm_num)).add (dyad_psd _ _ (by norm_num))).add
    (dyad_psd _ _ (by norm_num))

lemma sigmaP_psd : (complexMatrix sigmaP).PosSemidef := by
  simp only [sigmaP, map_add]
  repeat first | apply Matrix.PosSemidef.add | exact dyad_psd _ _ (by norm_num)

lemma rhoN_psd : (complexMatrix rhoN).PosSemidef := by
  simp only [rhoN, map_add]
  repeat first | apply Matrix.PosSemidef.add | exact dyad_psd _ _ (by norm_num)

lemma rhoP_psd : (complexMatrix rhoP).PosSemidef := by
  simp only [rhoP, map_add]
  repeat first | apply Matrix.PosSemidef.add | exact dyad_psd _ _ (by norm_num)

end QutritNeg
