import Target
import Comparison

open QutritNeg

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hm := h (9/34) (9/34) (16/34) (1/34)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hle : negativity (complexMatrix rho) ≤ negativity (candidate (9/34) (9/34) (16/34) (1/34)) :=
    hm.2 (complexMatrix rho) ⟨rho_density,rho_traceB,rho_traceA⟩
  rw [candidate_eq] at hle
  exact (not_le_of_gt (sigma_bound.trans_le rho_bound)) hle
