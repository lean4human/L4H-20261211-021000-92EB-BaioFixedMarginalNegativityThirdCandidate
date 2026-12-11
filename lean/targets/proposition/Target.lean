import Mathlib

def wishpool_target_prop : Prop :=
  let Index := Fin 3 × Fin 3
  let Joint := Matrix Index Index ℂ
  let marginal (x₁ x₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.diagonal fun i =>
      if i = 0 then ((1 - x₁ - x₂ : ℝ) : ℂ)
      else if i = 1 then (x₁ : ℂ)
      else (x₂ : ℂ)
  let traceB (R : Joint) : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun a c => Finset.sum Finset.univ fun b : Fin 3 => R (a, b) (c, b)
  let traceA (R : Joint) : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun b d => Finset.sum Finset.univ fun a : Fin 3 => R (a, b) (a, d)
  let partialTranspose (R : Joint) : Joint :=
    Matrix.of fun i j => R (i.1, j.2) (j.1, i.2)
  let negativity (R : Joint) : ℝ :=
    (sSup {t : ℝ | ∃ U : Joint,
      Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1 ∧
        t = (Matrix.trace (U * partialTranspose R)).re} - 1) / 2
  let density (R : Joint) : Prop :=
    Matrix.conjTranspose R = R ∧ Matrix.trace R = 1 ∧
      ∀ z : Index → ℂ, 0 ≤ (Finset.sum Finset.univ fun i : Index =>
        Finset.sum Finset.univ fun j : Index => star (z i) * R i j * z j).re
  let candidate (l₁ l₂ m₁ m₂ : ℝ) : Joint :=
    let amplitude (i : Index) : ℂ :=
      if i = (0, 0) then (Real.sqrt (1 - l₁ - l₂) : ℂ)
      else if i = (1, 1) then (Real.sqrt l₁ : ℂ)
      else if i = (2, 2) then (Real.sqrt m₂ : ℂ)
      else 0
    let correction : Joint :=
      Matrix.diagonal fun i =>
        if i = (2, 0) then ((l₁ + l₂ - (m₁ + m₂) : ℝ) : ℂ)
        else if i = (2, 1) then ((m₁ - l₁ : ℝ) : ℂ)
        else 0
    (Matrix.of fun i j => amplitude i * star (amplitude j)) + correction
  ∀ (l₁ l₂ m₁ m₂ : ℝ),
    0 ≤ l₂ → l₂ ≤ l₁ → l₁ ≤ 1 - l₁ - l₂ →
    0 ≤ m₂ → m₂ ≤ m₁ → m₁ ≤ 1 - m₁ - m₂ →
    m₁ + m₂ ≤ l₁ + l₂ → l₁ < m₁ →
    let feasible (R : Joint) : Prop :=
      density R ∧ traceB R = marginal l₁ l₂ ∧ traceA R = marginal m₁ m₂
    let σ := candidate l₁ l₂ m₁ m₂
    feasible σ ∧ ∀ R : Joint, feasible R → negativity R ≤ negativity σ
