# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Baio et al.’s fixed-marginal negativity conjecture for the third two-qutrit candidate

## Original statement

    In the parameter region below, does the third candidate $\sigma$ of Baio et al. maximize negativity among all two-qutrit density matrices with the prescribed marginals?
    
    More precisely, the conjecture is that for every admissible quadruple $(\lambda_1,\lambda_2,\mu_1,\mu_2)$ and every $9\times9$ complex Hermitian positive semidefinite matrix $R$ of trace one with $\operatorname{Tr}_B R=\rho_A$ and $\operatorname{Tr}_A R=\rho_B$,
    $$
    N(R)\le N(\sigma),
    \qquad N(X)=\frac{\lVert X^{\Gamma_B}\rVert_1-1}{2}.
    $$
    Here $\Gamma_B$ denotes partial transposition on the second qutrit, given in the computational basis by $(X^{\Gamma_B})_{ab,cd}=X_{ad,cb}$, and $\lVert\cdot\rVert_1$ is the trace norm.

## Source or original work

    Baio, Chruściński, Horodecki, Messina, and Sarbicki, Bounds on bipartite entanglement from fixed marginals, arXiv 1904.07650v2 (2019). Section IV, final paragraph and Figure 4, pp. 6–7. Section III.A, equations (24) and (29), pp. 4–5, with the Kraus operators for the third candidate at the end of Appendix A, p. 8. Equation (4), p. 1, defines negativity.

## Definitions and assumptions

    The real parameters satisfy
    $$
    \begin{aligned}
    0&\le\lambda_2\le\lambda_1\le1-\lambda_1-\lambda_2,\\
    0&\le\mu_2\le\mu_1\le1-\mu_1-\mu_2,\\
    \mu_1+\mu_2&\le\lambda_1+\lambda_2,\qquad \lambda_1<\mu_1.
    \end{aligned}
    $$
    The marginals in the ordered computational bases are
    $$
    \rho_A=\operatorname{diag}(1-\lambda_1-\lambda_2,\lambda_1,\lambda_2),\qquad
    \rho_B=\operatorname{diag}(1-\mu_1-\mu_2,\mu_1,\mu_2).
    $$
    Write $\lvert ab\rangle$ for a product basis vector with $a,b\in\{0,1,2\}$. The candidate is
    $$
    \begin{aligned}
    \lvert v\rangle
      &=\sqrt{1-\lambda_1-\lambda_2}\lvert 00\rangle
        +\sqrt{\lambda_1}\lvert 11\rangle+\sqrt{\mu_2}\lvert 22\rangle,\\
    \sigma
      &=\lvert v\rangle\langle v\rvert+p_{20}\lvert 20\rangle\langle 20\rvert
         +p_{21}\lvert 21\rangle\langle 21\rvert,\\
    p_{20}&=\lambda_1+\lambda_2-(\mu_1+\mu_2),\qquad
    p_{21}=\mu_1-\lambda_1.
    \end{aligned}
    $$
    The prescribed partial traces uniquely fix the two weights and the squared amplitudes in this rank-one component. The first weight corrects a repeated index in equation (29). The second weight agrees with equation (29) and corrects the coefficient of the matrix unit for the transition from one to two in Appendix A. These weights and amplitudes make $\sigma$ a density matrix with marginals $\rho_A$ and $\rho_B$.
