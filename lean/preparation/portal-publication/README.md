# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Finite order-zero strong subadditivity for mixed bosonic Gaussian states

## Original statement

    For a bosonic Gaussian covariance \(V\), let \(V_X\) and \(\Omega_X\) be the principal restrictions of the covariance and standard symplectic form to both quadratures of every mode in \(X\). For \(0<\alpha<1\), set
    $$
    s_\alpha(\nu)=\frac{\log\!\left[\left(\frac{\nu+1}{2}\right)^\alpha-\left(\frac{\nu-1}{2}\right)^\alpha\right]}{\alpha-1},
    \qquad
    S_\alpha(V_X)=\frac12\sum_{\lambda\in\operatorname{spec}(V_X^{1/2}(i\Omega_X)V_X^{1/2})}s_\alpha(|\lambda|).
    $$
    Count eigenvalues with multiplicity and use the empty sum for \(X=\varnothing\). Define
    $$
    I_\alpha(A:C\mid B)=S_\alpha(V_{A\cup B})+S_\alpha(V_{B\cup C})-S_\alpha(V_{A\cup B\cup C})-S_\alpha(V_B).
    $$
    For every finite number of modes, every physical \(V\), and every triple of pairwise disjoint mode sets \(A,B,C\) for which the reduced state on \(A\cup B\cup C\) is mixed, does there exist an \(L\in\mathbb{R}\) such that
    $$
    \lim_{\substack{\alpha\to0\\0<\alpha<1}} I_\alpha(A:C\mid B)=L,\qquad L\ge0.
    $$

## Source or original work

    Camilo, Landi and Eliëns, arXiv:1810.07070v2, § II.A, p. 3 and § IV.A, p. 5.

## Definitions and assumptions

    For \(n\ge0\), use \(\Omega=\bigoplus_{j=1}^n\begin{pmatrix}0&1\\-1&0\end{pmatrix}\). A physical covariance is a real symmetric \(2n\times 2n\) matrix \(V\) with \(V-i\Omega\succeq0\) as a complex Hermitian matrix. Mixedness of the reduced tripartite state means that at least one of its symplectic eigenvalues is strictly greater than \(1\). Its other symplectic eigenvalues and those of its reductions may equal \(1\). The mode sets may be empty. All logarithms are natural.
