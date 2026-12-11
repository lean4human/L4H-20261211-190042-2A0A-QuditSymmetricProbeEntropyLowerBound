# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asymptotic entropy of the symmetric qudit probe

## Original statement

    Let $V_{n,d}=\operatorname{Sym}^n(\mathbb C^d)$ and $m_{n,d}=\dim V_{n,d}=\binom{n+d-1}{d-1}$. Use the probe that assigns weight one to the symmetric irreducible representation and zero to every other sector. In $V_{n,d}\otimes\overline{V_{n,d}}$ it is the maximally entangled unit vector
    $$
    |\Phi_{n,d}\rangle=\frac1{\sqrt{m_{n,d}}}\sum_{b=1}^{m_{n,d}} |b\rangle\otimes|\overline b\rangle,
    $$
    where $|b\rangle$ runs through an orthonormal basis and $|\overline b\rangle$ is the corresponding conjugate vector.
    
    For a unit vector $\psi\in\mathbb C^d$ let $R_\psi=I-2|\psi\rangle\langle\psi|$. Let $\mu_d$ be the unitarily invariant probability measure on the unit sphere in $\mathbb C^d$. After swapping the two registers, the reflected ensemble state in Equation Two Hundred has the following expression before block diagonalization
    $$
    |\xi_\psi\rangle=(R_\psi^{\otimes n}\otimes I)|\Phi_{n,d}\rangle,
    \qquad
    \sigma_{n,d}=\int |\xi_\psi\rangle\langle\xi_\psi|\,d\mu_d(\psi).
    $$
    Let $S(\sigma)=-\operatorname{tr}(\sigma\log_2\sigma)$ be the von Neumann entropy, evaluated on the spectrum.
    
    Prove that for every integer $d\ge 3$ and every real $\delta>0$ there is a positive integer $n_0$ such that for every integer $n\ge n_0$,
    $$
    S(\sigma_{n,d})\ge 2(1-\delta)\log_2\binom{n+d-1}{d-1}.
    $$

## Source or original work

    Eddie Schoute, Dmitry Grinko, Yiğit Subaşı, and Tyler Volkoff. Quantum Programmable Reflections. Version two of the arXiv preprint, June 2026. Section Four, subsection Two dot Two, Conjecture Four dot Eight and Equation Two Hundred One on printed page Forty. The state is given by Equation Two Hundred on printed page Thirty-Nine.

## Definitions and assumptions

    The local dimension $d$ and the number of copies $n$ are positive integers. The dimension satisfies $d\ge 3$. The tolerance $\delta$ is any positive real number. Entropy is measured in bits, with $0\log_2 0=0$.
