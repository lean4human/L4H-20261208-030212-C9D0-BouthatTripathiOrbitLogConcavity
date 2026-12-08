# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bouthat–Tripathi Problem 2 on the Threshold for Log-Concavity of the Orbit Profile

## Original statement

    For a natural number $n$, let $S_n$ be the symmetric group on $n$ letters and set $m=n!$. Let $T(n,k)$ count the equivalence classes of $k$-element subsets of $S_n$, where $A$ and $A'$ are equivalent if $A'=gAh$ for some $g,h\in S_n$. For $x\in\mathbb R$, define
    
    $$
    k_n(x)=\left\lfloor \frac m2+x\sqrt{\frac m4}\right\rfloor,
    \qquad \Lambda_n=\frac{\binom{m}{\lfloor m/2\rfloor}}{m^2},
    \qquad B_n(x)=\frac{T(n,k_n(x))}{\Lambda_n}.
    $$
    
    Here $T$ in the formula for $B_n$ is extended by zero at integer indices outside $\{1,\ldots,m\}$. Does there exist an integer $N$ such that $B_n$ is log-concave on all of $\mathbb R$ for every natural number $n\ge N$? If so, what is the least such $N$?
    
    Log-concavity means that for every $x,y\in\mathbb R$ and every real $0<t<1$,
    
    $$
    B_n(x)^{1-t}B_n(y)^t\le B_n\big((1-t)x+ty\big).
    $$

## Source or original work

    Ludovick Bouthat and Raghavendra Tripathi, Number of orbits of k-subsets of permutations, arXiv:2508.07463v1, 10 August 2025. DOI 10.48550/arXiv.2508.07463. Section 5, Problem 2 (Threshold for Log-Concavity), printed p. 16.

## Definitions and assumptions

    The threshold $N$ ranges over $\mathbb Z$, and $n$ ranges over $\mathbb N$ with $n\ge N$. Both arguments and the interpolation weight are real. The profile is nonnegative, and the weights $t=0$ and $t=1$ give equality by the endpoint convention for log-concavity.
