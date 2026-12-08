# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asgarli–Ghioca Remark 2.7 on a Uniform Orbit Hit and Common Parameters

## Original statement

    Let $L$ be a field of prime characteristic $p>0$ and let $K=\overline{L}$ be a fixed algebraic closure. Fix an integer $d\ge2$ and polynomials $c_0,\ldots,c_{d-2},\alpha_1,\alpha_2,\beta\in L[z]$. For each $\lambda\in K$, define the following family in normal form over $K$.
    
    $$
    f_\lambda(x)=x^d+\sum_{i=0}^{d-2}c_i(\lambda)x^i.
    $$
    
    Suppose that a single starting section and a single positive iterate give a hit at every parameter.
    
    $$
    \exists\, j\in\{1,2\},\ \exists\, k\in\mathbb Z_{>0},\ \forall\,\lambda\in K,\quad
    f_\lambda^{\circ k}\bigl(\alpha_j(\lambda)\bigr)=\beta(\lambda).
    $$
    
    Must the following set of common-hit parameters be infinite?
    
    $$
    C(\alpha_1,\alpha_2;\beta)=
    \bigl\{\lambda\in K\mid \exists\,m,n\in\mathbb Z_{>0},
    f_\lambda^{\circ m}\bigl(\alpha_1(\lambda)\bigr)
    =f_\lambda^{\circ n}\bigl(\alpha_2(\lambda)\bigr)=\beta(\lambda)\bigr\}.
    $$

## Source or original work

    Shamil Asgarli, Dragos Ghioca, Collision of orbits for families of polynomials defined over fields of positive characteristic, arXiv:2508.06279v2, 1 April 2026. arXiv:2508.06279v2, §2.3, Remark 2.7, p. 7, paragraph discussing condition (2) of Conjecture 2.6. Condition (2) and equation (2.3.1) are on p. 6. The expectation also appears in v1 (2025) and in the 2026 journal version.

## Definitions and assumptions

    The base field $L$ may be finite. Parameters range over all of $K=\overline{L}$. The family is monic of fixed degree $d\ge2$ with zero $x^{d-1}$ coefficient. The notation $f_\lambda^{\circ r}$ denotes the $r$-fold compositional iterate. The index $j$ and time $k$ are independent of $\lambda$. The two positive times $m,n$ may depend on $\lambda$ and can be chosen independently.
