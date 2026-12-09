# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    C*-Algebraic Smale Mean Value Conjecture (Constant 1)

## Original statement

    Let $A$ be a commutative complex $C^*$-algebra and let $n\ge 2$ be an integer. For any $a_1,\ldots,a_n\in A$, let $P(t)=\prod_{i=1}^n(t-a_i)$ be the split monic polynomial of degree $n$ evaluated at $t\in A$. For every $z\in A$ with $P'(z)\ne0$, does there exist $w\in A$ with $P'(w)=0$ such that
    
    $$
    \frac{\lVert P(z)-P(w)\rVert}{\lVert z-w\rVert}\le \lVert P'(z)\rVert.
    $$

## Source or original work

    K. Mahesh Krishna, C*-Algebraic Smale Mean Value Conjecture and Dubinin-Sugawa Dual Mean Value Conjecture, arXiv:2206.08154v1 (2022). Section 2, pp. 4–5, Conjecture 2.1, first norm inequality. The derivative is defined at the start of Section 2.

## Definitions and assumptions

    The derivative is the sum of the products obtained by omitting one factor at a time.
    
    $$
    P'(t)=\sum_{j=1}^{n}\prod_{\substack{1\le i\le n\\ i\ne j}}(t-a_i).
    $$
    
    Roots may repeat. Every product in these definitions has at least one factor, so the formulas also apply to algebras without a unit. The conditions on the derivatives imply $z\ne w$ and thus $\lVert z-w\rVert>0$. The norms are those of $A$ and the division is real. Lean quantifies over algebra carriers in $\mathrm{Type}\,0$.
