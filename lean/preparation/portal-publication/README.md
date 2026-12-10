# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Isgur–Kuznetsov–Tanny Conjecture 3.3 on nested ceiling recursions

## Original statement

    Prove that if a recursion of the form (1.1) generates the sequence $R(n)=\lceil rn/q\rceil$ for all positive integers $n$, then the reduced numerator $r$ is $1$.

## Source or original work

    Abraham Isgur, Vitaly Kuznetsov, and Stephen M. Tanny, Nested Recursions with Ceiling Function Solutions, arXiv:1204.6714v1 (30 April 2012). Section 3, Conjecture 3.3, page 9, opening sentence.

## Definitions and assumptions

    Let $r$ and $q$ be coprime positive integers. In (1.1), $k$ and every $p_i$ are positive integers, each inner lag $a_{ij}$ is a positive integer, and the shifts $s_i$ and the constant $\nu$ are integers. Prescribe a finite list of positive integer initial values $R(1)=\xi_1,\ldots,R(c)=\xi_c$. For $n>c$, use (1.1).
    
    $$R(n)=\sum_{i=1}^{k}R\!\left(n-s_i-\sum_{j=1}^{p_i}R(n-a_{ij})\right)+\nu.$$
    
    Generation means that the sequence agrees with the initial values and that for every $n>c$, each inner index $n-a_{ij}$ and each outer index $n-s_i-\sum_{j=1}^{p_i}R(n-a_{ij})$ lies in $\{1,\ldots,n-1\}$. The resulting sequence is uniquely determined on the positive integers.
