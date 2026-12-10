# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Frieden–Pylyavskyy–Rybnikov Conjecture 4.10 on adapted reversal words and four-wire avoidance

## Original statement

    Let $n$ be a natural number and let $w=(i_1,\ldots,i_N)$ be a reduced word for the longest permutation $w_0$ of $S_n$, the reversal of the order of $n$ wires. Thus $1\le i_r<n$, the adjacent swaps in the recorded order take the identity arrangement to its reversal, and $N=\binom{n}{2}$.
    
    For each choice of four distinct wires, delete all crossings except those between two of the chosen wires. At each retained crossing record the one-based index of the left of the two crossing wires in the current order of just the chosen wires. This gives a reduced word for the reversal in $S_4$, called a four-wire subnetwork. Put
    $$X=\{123212,321232,212321,232123\},$$
    where the digits denote successive adjacent-swap indices. Call $w$ $X$-avoiding if every four-wire subnetwork lies outside $X$.
    
    An orientation of the path $A_{n-1}$ directs each edge between successive generators. The word $w$ is adapted to such an orientation if $i_r$ is a source (all incident edges point away from it) at every step $r$, starting from that orientation and reversing all the edges incident to $i_r$ after each step.
    
    Prove that, for every $n$ and every such $w$, $w$ is $X$-avoiding if and only if it is adapted to some orientation of $A_{n-1}$.

## Source or original work

    Gabriel Frieden, Pavlo Pylyavskyy and Leonid Rybnikov, The big cactus group, invariant tensors, and rectangular tableaux, arXiv:2610.24842v1 (2026), DOI 10.48550/arXiv.2610.24842. §4.4, Conjecture 4.10, p. 15 (PDF p. 15), first equivalence. The four subnetwork words and restriction are defined on p. 14, and adaptedness is defined immediately before Lemma 4.5 on p. 13.

## Definitions and assumptions

    The wires are initially in increasing label order. Paper generator $i$ is encoded by its zero-based value $i-1$ in Lean, while subnetwork letters retain the paper’s one-based indices. For $n<4$ the avoidance condition is vacuous. For $n=0,1$ the generator set and its path are empty, so only the empty word is permitted.
