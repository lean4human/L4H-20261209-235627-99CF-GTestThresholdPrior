# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The threshold prior of the G-test for quantum state identity

## Original statement

    For every subgroup $G\le S_n$ and every partition $\mu$ allowed in the unequal case, let $W_\mu$ be the set of length-$n$ words with $\mu_i$ occurrences of letter $i$. Write $M=|W_\mu|=n!/\prod_i\mu_i!$ and let $O$ be the number of orbits of $G$ on $W_\mu$ under permutation of positions.
    
    Determine the prior threshold for comparing the $G$-test with the trivial test that always declares the states unequal. Is the $G$-test's probability of wrongly accepting the unequal input equal to $O/M$, with the threshold given by
    $$
    p^*(G,\mu)=\frac{O}{M+O}\,?
    $$
    The claim is that the trivial test has higher average success probability for $p<p^*(G,\mu)$, the two tests tie at $p=p^*(G,\mu)$, and the $G$-test has higher average success probability for $p>p^*(G,\mu)$.

## Source or original work

    Harry Buhrman, Dmitry Grinko, Philip Verduyn Lunel and Jordi Weggemans, Permutation tests for quantum state identity, arXiv:2405.09626v2 (14 April 2026).

## Definitions and assumptions

    The inputs are $n$ pure states in $\mathbb C^d$. Let $\mu=(\mu_1,\ldots,\mu_d)$ with $\mu_1\ge\cdots\ge\mu_d\ge 0$, $\sum_i\mu_i=n$, and $\mu_2>0$. With prior $p\in[0,1]$, the input in the equal case is $|\phi\rangle^{\otimes n}$ for a unit vector $\phi$. With prior $1-p$, the input in the unequal case is $U^{\otimes n}|w\rangle$ for $w\in W_\mu$ and $U\in U(d)$, averaged over a uniform permutation of the input positions.
    
    Let $\psi(\pi)$ permute the tensor factors so that the new letter at position $j$ is the old letter at $\pi^{-1}(j)$. The $G$-test reports equality with effect $\Pi_G=|G|^{-1}\sum_{\pi\in G}\psi(\pi)$ and inequality with effect $I-\Pi_G$. The false acceptance probability is $\operatorname{Tr}(\Pi_G\widetilde\rho_{\ne}^\mu)$ in the paper's Haar-averaged model. Equivalently, the Lean statement uses the position-averaged state at each fixed $U$ and the equal state at each fixed $\phi$. The traces giving the two conditional success probabilities are independent of $U$ and $\phi$. If those probabilities are $P_c$ and $P_s$, the average success probability is $pP_c+(1-p)P_s$. The trivial test succeeds with probability $1-p$.
