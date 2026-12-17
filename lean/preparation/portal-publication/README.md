# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Moradi, Rampersad and Shallit’s Open Problem 2 on binary Thue–Morse shifts

## Original statement

    For each nonnegative integer $c$, what is the exact minimum number of states of a binary DFAO generating the shifted Thue–Morse sequence $(t(i+c))_{i\ge 0}$ with most-significant-digit-first input?
    
    The frozen proposition gives the finite row-count formula $2|\mathcal{B}_c|$, where $\mathcal{B}_c$ is defined below. For every $c\ge 0$, a correct DFAO with this many states exists, and every correct finite DFAO has at least this many states.

## Source or original work

    Delaram Moradi, Narad Rampersad and Jeffrey Shallit, Complexity of Linear Subsequences of k-Automatic Sequences, arXiv:2512.10017v5 (2026). Section 4.2, Open Problem 2, p. 17. Sections 1–2, pp. 2–4, specify the DFAO model and padding convention.

## Definitions and assumptions

    For $n\ge 0$, $t(n)$ is the parity of the number of ones in the binary expansion of $n$, with $t(0)=0$. On every finite binary word $w$, a correct DFAO outputs $t([w]_2+c)$ after reading $w$ from the most significant digit to the least significant digit. Here $[w]_2$ is the binary value of $w$. The empty word has value zero, and any number of leading zeros is allowed. A DFAO has a finite nonempty state set, an initial state, a total transition for each input bit, and a binary output at each state.
    
    Let $L$ be the bit length of $c$, with $L=0$ when $c=0$, and set $M=2^L$. Define
    $$
    S_c=\bigcup_{k=0}^{L}\left\{\left\lfloor\frac{c}{2^k}\right\rfloor,\left\lceil\frac{c}{2^k}\right\rceil\right\}.
    $$
    For each integer $0\le r<M$, include the flag $e=0$, and also include $e=1$ when $r+c\ge M$. Form a binary row indexed by $s\in S_c$ using
    $$
    B_c(r,e)_s=t((r+s)\bmod M)\oplus t(r)\oplus\bigl(e\,\mathbf{1}_{r+s\ge M}\bigr).
    $$
    Here $\oplus$ is XOR, and $\mathbf{1}_{r+s\ge M}$ equals one when $r+s\ge M$ and zero otherwise. Let $\mathcal{B}_c$ be the set of distinct rows, with equality at every offset. At $c=0$, the sole row is zero and the minimum is two.
