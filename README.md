# Directed orienteering in Lean 4

The formalization covers finite directed graphs with nonnegative rational arc lengths and vertex prizes. The start $s$ and destination $t$ are prescribed and may coincide. The budget $B$ is a nonnegative rational number. A walk may revisit vertices, but each visited vertex, including either endpoint, contributes its prize only once.

[**`DirectedOP.directed_none`**](Restore/Main.lean) proves that the algorithm returns `none` exactly when there is no feasible $s$–$t$ walk.

[**`DirectedOP.directed_ratio`**](Restore/Ratio.lean) proves that whenever the algorithm returns a walk $P$, it satisfies the original budget and, for every feasible walk $Q$,

$$
\ell(P) \le B, \qquad 97 \cdot p(V(Q)) \le 112000 \cdot p(V(P)).
$$

This gives an approximation factor of $112000/97$ (about $1154.64$). [`DirectedOP.directed_orienteering`](Restore/Main.lean) proves the rounded factor of $1200$ for the same algorithm.

The theorems cover feasibility and the approximation guarantee. End-to-end polynomial running time is outside the formalized result.

## Related work

Jingyang Zhao and Mingyu Xiao posted their constant-factor approximation for directed orienteering before we made ours public. Their paper, [*Directed $k$-Tour, $k$-Stroll, and Orienteering: Constant-Factor Approximations and the Effect of Time Windows*](https://arxiv.org/abs/2612.20885), also gives constant-factor approximations for directed quota tours, quota strolls, and minimum excess, as well as approximation and hardness results for orienteering with time windows.

We independently obtained a constant-factor approximation for directed orienteering by a different proof route. Zhao and Xiao derive their guarantee via quota strolls and minimum excess. Our proof [extracts a segment from a weighted collection of walks](Restore/Ratio.lean) and uses it to recover the original length budget.
