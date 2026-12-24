# Proof of Written on the Wall II, Conjecture 169 in Lean 4

Machine-checked Lean 4.36.0 resolution of **Conjecture 169** from Ermelinda DeLaViña's *Written on the Wall II* (*Conjectures of Graffiti.pc*), matching the exact formal statement in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture169.lean) and the invariant definitions `SimpleGraph.Ls` and `SimpleGraph.distEven` in `FormalConjecturesForMathlib` verbatim.

Synthesized and kernel-verified autonomously on local CPU (`13.11s` cold-start, `0` LLM calls, `481`-line `WOWII169/Proof.lean`) by **AMOS Labs Lintel** against an offline December 15, 2026 snapshot of `formal-conjectures`.

## Theorem

For every finite nontrivial connected simple graph $G$:

$$L_s(G) \ge 1 + \max_{v \in V(G)} \operatorname{dist}_{\mathrm{even}}(v) - \min_{v \in V(G)} \operatorname{dist}_{\mathrm{even}}(v)$$

where $L_s(G)$ is the maximum number of leaves over all spanning trees of $G$ (`SimpleGraph.Ls`) and $\operatorname{dist}_{\mathrm{even}}(v)$ is the number of vertices at even graph distance from $v$ (`SimpleGraph.distEven`).

## Proof Overview

1. **Connected-Dominating-Set to Spanning-Tree-Leaf Bridge (`card_sdiff_le_ls_of_connected_dominating`):** Any nonempty connected dominating set $D \subseteq V(G)$ extends to a spanning tree of $G$ in which every vertex of $V(G) \setminus D$ is a pendant leaf, yielding $L_s(G) \ge |V(G)| - |D|$.
2. **Even-Layer BFS Backbone (`even_layer_bfs_ls_lower_bound`):** From $w_{\min} \in \arg\min_w \operatorname{dist}_{\mathrm{even}}(w)$, uniting the even distance layers $E(w_{\min})$ with one shortest-path parent per vertex of $E(w_{\min}) \setminus \{w_{\min}\}$ forms a connected dominating set of size at most $2\operatorname{dist}_{\mathrm{even}}(w_{\min}) - 1$, giving $L_s(G) \ge |V(G)| + 1 - 2\min_v \operatorname{dist}_{\mathrm{even}}(v)$.
3. **Odd-Layer BFS Backbone (`odd_layer_bfs_ls_lower_bound`):** From $v_{\max} \in \arg\max_v \operatorname{dist}_{\mathrm{even}}(v)$, uniting $\{v_{\max}\}$, the odd distance layers $O(v_{\max})$, and one shortest-path parent per vertex of $O(v_{\max}) \setminus N_G(v_{\max})$ gives $L_s(G) \ge 2\max_v \operatorname{dist}_{\mathrm{even}}(v) - |V(G)| + \deg_G(v_{\max}) - 1$.
4. **Leaf-Parity Dichotomy (`conjecture169`):** If $\max \operatorname{dist}_{\mathrm{even}} + \min \operatorname{dist}_{\mathrm{even}} \le |V(G)|$, Step 2 closes the inequality directly. Otherwise $\max \operatorname{dist}_{\mathrm{even}} + \min \operatorname{dist}_{\mathrm{even}} > |V(G)|$, which forces $\deg_G(v_{\max}) \ge 2$ (a degree-1 vertex $v$ with neighbor $u$ satisfies $\operatorname{dist}_{\mathrm{even}}(v) + \operatorname{dist}_{\mathrm{even}}(u) = |V(G)|$ by `leaf_dist_even_compl_eq`), and averaging Steps 2 and 3 cancels $|V(G)|$ identically.

## Verification

- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (Mathlib-only dependency)
- **Axioms:** `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` `native_decide`, `0` custom axioms)
- **Comparator Config:** [`comparator.json`](comparator.json) (`Challenge` vs. `Solution`)
- **Attribution:** Rick Barkley & AMOS Labs (`https://www.amoslabs.com/lintel`)
