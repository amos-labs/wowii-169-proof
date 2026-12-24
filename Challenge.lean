module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Advertised Statement: Written on the Wall II, Conjecture 169

Trusted statement surface for the machine-checked resolution of Conjecture 169 from
Ermelinda DeLaViña's *Written on the Wall II* (*Conjectures of Graffiti.pc*), matching
the exact formal statement in `google-deepmind/formal-conjectures`
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture169.lean`) and the invariant
definitions `SimpleGraph.Ls` and `SimpleGraph.distEven` in `FormalConjecturesForMathlib`
verbatim:

For every finite nontrivial connected simple graph $G$,
$$L_s(G) \ge 1 + \max_v \operatorname{dist}_{\mathrm{even}}(v) - \min_v \operatorname{dist}_{\mathrm{even}}(v),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree of $G$ and
$\operatorname{dist}_{\mathrm{even}}(v)$ is the number of vertices at even distance from $v$.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- Number of vertices in `G` at even graph distance from `v`. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end SimpleGraph

open SimpleGraph

/-- WOWII Conjecture 169: for every finite nontrivial connected simple graph `G`,
`1 + maxDistEven - minDistEven ≤ Ls G`. -/
theorem WrittenOnTheWallII.GraphConjecture169.conjecture169
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  sorry
