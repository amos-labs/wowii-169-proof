module

public import WOWII169

public section

/-!
# Proved Solution: Written on the Wall II, Conjecture 169

Connects the advertised statement `WrittenOnTheWallII.GraphConjecture169.conjecture169`
in `Challenge.lean` to its complete, sorry-free Lean 4 proof in `WOWII169.Proof`.
-/

open SimpleGraph

theorem WrittenOnTheWallII.GraphConjecture169.conjecture169
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G :=
  WOWII169.GraphConjecture169.conjecture169 G h
