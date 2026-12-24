module

public import WOWII169.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace WOWII169.GraphConjecture169

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Nontrivial α] in
private lemma card_sdiff_le_ls_of_connected_dominating
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (D : Finset α) (hD_ne : D.Nonempty)
    (hD_conn : (G.induce (D : Set α)).Connected)
    (hD_dom : ∀ v ∉ D, ∃ u ∈ D, G.Adj v u) :
    ((Fintype.card α - D.card : ℕ) : ℝ) ≤ Ls G := by
  classical
  unfold Ls
  obtain ⟨d₀, hd₀⟩ := hD_ne
  have : Nonempty α := ⟨d₀⟩
  have : Nonempty ↥(D : Set α) := ⟨⟨d₀, hd₀⟩⟩
  obtain ⟨HD, hHD_le, hHD_tree⟩ := hD_conn.exists_isTree_le
  let p : (v : α) → v ∉ D → α := fun v hv => Classical.choose (hD_dom v hv)
  have hp_mem : ∀ (v : α) (hv : v ∉ D), p v hv ∈ D :=
    fun v hv => (Classical.choose_spec (hD_dom v hv)).1
  have hp_adj : ∀ (v : α) (hv : v ∉ D), G.Adj v (p v hv) :=
    fun v hv => (Classical.choose_spec (hD_dom v hv)).2
  let H : SimpleGraph α :=
    { Adj := fun x y =>
        (∃ hx : x ∈ D, ∃ hy : y ∈ D, HD.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (∃ hx : x ∉ D, y = p x hx) ∨
        (∃ hy : y ∉ D, x = p y hy)
      symm := ⟨by
        intro x y hxy
        rcases hxy with ⟨hx, hy, h1⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact Or.inl ⟨hy, hx, h1.symm⟩
        · exact Or.inr (Or.inr ⟨hx, rfl⟩)
        · exact Or.inr (Or.inl ⟨hy, rfl⟩)⟩
      loopless := ⟨by
        intro x hxx
        rcases hxx with ⟨hx, _, h1⟩ | ⟨hx, heq⟩ | ⟨hx, heq⟩
        · exact HD.loopless.irrefl ⟨x, hx⟩ h1
        · exact hx (heq ▸ hp_mem x hx)
        · exact hx (heq ▸ hp_mem x hx)⟩ }
  have hHG : H ≤ G := by
    intro x y hxy
    rcases hxy with ⟨hx, hy, h1⟩ | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hHD_le h1
    · exact hp_adj x hx
    · exact (hp_adj y hy).symm
  have hH_leaf : ∀ v ∉ D, H.degree v = 1 := by
    intro v hv
    rw [← H.card_neighborFinset_eq_degree v]
    have hnb : H.neighborFinset v = {p v hv} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hvw
        rcases hvw with ⟨hvD, _, _⟩ | ⟨_, h2⟩ | ⟨hw, hveq⟩
        · exact (hv hvD).elim
        · exact h2
        · exact (hv (hveq ▸ hp_mem w hw)).elim
      · rintro rfl
        exact Or.inr (Or.inl ⟨hv, rfl⟩)
    rw [hnb, Finset.card_singleton]
  let embD : HD →g H :=
    { toFun := fun u => u.1
      map_rel' := fun h1 => Or.inl ⟨_, _, h1⟩ }
  have hH_reach_d0 : ∀ x : α, H.Reachable d₀ x := by
    intro x
    by_cases hx : x ∈ D
    · obtain ⟨q⟩ := hHD_tree.connected ⟨d₀, hd₀⟩ ⟨x, hx⟩
      exact ⟨q.map embD⟩
    · obtain ⟨q⟩ := hHD_tree.connected ⟨d₀, hd₀⟩ ⟨p x hx, hp_mem x hx⟩
      have hadj_px : H.Adj (p x hx) x := Or.inr (Or.inr ⟨hx, rfl⟩)
      have hr1 : H.Reachable d₀ (p x hx) := ⟨q.map embD⟩
      exact hr1.trans (Adj.reachable hadj_px)
  have hH_conn : H.Connected :=
    Connected.mk (fun a b => (hH_reach_d0 a).symm.trans (hH_reach_d0 b))
  have hH_acyc : H.IsAcyclic := by
    intro u c hc
    have hsupp_D : ∀ z ∈ c.support, z ∈ (D : Set α) := by
      intro z hz
      by_contra hz_not
      have hz_not' : z ∉ D := hz_not
      let r : H.Walk z z := c.rotate z hz
      have hr : r.IsCycle := hc.rotate hz
      have hs1 : H.Adj z r.snd := r.adj_snd hr.not_nil
      have hs2 : H.Adj z r.penultimate := (r.adj_penultimate hr.not_nil).symm
      have heq1 : r.snd = p z hz_not' := by
        rcases hs1 with ⟨hzD, _, _⟩ | ⟨_, h2⟩ | ⟨hw, hzeq⟩
        · exact (hz_not' hzD).elim
        · exact h2
        · exact (hz_not' (hzeq ▸ hp_mem _ hw)).elim
      have heq2 : r.penultimate = p z hz_not' := by
        rcases hs2 with ⟨hzD, _, _⟩ | ⟨_, h2⟩ | ⟨hw, hzeq⟩
        · exact (hz_not' hzD).elim
        · exact h2
        · exact (hz_not' (hzeq ▸ hp_mem _ hw)).elim
      exact hr.snd_ne_penultimate (heq1.trans heq2.symm)
    let ci := c.induce (D : Set α) hsupp_D
    have hci : ci.IsCycle := by
      apply (Walk.isCycle_map_iff_of_injective
        (f := (SimpleGraph.Embedding.induce (G := H) (D : Set α)).toHom)
        (SimpleGraph.Embedding.induce (G := H) (D : Set α)).injective).mp
      rw [show ci.map (SimpleGraph.Embedding.induce (G := H) (D : Set α)).toHom = c from
        Walk.map_induce c hsupp_D]
      exact hc
    let isoHD : H.induce (D : Set α) ≃g HD :=
      { toEquiv := Equiv.refl ↥(D : Set α)
        map_rel_iff' := by
          intro a b
          change HD.Adj a b ↔ H.Adj a.1 b.1
          constructor
          · intro h1
            exact Or.inl ⟨a.2, b.2, h1⟩
          · intro hab
            rcases hab with ⟨_, _, h1⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
            · exact h1
            · exact (ha a.2).elim
            · exact (hb b.2).elim }
    have hci' : (ci.map isoHD.toHom).IsCycle :=
      (Walk.isCycle_map_iff_of_injective isoHD.injective).mpr hci
    exact hHD_tree.isAcyclic _ hci'
  have hH_tree : H.IsTree := ⟨hH_conn, hH_acyc⟩
  let T : G.Subgraph := G.toSubgraph H hHG
  have hTspan : T.IsSpanning := SimpleGraph.toSubgraph.isSpanning H hHG
  let isoT : T.coe ≃g H :=
    { toEquiv := Equiv.Set.univ α
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hTtree : IsTree T.coe := (Iso.isTree_iff isoT).mpr hH_tree
  let leavesT := T.verts.toFinset.filter (fun w => T.degree w = 1)
  have hsdiff_sub : Finset.univ \ D ⊆ leavesT := by
    intro v hv
    have hv_not : v ∉ D := (Finset.mem_sdiff.mp hv).2
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have : v ∈ T.verts := hTspan v
      simpa using this
    · rw [show T = G.toSubgraph H hHG from rfl, degree_toSubgraph G H hHG]
      exact hH_leaf v hv_not
  have hcard_le : Fintype.card α - D.card ≤ leavesT.card := by
    have hsubD : D ⊆ Finset.univ := Finset.subset_univ D
    have hsd : (Finset.univ \ D).card + D.card = Fintype.card α := by
      simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card hsubD
    have hle_sd := Finset.card_le_card hsdiff_sub
    omega
  have hbdd : BddAbove (Set.image (fun S : Subgraph G =>
      ((S.verts.toFinset.filter (fun w => S.degree w = 1)).card : ℝ))
      { S : Subgraph G | S.IsSpanning ∧ IsTree S.coe }) := by
    refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨S, -, rfl⟩
    exact Nat.cast_le.mpr (Finset.card_le_univ _)
  have hmem : (leavesT.card : ℝ) ∈ Set.image (fun S : Subgraph G =>
      ((S.verts.toFinset.filter (fun w => S.degree w = 1)).card : ℝ))
      { S : Subgraph G | S.IsSpanning ∧ IsTree S.coe } :=
    ⟨T, ⟨hTspan, hTtree⟩, rfl⟩
  exact le_trans (Nat.cast_le.mpr hcard_le) (le_csSup hbdd hmem)

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma exists_adj_dist_pred_of_ne
    (G : SimpleGraph α) (hc : G.Connected) (w x : α) (hxw : x ≠ w) :
    ∃ u : α, G.Adj x u ∧ G.dist w u + 1 = G.dist w x := by
  obtain ⟨q, _, hq⟩ := hc.exists_path_of_dist x w
  cases q with
  | nil => exact (hxw rfl).elim
  | @cons _ u _ hadj q' =>
      refine ⟨u, hadj, ?_⟩
      have h1 : G.dist u w ≤ q'.length := G.dist_le q'
      have h2 : G.dist x w ≤ 1 + G.dist u w := by
        obtain ⟨r, _, hr⟩ := hc.exists_path_of_dist u w
        calc G.dist x w ≤ (Walk.cons hadj r).length := G.dist_le _
          _ = 1 + G.dist u w := by simp [hr, Nat.add_comm]
      simp only [Walk.length_cons] at hq
      have hc1 : G.dist w u = G.dist u w := dist_comm
      have hc2 : G.dist w x = G.dist x w := dist_comm
      omega

omit [Fintype α] [Nontrivial α] in
private lemma induce_connected_of_dist_descent
    (G : SimpleGraph α) (D : Finset α) (w : α) (hw : w ∈ D)
    (hstep : ∀ y ∈ D, y ≠ w → ∃ u ∈ D, G.Adj y u ∧ G.dist w u < G.dist w y) :
    (G.induce (D : Set α)).Connected := by
  classical
  have : Nonempty ↥(D : Set α) := ⟨⟨w, hw⟩⟩
  have hreach : ∀ d : ℕ, ∀ y : ↥(D : Set α), G.dist w y.1 ≤ d →
      (G.induce (D : Set α)).Reachable ⟨w, hw⟩ y := by
    intro d
    induction d with
    | zero =>
        intro y hd0
        by_cases hyw : y.1 = w
        · have heq : y = ⟨w, hw⟩ := Subtype.ext hyw
          rw [heq]
        · obtain ⟨u, _, _, hlt⟩ := hstep y.1 y.2 hyw
          omega
    | succ d ih =>
        intro y hle
        by_cases hyw : y.1 = w
        · have heq : y = ⟨w, hw⟩ := Subtype.ext hyw
          rw [heq]
        · obtain ⟨u, huD, hadj, hlt⟩ := hstep y.1 y.2 hyw
          have hu_le : G.dist w (⟨u, huD⟩ : ↥(D : Set α)).1 ≤ d := by
            dsimp
            omega
          have hu_reach := ih ⟨u, huD⟩ hu_le
          exact hu_reach.trans (Adj.reachable hadj.symm)
  exact Connected.mk (fun a b =>
    (hreach (G.dist w a.1) a le_rfl).symm.trans (hreach (G.dist w b.1) b le_rfl))

omit [Nontrivial α] in
private lemma even_layer_bfs_ls_lower_bound
    (G : SimpleGraph α) [DecidableRel G.Adj] (hc : G.Connected) (w : α) :
    (Fintype.card α : ℝ) + 1 - 2 * (distEven G w : ℝ) ≤ Ls G := by
  classical
  let E : Finset α := Finset.univ.filter (fun x => Even (G.dist w x))
  have hwE : w ∈ E := by simp [E]
  have hE_card : E.card = distEven G w := rfl
  let pred : α → α := fun x =>
    if hx : x ≠ w then Classical.choose (exists_adj_dist_pred_of_ne G hc w x hx) else w
  have hpred_spec : ∀ x : α, x ≠ w →
      G.Adj x (pred x) ∧ G.dist w (pred x) + 1 = G.dist w x := by
    intro x hx
    dsimp [pred]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (exists_adj_dist_pred_of_ne G hc w x hx)
  let D : Finset α := E ∪ (E.erase w).image pred
  have hwD : w ∈ D := Finset.mem_union_left _ hwE
  have hD_conn : (G.induce (D : Set α)).Connected := by
    refine induce_connected_of_dist_descent G D w hwD ?_
    intro y hyD hyw
    by_cases hyE : y ∈ E
    · have hy_er : y ∈ E.erase w := Finset.mem_erase.mpr ⟨hyw, hyE⟩
      have hpD : pred y ∈ D := Finset.mem_union_right _ (Finset.mem_image_of_mem pred hy_er)
      obtain ⟨hadj, hd⟩ := hpred_spec y hyw
      exact ⟨pred y, hpD, hadj, by omega⟩
    · obtain ⟨u, hadj, hd⟩ := exists_adj_dist_pred_of_ne G hc w y hyw
      have hnot_ev : ¬ Even (G.dist w y) := fun hev =>
        hyE (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hev⟩)
      have hev_u : Even (G.dist w u) := by
        rw [← hd, Nat.even_add_one, Classical.not_not] at hnot_ev
        exact hnot_ev
      have huD : u ∈ D :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hev_u⟩)
      exact ⟨u, huD, hadj, by omega⟩
  have hD_dom : ∀ z ∉ D, ∃ u ∈ D, G.Adj z u := by
    intro z hzD
    have hzw : z ≠ w := fun h1 => hzD (h1 ▸ hwD)
    have hzE : z ∉ E := fun h1 => hzD (Finset.mem_union_left _ h1)
    obtain ⟨u, hadj, hd⟩ := exists_adj_dist_pred_of_ne G hc w z hzw
    have hnot_ev : ¬ Even (G.dist w z) := fun hev =>
      hzE (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hev⟩)
    have hev_u : Even (G.dist w u) := by
      rw [← hd, Nat.even_add_one, Classical.not_not] at hnot_ev
      exact hnot_ev
    exact ⟨u, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hev_u⟩), hadj⟩
  have hls := card_sdiff_le_ls_of_connected_dominating G D ⟨w, hwD⟩ hD_conn hD_dom
  have hD_ub : D.card + 1 ≤ 2 * distEven G w := by
    have h1 : D.card ≤ E.card + ((E.erase w).image pred).card := Finset.card_union_le _ _
    have h2 : ((E.erase w).image pred).card ≤ (E.erase w).card := Finset.card_image_le
    have h3 : (E.erase w).card + 1 = E.card := Finset.card_erase_add_one hwE
    omega
  have hsub_cast : (Fintype.card α : ℝ) - (D.card : ℝ) ≤ ((Fintype.card α - D.card : ℕ) : ℝ) := by
    by_cases hle : D.card ≤ Fintype.card α
    · rw [Nat.cast_sub hle]
    · have h0 : Fintype.card α - D.card = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, Nat.cast_zero]
      have hlt : (Fintype.card α : ℝ) ≤ (D.card : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
  have hD_cast : ((D.card + 1 : ℕ) : ℝ) ≤ ((2 * distEven G w : ℕ) : ℝ) := Nat.cast_le.mpr hD_ub
  push_cast at hD_cast
  linarith

omit [Nontrivial α] in
private lemma odd_layer_bfs_ls_lower_bound
    (G : SimpleGraph α) [DecidableRel G.Adj] (hc : G.Connected) (v : α) :
    2 * (distEven G v : ℝ) - (Fintype.card α : ℝ) + (G.degree v : ℝ) - 1 ≤ Ls G := by
  classical
  let E : Finset α := Finset.univ.filter (fun x => Even (G.dist v x))
  let O : Finset α := Finset.univ.filter (fun x => ¬ Even (G.dist v x))
  have hEO_card : E.card + O.card = Fintype.card α := by
    have hdisj : Disjoint E O := by
      refine Finset.disjoint_left.mpr ?_
      intro x hxE hxO
      exact (Finset.mem_filter.mp hxO).2 (Finset.mem_filter.mp hxE).2
    have hun : E ∪ O = Finset.univ := by
      ext x
      simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]
  have hE_card : E.card = distEven G v := rfl
  have hnb_sub_O : G.neighborFinset v ⊆ O := by
    intro z hz
    have hadj : G.Adj v z := (G.mem_neighborFinset v z).mp hz
    have hd1 : G.dist v z = 1 := G.dist_eq_one_iff_adj.mpr hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
    rw [hd1]
    decide
  let O_hi : Finset α := O \ G.neighborFinset v
  have hOhi_card : O_hi.card + G.degree v = O.card := by
    rw [← G.card_neighborFinset_eq_degree v]
    exact Finset.card_sdiff_add_card_eq_card hnb_sub_O
  let pred : α → α := fun x =>
    if hx : x ≠ v then Classical.choose (exists_adj_dist_pred_of_ne G hc v x hx) else v
  have hpred_spec : ∀ x : α, x ≠ v →
      G.Adj x (pred x) ∧ G.dist v (pred x) + 1 = G.dist v x := by
    intro x hx
    dsimp [pred]
    rw [dite_eq_left hx]
    exact Classical.choose_spec (exists_adj_dist_pred_of_ne G hc v x hx)
  let D : Finset α := insert v (O ∪ O_hi.image pred)
  have hvD : v ∈ D := Finset.mem_insert_self v _
  have hD_conn : (G.induce (D : Set α)).Connected := by
    refine induce_connected_of_dist_descent G D v hvD ?_
    intro y hyD hyv
    by_cases hyO : y ∈ O
    · by_cases hyN : y ∈ G.neighborFinset v
      · have hadj : G.Adj v y := (G.mem_neighborFinset v y).mp hyN
        have hd1 : G.dist v y = 1 := G.dist_eq_one_iff_adj.mpr hadj
        exact ⟨v, hvD, hadj.symm, by simp [hd1]⟩
      · have hy_hi : y ∈ O_hi := Finset.mem_sdiff.mpr ⟨hyO, hyN⟩
        have hpD : pred y ∈ D :=
          Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem pred hy_hi))
        obtain ⟨hadj, hd⟩ := hpred_spec y hyv
        exact ⟨pred y, hpD, hadj, by omega⟩
    · obtain ⟨u, hadj, hd⟩ := exists_adj_dist_pred_of_ne G hc v y hyv
      have hev_y : Even (G.dist v y) := by
        by_contra hnot
        exact hyO (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hnot⟩)
      have hodd_u : ¬ Even (G.dist v u) := by
        rw [← hd, Nat.even_add_one] at hev_y
        exact hev_y
      have huD : u ∈ D :=
        Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hodd_u⟩))
      exact ⟨u, huD, hadj, by omega⟩
  have hD_dom : ∀ z ∉ D, ∃ u ∈ D, G.Adj z u := by
    intro z hzD
    have hzv : z ≠ v := fun h1 => hzD (h1 ▸ hvD)
    have hzO : z ∉ O := fun h1 => hzD (Finset.mem_insert_of_mem (Finset.mem_union_left _ h1))
    obtain ⟨u, hadj, hd⟩ := exists_adj_dist_pred_of_ne G hc v z hzv
    have hev_z : Even (G.dist v z) := by
      by_contra hnot
      exact hzO (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnot⟩)
    have hodd_u : ¬ Even (G.dist v u) := by
      rw [← hd, Nat.even_add_one] at hev_z
      exact hev_z
    exact ⟨u,
      Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hodd_u⟩)),
      hadj⟩
  have hls := card_sdiff_le_ls_of_connected_dominating G D ⟨v, hvD⟩ hD_conn hD_dom
  have hD_ub : D.card + G.degree v + 2 * distEven G v ≤ 2 * Fintype.card α + 1 := by
    have h1 : D.card ≤ 1 + (O.card + (O_hi.image pred).card) := by
      have ha : D.card ≤ (O ∪ O_hi.image pred).card + 1 := Finset.card_insert_le _ _
      have hb : (O ∪ O_hi.image pred).card ≤ O.card + (O_hi.image pred).card := Finset.card_union_le _ _
      omega
    have h2 : (O_hi.image pred).card ≤ O_hi.card := Finset.card_image_le
    omega
  have hsub_cast : (Fintype.card α : ℝ) - (D.card : ℝ) ≤ ((Fintype.card α - D.card : ℕ) : ℝ) := by
    by_cases hle : D.card ≤ Fintype.card α
    · rw [Nat.cast_sub hle]
    · have h0 : Fintype.card α - D.card = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, Nat.cast_zero]
      have hlt : (Fintype.card α : ℝ) ≤ (D.card : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
  have hD_cast : ((D.card + G.degree v + 2 * distEven G v : ℕ) : ℝ) ≤
      ((2 * Fintype.card α + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hD_ub
  push_cast at hD_cast
  linarith

omit [Nontrivial α] in
private lemma leaf_dist_eq_succ
    (G : SimpleGraph α) [DecidableRel G.Adj] (hc : G.Connected)
    (v u x : α) (hdeg1 : G.degree v = 1) (hvu : G.Adj v u) (hxv : x ≠ v) :
    G.dist v x = G.dist u x + 1 := by
  obtain ⟨q, _, hq⟩ := hc.exists_path_of_dist v x
  cases q with
  | nil => exact (hxv rfl).elim
  | @cons _ w _ hvw q' =>
      have hsub : ({u, w} : Finset α) ⊆ G.neighborFinset v := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzw
        · exact (G.mem_neighborFinset v z).mpr hvu
        · rw [Finset.mem_singleton.mp hzw]
          exact (G.mem_neighborFinset v w).mpr hvw
      have hwu : w = u := by
        by_contra hne
        have hc2 : ({u, w} : Finset α).card = 2 := Finset.card_pair (Ne.symm hne)
        have hle := Finset.card_le_card hsub
        rw [hc2, G.card_neighborFinset_eq_degree v, hdeg1] at hle
        omega
      subst hwu
      have h1 : G.dist w x ≤ q'.length := G.dist_le q'
      have h2 : G.dist v x ≤ G.dist w x + 1 := by
        obtain ⟨r, _, hr⟩ := hc.exists_path_of_dist w x
        calc G.dist v x ≤ (Walk.cons hvw r).length := G.dist_le _
          _ = G.dist w x + 1 := by simp [hr]
      simp only [Walk.length_cons] at hq
      omega

omit [Nontrivial α] in
private lemma leaf_dist_even_compl_eq
    (G : SimpleGraph α) [DecidableRel G.Adj] (hc : G.Connected)
    (v u : α) (hdeg1 : G.degree v = 1) (hvu : G.Adj v u) :
    distEven G v + distEven G u = Fintype.card α := by
  classical
  unfold distEven
  let Ev := Finset.univ.filter (fun w => Even (G.dist v w))
  let Eu := Finset.univ.filter (fun w => Even (G.dist u w))
  have hdisj : Disjoint Ev Eu := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    have he1 : Even (G.dist v x) := (Finset.mem_filter.mp hx1).2
    have he2 : Even (G.dist u x) := (Finset.mem_filter.mp hx2).2
    by_cases hxv : x = v
    · subst hxv
      have hd1 : G.dist u x = 1 := G.dist_eq_one_iff_adj.mpr hvu.symm
      rw [hd1] at he2
      exact (by decide : ¬ Even 1) he2
    · have hstep := leaf_dist_eq_succ G hc v u x hdeg1 hvu hxv
      rw [hstep, Nat.even_add_one] at he1
      exact he1 he2
  have hun : Ev ∪ Eu = Finset.univ := by
    ext x
    simp only [Ev, Eu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxv : x = v
    · subst hxv
      have hd0 : G.dist x x = 0 := dist_self
      rw [hd0]
      simp [Even.zero]
    · have hstep := leaf_dist_eq_succ G hc v u x hdeg1 hvu hxv
      rw [hstep, Nat.even_add_one]
      tauto
  change Ev.card + Eu.card = Fintype.card α
  rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ]

theorem conjecture169 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  dsimp only
  have hmin_mem : (Finset.univ.image (distEven G)).min' (by simp) ∈ Finset.univ.image (distEven G) :=
    Finset.min'_mem _ (by simp)
  obtain ⟨wmin, -, hwmin⟩ := Finset.mem_image.mp hmin_mem
  have hev_lb := even_layer_bfs_ls_lower_bound G h wmin
  rw [hwmin] at hev_lb
  by_cases h_split :
      (Finset.univ.image (distEven G)).max' (by simp) +
        (Finset.univ.image (distEven G)).min' (by simp) ≤ Fintype.card α
  · have hsum_r : (((Finset.univ.image (distEven G)).max' (by simp) : ℕ) : ℝ) +
        (((Finset.univ.image (distEven G)).min' (by simp) : ℕ) : ℝ) ≤
      (Fintype.card α : ℝ) := by exact_mod_cast h_split
    linarith
  · have hmax_mem : (Finset.univ.image (distEven G)).max' (by simp) ∈ Finset.univ.image (distEven G) :=
      Finset.max'_mem _ (by simp)
    obtain ⟨vmax, -, hvmax⟩ := Finset.mem_image.mp hmax_mem
    have hodd_lb := odd_layer_bfs_ls_lower_bound G h vmax
    rw [hvmax] at hodd_lb
    have hdeg_pos : 0 < G.degree vmax := h.preconnected.degree_pos_of_nontrivial vmax
    have hdeg2 : 2 ≤ G.degree vmax := by
      by_contra hlt2
      have hdeg1 : G.degree vmax = 1 := by omega
      have hnb_pos : 0 < (G.neighborFinset vmax).card := by
        rw [G.card_neighborFinset_eq_degree vmax]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hnb_pos
      have hvu : G.Adj vmax u := (G.mem_neighborFinset vmax u).mp hu
      have hcompl := leaf_dist_even_compl_eq G h vmax u hdeg1 hvu
      have hmin_le : (Finset.univ.image (distEven G)).min' (by simp) ≤ distEven G u :=
        Finset.min'_le _ (distEven G u) (Finset.mem_image_of_mem (distEven G) (Finset.mem_univ u))
      omega
    have hdeg2_r : (2 : ℝ) ≤ (G.degree vmax : ℝ) := by exact_mod_cast hdeg2
    linarith

end WOWII169.GraphConjecture169
