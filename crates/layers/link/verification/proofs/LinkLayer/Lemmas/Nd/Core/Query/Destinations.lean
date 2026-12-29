import LinkLayer.Effect.Nd.DropRouter
import LinkLayer.Lemmas.Nd.Core.Query.Routers
import LinkLayer.Effect.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

theorem dest_place_loop_spec (n : lm.NdState) (dst : U128) :
    ∀ (k : Nat) (at' : Usize), 8 - at'.val = k → at'.val ≤ 8 →
      ∃ idx, DestPlaceLoopSpecPost n dst at' idx := by
  intro k
  have hlen8 : n.dests.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
  induction k with
  | zero =>
    intro at' hk hle
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    refine ⟨8#usize, { run := ?_, ge := by scalar_tac, idx_le := by scalar_tac,
                        found := fun h => by scalar_tac,
                        before := fun j h1 h2 => by scalar_tac }⟩
    rw [nd.dest_place_in_loop.eq_1, hlen8, ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  | succ k ih =>
    intro at' hk hle
    have hloop : nd.dest_place_in_loop n.dests.to_slice dst at' = _ := nd.dest_place_in_loop.eq_1 ..
    rw [hlen8] at hloop
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop
    have hat8 : at'.val < n.dests.val.length := by rw [dests_len_8]; omega
    obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec n.dests.to_slice at' (by simp [Slice.length, Array.val_to_slice]; omega))
    rw [hd, Std.bind_ok] at hloop
    have hget : n.dests.val[at'.val]? = some d := by
      rw [List.getElem?_eq_getElem hat8]; simp only [Array.val_to_slice] at hdv; rw [hdv]
    by_cases heq : d.destination = dst
    · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hloop
      exact ⟨at', { run := hloop.trans rfl, ge := le_refl _, idx_le := hle,
                    found := fun _ => ⟨d, hget, heq⟩, before := fun j h1 h2 => by omega }⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)] at hloop
      obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
      rw [hat1, Std.bind_ok] at hloop
      obtain ⟨idx, hpost⟩ := ih at1 (by scalar_tac) (by scalar_tac)
      have h1 := hpost.ge
      have h4 := hpost.before
      refine ⟨idx, { run := hloop.trans hpost.run, ge := by omega, idx_le := hpost.idx_le,
                     found := hpost.found, before := fun j hj1 hj2 d' hd' => ?_ }⟩
      by_cases hj : j = at'.val
      · subst hj; rw [hget] at hd'; cases hd'; exact heq
      · exact h4 j (by scalar_tac) hj2 d' hd'

/-- What `dest_place_spec` gives about `idx`. -/
structure DestPlaceSpecPost (n : lm.NdState) (dst : U128) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.dest_place lm.mem n dst = ok idx
  idx_le : idx.val ≤ 8
  found : (idx.val < 8 → ∃ d, n.dests.val[idx.val]? = some d ∧ d.destination = dst)
  before : (∀ j < idx.val, ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst)

theorem dest_place_spec (n : lm.NdState) (dst : U128) :
    ∃ idx, DestPlaceSpecPost n dst idx := by
  obtain ⟨idx, hpost⟩ := dest_place_loop_spec n dst 8 0#usize (by decide) (by decide)
  have hne := hpost.before
  refine ⟨idx, { run := ?_, idx_le := hpost.idx_le, found := hpost.found,
                 before := fun j hj => hne j (Nat.zero_le _) hj }⟩
  unfold nd.Nd.dest_place nd.dest_place_in
  simp only [link_places, Std.bind_ok]
  exact hpost.run

/-- Updating slot `i` in a unique-keyed table (`cache`, `routers`, `dests`) updates `List.find?`
pointwise on `ip6Of (key x)`. -/
theorem find?_set_key {α : Type} (key : α → U128) (l : List α) (i : Nat) (v : α)
    (hi : i < l.length)
    (hnodup : ∀ a b, a < l.length → b < l.length → a ≠ b →
      ∀ x y, l[a]? = some x → l[b]? = some y → key x ≠ 0#u128 → key y ≠ 0#u128 → key x ≠ key y)
    (hother : key v ≠ 0#u128 → ∀ j < l.length, j ≠ i → ∀ x, l[j]? = some x → key x ≠ key v)
    (a : _root_.Link.Nd.Ip6) :
    (l.set i v).find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) =
      if key v ≠ 0#u128 ∧ ip6Of (key v) = a then some v
      else if key (l[i]'hi) ≠ 0#u128 ∧ ip6Of (key (l[i]'hi)) = a then none
      else l.find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) := by
  have hp_iff : ∀ x, ((key x != 0#u128 && decide (ip6Of (key x) = a)) = true) ↔
      (key x ≠ 0#u128 ∧ ip6Of (key x) = a) := fun x => by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hplen : (l.set i v).length = l.length := List.length_set
  by_cases hv : key v ≠ 0#u128 ∧ ip6Of (key v) = a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)]
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨(hp_iff v).mpr hv, i, by rw [hplen]; exact hi, by simp, fun j hj => ?_⟩
    have hjl : j < l.length := by omega
    rw [List.getElem_set_ne (by omega : i ≠ j), Bool.not_eq_true', Bool.eq_false_iff]
    intro htrue
    obtain ⟨_, heq⟩ := (hp_iff _).mp htrue
    have hne := hother hv.1 j hjl (by omega) _ (List.getElem?_eq_getElem hjl)
    exact hne (ip6Of_inj (heq.trans hv.2.symm))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)]
    by_cases hold : key (l[i]'hi) ≠ 0#u128 ∧ ip6Of (key (l[i]'hi)) = a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hold)]
      rw [List.find?_eq_none]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      have hjl : j < l.length := by rwa [hplen] at hj
      intro htrue
      by_cases hij : j = i
      · subst hij
        rw [List.getElem_set_self] at htrue
        exact hv ((hp_iff v).mp htrue)
      · rw [List.getElem_set_ne (Ne.symm hij)] at htrue
        obtain ⟨hnz, heq⟩ := (hp_iff _).mp htrue
        have hkeq := ip6Of_inj (heq.trans hold.2.symm)
        exact hnodup j i hjl hi hij _ _ (List.getElem?_eq_getElem hjl) (List.getElem?_eq_getElem hi) hnz hold.1 hkeq
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hold)]
      cases hf : l.find? (fun x => key x != 0#u128 && decide (ip6Of (key x) = a)) with
      | none =>
        rw [List.find?_eq_none] at hf ⊢
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        have hjl : j < l.length := by rwa [hplen] at hj
        by_cases hij : j = i
        · subst hij
          rw [List.getElem_set_self]
          exact fun htrue => hv ((hp_iff v).mp htrue)
        · rw [List.getElem_set_ne (Ne.symm hij)]
          exact hf _ (List.getElem_mem hjl)
      | some w =>
        rw [List.find?_eq_some_iff_getElem] at hf ⊢
        obtain ⟨hpw, k, hk, rfl, hmin⟩ := hf
        have hki : k ≠ i := by intro h; subst h; exact hold ((hp_iff _).mp hpw)
        refine ⟨hpw, k, by rw [hplen]; exact hk, by rw [List.getElem_set_ne (Ne.symm hki)], fun j hj => ?_⟩
        have hjl : j < l.length := by omega
        by_cases hij : j = i
        · subst hij
          rw [List.getElem_set_self, Bool.not_eq_true', Bool.eq_false_iff]
          exact fun htrue => hv ((hp_iff v).mp htrue)
        · rw [List.getElem_set_ne (Ne.symm hij)]
          exact hmin j hj

theorem set_dest_pure (n : lm.NdState) (dst hop : U128) (hnext : n.dest_next.val < 8)
    (hdst_nz : dst ≠ 0#u128)
    (hnodup : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ d1 d2, n.dests.val[i]? = some d1 → n.dests.val[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination) :
    ∃ (n' : lm.NdState) (at2 : Usize), SetDestPurePost n dst hop n' at2 := by
  have hcap8 : n.dests.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
  have hcap_nz : ¬ (8#usize = 0#usize) := by decide
  obtain ⟨at0, hp0⟩ := dest_place_spec n dst
  have hat0_lt := hp0.found
  have hat0_ne := hp0.before
  have hat0_le := hp0.idx_le
  by_cases hfound : at0 = 8#usize
  · have hat0_8 : at0.val = 8 := by rw [hfound]; rfl
    obtain ⟨at1, hp1⟩ := dest_place_spec n 0#u128
    have hat1_lt := hp1.found
    have hat1_ne := hp1.before
    have hat1_le := hp1.idx_le
    by_cases hemp : at1 = 8#usize
    · have hat1_8 : at1.val = 8 := by rw [hemp]; rfl
      obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := n.dest_next) (y := 1#usize) (by scalar_tac))
      obtain ⟨i2, hi2, hi2v⟩ := LinkStationSend.ok_of_spec
        (Usize.rem_spec (x := i1) (y := 8#usize) (by decide))
      obtain ⟨sl', hsl', hsl'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec n.dests.to_slice n.dest_next { destination := dst, hop := hop }
          (by simp [Slice.length, Array.val_to_slice]; omega))
      let arr' : Std.Array nd.Dest6 8#usize := arrayMutBack n.dests sl'
      have harr'v : arr'.val = n.dests.val.set n.dest_next.val { destination := dst, hop := hop } := by
        have hb : sl'.val = n.dests.val.set n.dest_next.val { destination := dst, hop := hop } := by
          rw [hsl'v, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val n.dests sl' (by rw [hb, List.length_set, dests_len_8]; rfl)).trans hb
      refine ⟨{ n with dests := arr', dest_next := i2 }, n.dest_next,
        { run := ?_, at_lt := hnext, frame := rfl, next_lt := ?_, dests_set := harr'v, others_ne := ?_, case := ?_ }⟩
      · unfold nd.Nd.set_dest
        rw [mem_dests_ref, Std.bind_ok]
        dsimp only
        rw [hcap8, ite_eq_right_of_eq_false _ _ (eq_false hdst_nz),
          ite_eq_right_of_eq_false _ _ (eq_false hcap_nz), hp0.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hfound), hp1.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hemp), hi1, Std.bind_ok, hi2, Std.bind_ok]
        simp only [Std.bind_ok, Std.uncurry_apply_pair, link_places, hsl']
        rfl
      · dsimp only
        have hmod : i2.val = i1.val % 8 := by simpa using hi2v
        omega
      · intro j hj _ d hd; exact hat0_ne j (by omega) d hd
      · right
        have hlt : n.dest_next.val < n.dests.val.length := by rw [dests_len_8]; omega
        let d := n.dests.val[n.dest_next.val]'hlt
        have hget : n.dests.val[n.dest_next.val]? = some d := List.getElem?_eq_getElem hlt
        exact ⟨d, hget, hat1_ne n.dest_next.val (by omega) d hget, hat0_ne n.dest_next.val (by omega) d hget⟩
    · have hat1_lt8 : at1.val < 8 := by
        have : at1.val ≠ 8 := fun e => hemp (UScalar.eq_of_val_eq e)
        omega
      obtain ⟨sl', hsl', hsl'v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec n.dests.to_slice at1 { destination := dst, hop := hop }
          (by simp [Slice.length, Array.val_to_slice]; omega))
      let arr' : Std.Array nd.Dest6 8#usize := arrayMutBack n.dests sl'
      have harr'v : arr'.val = n.dests.val.set at1.val { destination := dst, hop := hop } := by
        have hb : sl'.val = n.dests.val.set at1.val { destination := dst, hop := hop } := by
          rw [hsl'v, slice_set_val, Array.val_to_slice]
        exact (arrayMutBack_val n.dests sl' (by rw [hb, List.length_set, dests_len_8]; rfl)).trans hb
      refine ⟨{ n with dests := arr' }, at1,
        { run := ?_, at_lt := hat1_lt8, frame := rfl, next_lt := hnext,
          dests_set := harr'v, others_ne := ?_, case := ?_ }⟩
      · unfold nd.Nd.set_dest
        rw [mem_dests_ref, Std.bind_ok]
        dsimp only
        rw [hcap8, ite_eq_right_of_eq_false _ _ (eq_false hdst_nz),
          ite_eq_right_of_eq_false _ _ (eq_false hcap_nz), hp0.run, Std.bind_ok,
          ite_eq_left_of_eq_true _ _ (eq_true hfound), hp1.run, Std.bind_ok,
          ite_eq_right_of_eq_false _ _ (eq_false hemp)]
        simp only [Std.bind_ok, Std.uncurry_apply_pair, link_places, hsl']
        rfl
      · intro j hj _ d hd; exact hat0_ne j (by omega) d hd
      · left; obtain ⟨d, hd, hdz⟩ := hat1_lt hat1_lt8; exact ⟨d, hd, Or.inr hdz⟩
  · have hat0_lt8 : at0.val < 8 := by
      have : at0.val ≠ 8 := fun e => hfound (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨sl', hsl', hsl'v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec n.dests.to_slice at0 { destination := dst, hop := hop }
        (by simp [Slice.length, Array.val_to_slice]; omega))
    let arr' : Std.Array nd.Dest6 8#usize := arrayMutBack n.dests sl'
    have harr'v : arr'.val = n.dests.val.set at0.val { destination := dst, hop := hop } := by
      have hb : sl'.val = n.dests.val.set at0.val { destination := dst, hop := hop } := by
        rw [hsl'v, slice_set_val, Array.val_to_slice]
      exact (arrayMutBack_val n.dests sl' (by rw [hb, List.length_set, dests_len_8]; rfl)).trans hb
    obtain ⟨d0, hd0, hd0_eq⟩ := hat0_lt hat0_lt8
    refine ⟨{ n with dests := arr' }, at0,
      { run := ?_, at_lt := hat0_lt8, frame := rfl, next_lt := hnext,
        dests_set := harr'v, others_ne := ?_, case := ?_ }⟩
    · unfold nd.Nd.set_dest
      rw [mem_dests_ref, Std.bind_ok]
      dsimp only
      rw [hcap8, ite_eq_right_of_eq_false _ _ (eq_false hdst_nz),
        ite_eq_right_of_eq_false _ _ (eq_false hcap_nz), hp0.run, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hfound), Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hfound)]
      simp only [Std.bind_ok, Std.uncurry_apply_pair, link_places, hsl']
      rfl
    · intro j hj hjne d hd heq
      exact hnodup j at0.val hj hat0_lt8 hjne d d0 hd hd0 (heq ▸ hdst_nz) (hd0_eq ▸ hdst_nz) (heq.trans hd0_eq.symm)
    · exact Or.inl ⟨d0, hd0, Or.inl hd0_eq⟩

/-- What `set_dest_spec` gives about `nd'`, `es`, `q1`. -/
structure SetDestSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (dst : U128) (hop : U128) (nd' : lm.NdState) (es : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State) : Prop where
  run : nd.Nd.set_dest lm.mem s.nd dst hop = ok nd'
  frame : nd' = { s.nd with dests := nd'.dests, dest_next := nd'.dest_next }
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1
  silent : (∀ e ∈ es, SilentAt c s.now.val e)
  q1_frame : q1 = { q with nd := { q.nd with dest := q1.nd.dest } }
  inv : StateInv c { s with nd := nd' }
      { q1 with nd := { q1.nd with dest := q1.nd.dest.sent (ip6Of dst) (ip6Of hop) } }

theorem set_dest_spec {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (dst hop : U128)
    (hdst_nz : dst ≠ 0#u128) (hdst_nm : dst.val / 2 ^ 120 ≠ 0xff)
    (hhop_nz : hop ≠ 0#u128) (hhop_nm : hop.val / 2 ^ 120 ≠ 0xff) :
    ∃ nd' es q1, SetDestSpecPost c s q dst hop nd' es q1 := by
  obtain ⟨nd', at2, set_dest_pure_post⟩ :=
    set_dest_pure s.nd dst hop inv.dest_next_lt hdst_nz inv.dests_nodup
  have hset := set_dest_pure_post.run
  have hat2 := set_dest_pure_post.at_lt
  have hnd'_eq := set_dest_pure_post.frame
  have hnext' := set_dest_pure_post.next_lt
  have hdests' := set_dest_pure_post.dests_set
  have hother := set_dest_pure_post.others_ne
  have hcase := set_dest_pure_post.case
  have hlen8 : s.nd.dests.val.length = 8 := dests_len_8 s.nd
  have hat2_len : at2.val < s.nd.dests.val.length := by rw [hlen8]; exact hat2
  have hnodup' : ∀ i j, i < 8 → j < 8 → i ≠ j →
      ∀ d1 d2, nd'.dests.val[i]? = some d1 → nd'.dests.val[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination := by
    intro i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
    rw [hdests'] at hd1 hd2
    by_cases hi2 : i = at2.val
    · subst hi2
      rw [List.getElem?_set_self hat2_len] at hd1; cases hd1
      rw [List.getElem?_set_ne hij] at hd2
      exact Ne.symm (hother j hj (Ne.symm hij) d2 hd2)
    · rw [List.getElem?_set_ne (Ne.symm hi2)] at hd1
      by_cases hj2 : j = at2.val
      · subst hj2
        rw [List.getElem?_set_self hat2_len] at hd2; cases hd2
        exact hother i hi hi2 d1 hd1
      · rw [List.getElem?_set_ne (Ne.symm hj2)] at hd2
        exact inv.dests_nodup i j hi hj hij d1 d2 hd1 hd2 h1nz h2nz
  have hnonmcast' : ∀ d ∈ nd'.dests.val, d.destination ≠ 0#u128 →
      d.destination.val / 2 ^ 120 ≠ 0xff ∧ d.hop ≠ 0#u128 ∧ d.hop.val / 2 ^ 120 ≠ 0xff := by
    intro d hd hnz
    rw [hdests'] at hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    have hj8 : j < s.nd.dests.val.length := by simpa using hj
    by_cases hja : j = at2.val
    · subst hja; rw [List.getElem_set_self]; exact ⟨hdst_nm, hhop_nz, hhop_nm⟩
    · rw [List.getElem_set_ne (Ne.symm hja)]
      exact inv.dests_nonmcast _ (List.getElem_mem hj8) (by simpa [List.getElem_set_ne (Ne.symm hja)] using hnz)
  have hfind := fun a => find?_set_key nd.Dest6.destination s.nd.dests.val at2.val
    { destination := dst, hop := hop } hat2_len
    (fun i j hi hj hij x y hx hy h1 h2 => inv.dests_nodup i j (by omega) (by omega) hij x y hx hy h1 h2)
    (fun _ j hj hij x hx => hother j (by omega) hij x hx) a
  have hfields_eq : ∀ q' : _root_.Link.Calls.State,
      q' = { q with nd := { q.nd with dest := q'.nd.dest } } →
      (∀ a, q'.nd.dest a =
        (nd'.dests.val.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map
          (fun d => ip6Of d.hop)) →
      StateInv c { s with nd := nd' } q' := by
    intro q' hq' hdeq
    rw [hq']
    exact
      (LinkStateFrame.inv_frame inv [.ndGeneration, .ndDests, .ndDestNext] [.ndDest]
        (by frame_same [hnd'_eq])
        (by frame_same)
        (by
          state_frame_rest
          case destsNodup =>
            exact hnodup'
          case destsNonmcast =>
            exact hnonmcast'
          case destNextLt =>
            exact hnext'
          case destsEq =>
            exact hdeq))
  rcases hcase with ⟨d, hd, hcase1⟩ | ⟨d, hd, hdnz, hdne⟩
  · -- No eviction: 0 steps
    refine ⟨nd', [], q, { run := hset,
                          frame := hnd'_eq,
                          runs := .nil rfl,
                          silent := by simp,
                          q1_frame := rfl,
                          inv := ?_ }⟩
    apply hfields_eq _ rfl
    intro a
    simp only [_root_.Link.Nd.Host.DestinationCache.sent, hdests', hfind a]
    have hd_el : s.nd.dests.val[at2.val]'hat2_len = d := by
      have h := List.getElem?_eq_getElem hat2_len; rw [hd] at h; exact Option.some.inj h.symm
    rw [hd_el]
    by_cases ha : a = ip6Of dst
    · subst ha; simp [hdst_nz]
    · have hne' : ip6Of dst ≠ a := fun e => ha e.symm
      simp only [ha, ↓reduceIte, hne', and_false]
      rcases hcase1 with heq | hz
      · simp [heq, hne', inv.dests_eq]
      · simp [hz, inv.dests_eq]
  · -- Evicting `d.destination ≠ 0` via `.collectDest (ip6Of d.destination)`
    let q1 : _root_.Link.Calls.State :=
      { q with nd := { q.nd with dest := q.nd.dest.collect (ip6Of d.destination) } }
    have hstep : _root_.Link.Calls.Step c q (.collectDest (ip6Of d.destination)) q1 := rfl
    refine ⟨nd', [.collectDest (ip6Of d.destination)], q1, { run := hset,
                                                             frame := hnd'_eq,
                                                             runs := runs_single_step hstep,
                                                             silent := fun e he => by simp at he; subst he; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩,
                                                             q1_frame := rfl,
                                                             inv := ?_ }⟩
    apply hfields_eq _ rfl
    intro a
    simp only [q1, _root_.Link.Nd.Host.DestinationCache.sent, _root_.Link.Nd.Host.DestinationCache.collect,
      hdests', hfind a]
    have hd_el : s.nd.dests.val[at2.val]'hat2_len = d := by
      have h := List.getElem?_eq_getElem hat2_len; rw [hd] at h; exact Option.some.inj h.symm
    rw [hd_el]
    by_cases ha : a = ip6Of dst
    · subst ha; simp [hdst_nz]
    · have hne' : ip6Of dst ≠ a := fun e => ha e.symm
      simp only [ha, ↓reduceIte, hne', and_false]
      by_cases had : a = ip6Of d.destination
      · subst had; simp [hdnz]
      · have hned : ip6Of d.destination ≠ a := fun e => had e.symm
        simp [had, hned, inv.dests_eq]

theorem drop_router_loop_spec (router : U128) :
    ∀ (k : Nat) (s : Slice nd.Dest6) (at' : Usize),
      s.val.length = 8 → 8 - at'.val = k → at'.val ≤ 8 →
      ∃ s', nd.Nd.drop_router_loop router at' s = ok s' ∧
        s'.val.length = 8 ∧
        (∀ j < 8, s'.val[j]? =
          if at'.val ≤ j then (s.val[j]?).map (fun d => if d.hop = router then nd.NO_DEST6 else d)
          else s.val[j]?) := by
  intro k
  induction k with
  | zero =>
    intro s at' hlen hk hle
    have hslen : s.len = 8#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hlen]
    rw [nd.Nd.drop_router_loop.eq_1, hslen]
    have hnot : ¬ (at' < 8#usize) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    exact ⟨s, rfl, hlen, fun j hj => by
      have hge : ¬ (at'.val ≤ j) := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]⟩
  | succ k ih =>
    intro s at' hlen hk hle
    have hslen : s.len = 8#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len, hlen]
    rw [nd.Nd.drop_router_loop.eq_1, hslen]
    have hlt : at' < 8#usize := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have hat8 : at'.val < s.val.length := by rw [hlen]; omega
    obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s at' (by simp [Slice.length, hlen]; omega))
    rw [hd, Std.bind_ok]
    have hget : s.val[at'.val]? = some d := by rw [List.getElem?_eq_getElem hat8, hdv]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hat1e : at1.val = at'.val + 1 := by scalar_tac
    by_cases hhop : d.hop = router
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hhop)]
      obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
        (Slice.update_spec s at' nd.NO_DEST6 (by simp [Slice.length, hlen]; omega))
      rw [hsl1, Std.bind_ok, hat1, Std.bind_ok]
      have hsl1_val : sl1.val = s.val.set at'.val nd.NO_DEST6 := by
        rw [hsl1v, slice_set_val]
      have hsl1_len : sl1.val.length = 8 := by rw [hsl1_val, List.length_set, hlen]
      obtain ⟨s', hs', hs'len, hgets⟩ := ih sl1 at1 hsl1_len (by omega) (by omega)
      refine ⟨s', hs', hs'len, fun j hj => ?_⟩
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)),
            hsl1_val, List.getElem?_set_self hat8, hget]
        simp [hhop]
      · have hne : at'.val ≠ j := Ne.symm hjeq
        have hsl1_j : sl1.val[j]? = s.val[j]? := by
          rw [hsl1_val, List.getElem?_set_ne hne]
        by_cases hjgt : at'.val ≤ j
        · have hjgt1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjgt1), ite_eq_left_of_eq_true _ _ (eq_true hjgt), hsl1_j]
        · have hnot1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_right_of_eq_false _ _ (eq_false hjgt), hsl1_j]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hhop), hat1, Std.bind_ok]
      obtain ⟨s', hs', hs'len, hgets⟩ := ih s at1 hlen (by omega) (by omega)
      refine ⟨s', hs', hs'len, fun j hj => ?_⟩
      rw [hgets j hj]
      by_cases hjeq : j = at'.val
      · subst hjeq
        have hnot1 : ¬ (at1.val ≤ at'.val) := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_left_of_eq_true _ _ (eq_true (le_refl _)), hget]
        simp [hhop]
      · by_cases hjgt : at'.val ≤ j
        · have hjgt1 : at1.val ≤ j := by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjgt1), ite_eq_left_of_eq_true _ _ (eq_true hjgt)]
        · have hnot1 : ¬ (at1.val ≤ j) := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot1), ite_eq_right_of_eq_false _ _ (eq_false hjgt)]

/-- What `drop_router_spec` gives about `n'`. -/
structure DropRouterSpecPost (n : lm.NdState) (router : U128) (n' : lm.NdState) : Prop where
  run : nd.Nd.drop_router lm.mem n router = ok n'
  frame : n' = { n with dests := n'.dests }
  zero_eq : (router = 0#u128 → n' = n)
  dests_map : (router ≠ 0#u128 →
      n'.dests.val = n.dests.val.map (fun d => if d.hop = router then nd.NO_DEST6 else d))

theorem drop_router_spec (n : lm.NdState) (router : U128) :
    ∃ n', DropRouterSpecPost n router n' := by
  by_cases hz : router = 0#u128
  · refine ⟨n, { run := ?_, frame := rfl, zero_eq := fun _ => rfl, dests_map := fun h => absurd hz h }⟩
    exact (LinkEffect.drop_router_effect lm.mem _ _ _).mpr (.none hz)
  · obtain ⟨s', hs', hs'len, hgets⟩ :=
      drop_router_loop_spec router 8 n.dests.to_slice 0#usize
        (by simp [Array.val_to_slice]) (by decide) (by decide)
    let n' : lm.NdState := { n with dests := arrayMutBack n.dests s' }
    refine ⟨n', { run := ?_, frame := rfl, zero_eq := fun h => absurd h hz, dests_map := fun _ => ?_ }⟩
    · exact (LinkEffect.drop_router_effect lm.mem _ _ _).mpr (.cleared hz (array_as_mut_eq _) hs')
    · have hback : (arrayMutBack n.dests s').val = s'.val :=
        arrayMutBack_val n.dests s' (by rw [hs'len]; rfl)
      apply List.ext_getElem?
      intro j
      change (arrayMutBack n.dests s').val[j]? = _
      rw [hback]
      by_cases hj : j < 8
      · have h1 := hgets j hj
        have hz0 : (0#usize).val ≤ j := Nat.zero_le _
        rw [ite_eq_left_of_eq_true _ _ (eq_true hz0), Array.val_to_slice] at h1
        rw [h1, List.getElem?_map]
      · rw [List.getElem?_eq_none (by omega),
            List.getElem?_eq_none (by rw [List.length_map, dests_len_8]; omega)]

theorem dests_find?_drop_router (dests : List nd.Dest6) (router : U128)
    (hnodup : ∀ i j, i < dests.length → j < dests.length → i ≠ j →
      ∀ d1 d2, dests[i]? = some d1 → dests[j]? = some d2 →
        d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination)
    (a : _root_.Link.Nd.Ip6) :
    ((dests.map (fun d => if d.hop = router then nd.NO_DEST6 else d)).find?
        (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a))).map (fun d => ip6Of d.hop) =
      _root_.Link.Nd.Host.DestinationCache.dropRouter
        (fun x => (dests.find? (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = x))).map
          (fun d => ip6Of d.hop))
        (ip6Of router) a := by
  have hnodest : nd.NO_DEST6.destination = 0#u128 := by simp [LinkEffect.no_dest6_eq]
  unfold _root_.Link.Nd.Host.DestinationCache.dropRouter
  induction dests with
  | nil => simp
  | cons d ds ih =>
    have hnodup_ds : ∀ i j, i < ds.length → j < ds.length → i ≠ j →
        ∀ d1 d2, ds[i]? = some d1 → ds[j]? = some d2 →
          d1.destination ≠ 0#u128 → d2.destination ≠ 0#u128 → d1.destination ≠ d2.destination :=
      fun i j hi hj hij d1 d2 h1 h2 =>
        hnodup (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega) d1 d2 h1 h2
    simp only [List.map_cons, List.find?_cons]
    by_cases hmatch : (d.destination != 0#u128 && decide (ip6Of d.destination = a)) = true
    · by_cases hhr : d.hop = router
      · have hnone : (ds.map (fun d => if d.hop = router then nd.NO_DEST6 else d)).find?
            (fun d => d.destination != 0#u128 && decide (ip6Of d.destination = a)) = none := by
          rw [List.find?_eq_none]
          intro x hx
          obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hx
          by_cases h' : d'.hop = router
          · simp [h', hnodest]
          · simp only [h', ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
            intro hnz' heq'
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hmatch
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd'
            exact hnodup 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega)
              d _ rfl (List.getElem?_eq_getElem hj) hmatch.1 hnz' (ip6Of_inj (hmatch.2.trans heq'.symm))
        simp [hhr, hnodest, hmatch, hnone]
      · have hne : ip6Of d.hop ≠ ip6Of router := fun e => hhr (ip6Of_inj e)
        simp [hhr, hmatch, hne]
    · have hmatch_f : (d.destination != 0#u128 && decide (ip6Of d.destination = a)) = false :=
        Bool.eq_false_iff.mpr hmatch
      by_cases hhr : d.hop = router
      · simp only [hhr, ↓reduceIte, hnodest, bne_self_eq_false, Bool.false_and, hmatch_f]
        exact ih hnodup_ds
      · simp only [hhr, ↓reduceIte, hmatch_f]
        exact ih hnodup_ds

end LinkLayerNdCore
