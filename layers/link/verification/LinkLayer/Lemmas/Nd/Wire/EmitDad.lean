import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

This file: `setTest_own_at`, `emit_dad_spec`, `test_of_own_at`, `own_read_set_deadline`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdWire

/-! ### `emit_dad`, `emit_ns`, `emit_rs`, `write_nd_ready` -/

theorem setTest_own_at {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize) (o : nd.Own) (hidx : idx.val < s.nd.own_len.val)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative)
    (sent' : U32) (deadline' last' : U64) (refused' : When) :
    let o' : nd.Own :=
      { o with dad := { o.dad with sent := sent' }, deadline := deadline', last := last', refused := refused' }
    let own' : List nd.Own := s.nd.own.val.set idx.val o'
    (q.nd.setTest (ip6Of o.address) ⟨sent'.val, o.dad.received.val⟩).own =
      (own'.take s.nd.own_len.val).filterMap fun x =>
        match x.state with
        | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none := by
  intro o' own'
  simp only [_root_.Link.Calls.NdState.setTest, inv.own_eq]
  have htake_set : own'.take s.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set idx.val o' := by
    simp only [own', List.take_set]
  rw [htake_set]
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlen_take : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hlen4]; have := inv.own_len_le; omega
  have hget_take : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by omega) = o := by
    rw [List.getElem_take]
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by have := inv.own_len_le; omega)
    rw [ho] at h1; exact (Option.some.inj h1).symm
  have hsplit := List.take_append_drop idx.val (s.nd.own.val.take s.nd.own_len.val)
  have hdrop : (s.nd.own.val.take s.nd.own_len.val).drop idx.val =
      o :: (s.nd.own.val.take s.nd.own_len.val).drop (idx.val + 1) := by
    rw [List.drop_eq_getElem_cons (by omega), hget_take]
  let l1 := (s.nd.own.val.take s.nd.own_len.val).take idx.val
  let l2 := (s.nd.own.val.take s.nd.own_len.val).drop (idx.val + 1)
  have hlist : s.nd.own.val.take s.nd.own_len.val = l1 ++ o :: l2 := by
    dsimp only [l1, l2]; rw [← hdrop, hsplit]
  have hl1_len : l1.length = idx.val := by dsimp only [l1]; rw [List.length_take, hlen_take]; omega
  have hset_list : (s.nd.own.val.take s.nd.own_len.val).set idx.val o' = l1 ++ o' :: l2 := by
    rw [hlist, ← hl1_len, list_set_append_eq]
  have hnodup := inv.own_nodup
  rw [hlist, List.map_append, List.map_cons, List.nodup_append] at hnodup
  have hne_l1 : ∀ x ∈ l1, x.address ≠ o.address := fun x hx heq =>
    hnodup.2.2 x.address (List.mem_map_of_mem hx) o.address (List.mem_cons_self ..) heq
  have hne_l2 : ∀ x ∈ l2, x.address ≠ o.address := fun x hx heq =>
    (List.nodup_cons.mp hnodup.2.1).1 (by rw [← heq]; exact List.mem_map_of_mem hx)
  let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  let g : _root_.Link.Nd.Host.OwnAddress → _root_.Link.Nd.Host.OwnAddress := fun x =>
    if x.address = ip6Of o.address then
      match x.status with
      | .tentative _ => { x with status := .tentative ⟨sent'.val, o.dad.received.val⟩ }
      | .assigned _ => x
    else x
  have hmap_id : ∀ (l : List nd.Own), (∀ x ∈ l, x.address ≠ o.address) →
      (l.filterMap f).map g = l.filterMap f := by
    have haux : ∀ (xs : List _root_.Link.Nd.Host.OwnAddress), (∀ y ∈ xs, g y = y) → xs.map g = xs := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a ys ih =>
        simp only [List.map_cons, hxs a (List.mem_cons_self ..),
          ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))]
    intro l hl
    apply haux
    intro y hy
    rw [List.mem_filterMap] at hy
    obtain ⟨x, hx, hfx⟩ := hy
    have hne : ip6Of x.address ≠ ip6Of o.address := fun e => hl x hx (ip6Of_inj e)
    cases hxs : x.state <;> simp only [f, hxs, Option.some.injEq, reduceCtorEq] at hfx <;>
      (subst hfx; simp [g, hne])
  change ((s.nd.own.val.take s.nd.own_len.val).filterMap f).map g =
    ((s.nd.own.val.take s.nd.own_len.val).set idx.val o').filterMap f
  rw [hset_list, hlist, List.filterMap_append, List.filterMap_append, List.map_append,
      hmap_id l1 hne_l1, List.filterMap_cons, List.filterMap_cons]
  dsimp only [f, o']
  rw [hst]
  rw [List.map_cons, hmap_id l2 hne_l2]
  simp only [g, ↓reduceIte]
  rfl

/-- What `emit_dad_spec` gives about `s'`, `out'`, `opts`, `ip`, `icmp`, `r`, `q'`. -/
structure EmitDadSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (idx : Usize) (out : Slice U8) (o : nd.Own) (s' : ArrayLink) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.emit_dad Mem s s.now idx out = ok (s', out')
  out_len : out'.val.length = 78
  step : _root_.Link.Calls.Step c q
      (.dadNs s.now.val (ip6Of o.address) opts ip icmp r (out'.val.map _root_.Link.ofWire)) q'
  inv : StateInv c s' q'

theorem emit_dad_spec
    {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize) (out : Slice U8)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o)
    (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hrefused : dadRefusedPassed s.nd.retrans_ms s.now o)
    (hlen : out.val.length = 78) :
    ∃ s' out' opts ip icmp r q', EmitDadSpecPost c s q idx out o s' out' opts ip icmp r q' := by
  have hsent0 : o.dad.sent.val = 0 := by have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hidx4 : idx.val < 4 := by have := inv.own_len_le; omega
  have hnonzero := inv.own_nonzero idx.val hidx o ho
  have hdad_inv := inv.own_dad_inv idx.val hidx o ho hst
  have hdad0 := hdad_inv.2.2.2.1 hsent0
  -- Build the ND message
  obtain ⟨group, solicited_node_post⟩ := solicited_node_spec o.address
  have hgroup := solicited_node_post.run
  have hgroup_ip6 := solicited_node_post.ip6_eq
  obtain ⟨macArr, hmacArr, hmacArr_eq⟩ := group_link_spec group
  let msg : ndwire.NdOut :=
    { header := .NeighborSolicitation o.address,
      source := 0#u128,
      destination := group,
      «to» := macArr,
      option := .Nothing,
      anycast_at := .Never,
      target_link := .Known }
  -- Prove `q.nd.test (ip6Of o.address) = some ⟨0, o.dad.received.val⟩`
  have htest_o : q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, o.dad.received.val⟩ := by
    have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4]; have := inv.own_len_le; omega
    have hget : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by omega) = o := by
      rw [List.getElem_take]
      have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
      rw [ho] at h1; exact (Option.some.inj h1).symm
    let l1 := (s.nd.own.val.take s.nd.own_len.val).take idx.val
    let l2 := (s.nd.own.val.take s.nd.own_len.val).drop (idx.val + 1)
    have hlist : s.nd.own.val.take s.nd.own_len.val = l1 ++ o :: l2 := by
      dsimp only [l1, l2]
      rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
    have hnodup := inv.own_nodup
    rw [hlist, List.map_append, List.map_cons, List.nodup_append] at hnodup
    have hne_l1 : ∀ x ∈ l1, x.address ≠ o.address := fun x hx heq =>
      hnodup.2.2 x.address (List.mem_map_of_mem hx) o.address (List.mem_cons_self ..) heq
    simp only [_root_.Link.Calls.NdState.test, inv.own_eq, hlist, List.filterMap_append,
      List.filterMap_cons, hst]
    rw [List.findSome?_append]
    let fOwn : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none
    have hnone1 : (l1.filterMap fOwn).findSome? (fun (x : _root_.Link.Nd.Host.OwnAddress) =>
          if x.address = ip6Of o.address then match x.status with | .tentative d => some d | .assigned _ => none else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro y hy
      rw [List.mem_filterMap] at hy
      obtain ⟨x, hx, hfx⟩ := hy
      have hne : ip6Of x.address ≠ ip6Of o.address := fun e => hne_l1 x hx (ip6Of_inj e)
      cases hxs : x.state <;> simp only [fOwn, hxs, Option.some.injEq, reduceCtorEq] at hfx <;>
        (subst hfx; simp [hne])
    change ((l1.filterMap fOwn).findSome? (fun (x : _root_.Link.Nd.Host.OwnAddress) =>
      if x.address = ip6Of o.address then match x.status with | .tentative d => some d | .assigned _ => none else none)).or _ = _
    rw [hnone1]; simp
  -- Write Ethernet + IPv6 + DAD NS via `ndwire_write_eth_parts`
  have hdst_sn : ip6Of group = _root_.Link.Nd.solicitedNode (ip6Of o.address) := hgroup_ip6
  have hdst_is_sn : _root_.Link.Nd.isSolicitedNode (ip6Of group) = true := by
    rw [hdst_sn]
    unfold _root_.Link.Nd.isSolicitedNode _root_.Link.Nd.solicitedNode
    simp only [beq_iff_eq]
    apply Vector.ext
    intro j hj
    by_cases h13 : j < 13
    · simp [h13]
    · interval_cases j <;> simp
  have hdst_mcast : _root_.Link.Nd.isMulticast (ip6Of group) = true := by
    rw [hdst_sn]; unfold _root_.Link.Nd.isMulticast _root_.Link.Nd.solicitedNode; simp
  have hdst_nu : _root_.Link.Nd.isUnspecified (ip6Of group) = false := by
    cases hu : _root_.Link.Nd.isUnspecified (ip6Of group)
    · rfl
    · exfalso
      have heq : ip6Of group = _root_.Link.Nd.unspecified := (isUnspecified_eq_iff _).mp hu
      rw [heq] at hdst_mcast; revert hdst_mcast; decide
  have hdst_nl : _root_.Link.Nd.isLoopback (ip6Of group) = false := by
    cases hl : _root_.Link.Nd.isLoopback (ip6Of group)
    · rfl
    · exfalso
      have heq : ip6Of group = _root_.Link.Nd.loopback := beq_iff_eq.mp hl
      rw [heq] at hdst_mcast; revert hdst_mcast; decide
  have hdad_in_prog : (q.nd.sender c).dadInProgress (ip6Of o.address) := by
    change q.nd.tentative (ip6Of o.address) = true
    simp [_root_.Link.Calls.NdState.tentative, htest_o]
  obtain ⟨out1, sl, back, sl1, icmp, r, hout1, hidx_sl, hsl1, hout'_len, hrdst, hrsrc, hrtag, hencEth⟩ :=
    ndwire_write_eth_parts inv msg out .none
      (by simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, hlen])
      (fun _ => hmacArr_eq)
      (fun h => by simp [msg] at h)
      (by
        refine ⟨hdst_nu, hdst_nl, by dsimp only [msg]; rw [isLoopback_ip6Of]; decide, ?_, ?_⟩
        · change 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg ≤ q.nd.vars.linkMtu
          rw [inv.vars_eq]; have := inv.mtu_bounds.1
          simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen]; omega
        · have haddr_ip6 : LinkNdEmitRfc.addr o.address = ip6Of o.address := rfl
          simp only [msg, LinkNdEmitRfc.bodyOf, haddr_ip6]
          refine ⟨Or.inr ⟨by rw [isUnspecified_ip6Of]; rfl, hdad_in_prog⟩, Or.inl hdst_sn,
            by rw [isMulticast_ip6Of, decide_eq_false_iff_not]; exact hnonzero.2.2,
            by rw [isUnspecified_ip6Of, decide_eq_false_iff_not]; exact hnonzero.1,
            by rw [isLoopback_ip6Of, decide_eq_false_iff_not]; exact hnonzero.2.1,
            fun _ => ⟨by simp [optRawList, _root_.Link.Nd.hasOption], hdst_is_sn⟩,
            fun h => by rw [isUnspecified_ip6Of] at h; simp at h⟩)
  let out' := back sl1
  -- Execute remaining steps of `emit_dad`
  obtain ⟨o_idx, ho_idx, ho_idx_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.own.to_slice idx (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
  have ho_eq : o_idx = o := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1
    have h2 : o_idx = s.nd.own.val[idx.val] := by simpa [Array.val_to_slice] using ho_idx_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [ho_eq] at ho_idx
  obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  obtain ⟨⟨tested, imback⟩, him, htested_eq, hback_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.own.to_slice idx (by simp [Slice.length, Array.val_to_slice, hown4]; omega))
  have htested_is_o : tested = o := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1
    have h2 : tested = s.nd.own.val[idx.val] := by simpa [Array.val_to_slice] using htested_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [htested_is_o] at him
  obtain ⟨sent1, hsent1, hsent1v⟩ := LinkStationSend.ok_of_spec
    (U32.add_spec (x := o.dad.sent) (y := 1#u32) (by scalar_tac))
  let o' : nd.Own :=
    { o with dad := { o.dad with sent := sent1 }, deadline := dl, last := s.now, refused := .Never }
  let s4 := imback o'
  have hs4_val : s4.val = s.nd.own.val.set idx.val o' := by
    dsimp only [s4]; rw [hback_eq]; simp [Array.val_to_slice, slice_set_val]
  let ownArr' := arrayMutBack s.nd.own s4
  have hownArr'_val : ownArr'.val = s.nd.own.val.set idx.val o' := by
    dsimp only [ownArr']; rw [arrayMutBack_val _ _ (by rw [hs4_val, List.length_set, hown4]; simp), hs4_val]
  let s_mid : ArrayLink := { s with nd := { s.nd with own := ownArr' } }
  obtain ⟨due', hdue', hdue'_bound⟩ := next_due_spec s_mid inv.own_len_le
  let s' : ArrayLink := { s with nd := { s.nd with own := ownArr' }, due := due' }
  have hrun : discovery.Link.emit_dad Mem s s.now idx out = ok (s', out') := by
    unfold discovery.Link.emit_dad
    have hsl1' : ndwire.write msg s.address sl = ok sl1 := hsl1
    rw [mem_own_ref, Std.bind_ok, ho_idx, Std.bind_ok, hgroup, Std.bind_ok, hmacArr, Std.bind_ok,
        hout1, Std.bind_ok, hidx_sl, bind_pair_ok, hsl1', Std.bind_ok]
    simp only [lift, Std.bind_ok]
    rw [hdl, Std.bind_ok, array_as_mut_eq, bind_pair_ok, him, bind_pair_ok,
        hsent1, Std.bind_ok, hdue', Std.bind_ok]
  -- Build `Step.dadNs`
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd.setTest (ip6Of o.address) ⟨o.dad.sent.val + 1, o.dad.received.val⟩ with
      dadTimes := fun x => if x = ip6Of o.address then q.nd.dadTimes x ++ [s.now.val] else q.nd.dadTimes x
      dadRefused := fun x => if x = ip6Of o.address then none else q.nd.dadRefused x
      missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.dadNs s.now.val (ip6Of o.address) (optRawList msg s.address)
        ⟨ip6Of 0#u128, ip6Of group, 255, [], 0, none⟩ icmp r
        (out'.val.map _root_.Link.ofWire)) q' := by
    have haddr_ip6 : LinkNdEmitRfc.addr o.address = ip6Of o.address := rfl
    refine LinkStep.dadNs_iff.mpr ⟨⟨o.dad.sent.val, o.dad.received.val⟩, m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, test_eq := htest_o, sent_lt := by rw [inv.transmits_eq]; exact hsent, due_le := ?_, src_eq := ip6Of_zero, dst_eq := hdst_sn, encodes := ?_, missed := hm, next := rfl }⟩
    · rw [hdad0.1]
      have href := (inv.own_refused_inv idx.val hidx o ho hst).1
      have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
      cases hr : o.refused with
      | Never =>
        rw [hr] at href
        simp only [List.getLast?_nil, _root_.Link.Calls.NdState.dadRetryAt, href]
        exact max_le hdad_inv.2.2.1 (Nat.zero_le _)
      | At t =>
        rw [hr] at href
        simp only [List.getLast?_nil, _root_.Link.Calls.NdState.dadRetryAt, href, hrt]
        exact max_le hdad_inv.2.2.1 (hrefused t hr)
    · simpa [msg, LinkNdEmitRfc.bodyOf, haddr_ip6] using hencEth
  -- Preserve `StateInv c s' q'`
  have hinv' : StateInv c s' q' := by
    have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
    have hq'_own : q'.nd.own =
        (s'.nd.own.val.take s'.nd.own_len.val).filterMap fun x =>
          match x.state with
          | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
          | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
          | .Duplicate => none := by
      have h1 := setTest_own_at inv idx o hidx ho hst sent1 dl s.now .Never
      dsimp only [q', s']
      rw [hownArr'_val]
      simpa [hsent1v] using h1
    have hown_any_eq : ∀ a, (q'.nd.own.any fun x => x.address == a && x.anycast) =
        (q.nd.own.any fun x => x.address == a && x.anycast) := by
      intro a
      change ((q.nd.setTest (ip6Of o.address) ⟨o.dad.sent.val + 1, o.dad.received.val⟩).own.any
        fun x => x.address == a && x.anycast) = (q.nd.own.any fun x => x.address == a && x.anycast)
      dsimp only [_root_.Link.Calls.NdState.setTest]
      rw [List.any_map]
      apply congrArg (fun f => List.any q.nd.own f)
      funext x
      dsimp only [Function.comp_def]
      split <;> (try cases x.status) <;> rfl
    have hown_ass_eq : ∀ a, q'.nd.assigned a = q.nd.assigned a := by
      intro a
      change ((q.nd.setTest (ip6Of o.address) ⟨o.dad.sent.val + 1, o.dad.received.val⟩).own.any
        fun x => x.address == a && match x.status with | .assigned _ => true | .tentative _ => false) =
        (q.nd.own.any fun x => x.address == a && match x.status with | .assigned _ => true | .tentative _ => false)
      dsimp only [_root_.Link.Calls.NdState.setTest]
      rw [List.any_map]
      apply congrArg (fun f => List.any q.nd.own f)
      funext x
      dsimp only [Function.comp_def]
      split
      · cases hx : x.status <;> simp [hx]
      · rfl
    refine
      { medium := inv.medium
        bareIp_false := inv.bareIp_false
        maxAddrs4_eq := inv.maxAddrs4_eq
        maxAddrs6_eq := inv.maxAddrs6_eq
        maxOwedUp_eq := inv.maxOwedUp_eq
        maxResolutionOwedUp_eq := inv.maxResolutionOwedUp_eq
        supportsLifetimes_eq := inv.supportsLifetimes_eq
        station_hrd := inv.station_hrd
        station_hw := inv.station_hw
        station_mac := inv.station_mac
        station_active := inv.station_active
        station_promisc := inv.station_promisc
        station_timeout := inv.station_timeout
        station_broadcasts := inv.station_broadcasts
        keep_ms_eq := inv.keep_ms_eq
        transmits_eq := inv.transmits_eq
        dad_one := inv.dad_one
        loopback_c := inv.loopback_c
        loopback_s := inv.loopback_s
        timerSlack_eq := inv.timerSlack_eq
        clock_eq := by dsimp only [q', s']; rw [hq_at]; exact inv.clock_eq
        addrs4_len := inv.addrs4_len
        addrs4_nodup := inv.addrs4_nodup
        addrs4_eq := by dsimp only [q', s']; rw [hq_at]; exact inv.addrs4_eq
        nb_nodup := inv.nb_nodup
        nb_resolved_in_table := by dsimp only [q', s']; rw [hq_at]; exact inv.nb_resolved_in_table
        table_in_nb := by dsimp only [q', s']; rw [hq_at]; exact inv.table_in_nb
        table_pro := by dsimp only [q', s']; rw [hq_at]; exact inv.table_pro
        table_nodup := by dsimp only [q', s']; rw [hq_at]; exact inv.table_nodup
        asked_bound := by dsimp only [q', s']; rw [hq_at]; exact inv.asked_bound
        asked_spacing := by dsimp only [q', s']; rw [hq_at]; exact inv.asked_spacing
        nb_asked_le := inv.nb_asked_le
        unheld_le := inv.unheld_le
        arp_due_bound := inv.arp_due_bound
        nb_want_unicast := inv.nb_want_unicast
        nb_arp_unresolved_wanted := inv.nb_arp_unresolved_wanted
        nb_arp_attempts := by simpa only [q', s', hq_at, ArpFailureAttemptHistory] using inv.nb_arp_attempts
        nb_arp_waiting := by simpa only [q', s', hq_at] using inv.nb_arp_waiting
        nb_arp_cooldown := by simpa only [q', s', hq_at] using inv.nb_arp_cooldown
        owed_start_lt := inv.owed_start_lt
        owed_len_le := inv.owed_len_le
        owed_arp_rel := by dsimp only [q', s']; rw [hq_at]; exact inv.owed_arp_rel
        owed_nd_rel := by
          obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
          refine ⟨dropped, live, hperm, fun x hx => ?_, ?_⟩
          · rcases hdrop x hx with hmd | ⟨ha, hb, hc⟩
            · exact Or.inl (hm.mpr (Or.inl hmd))
            · exact Or.inr ⟨by rw [hown_any_eq]; exact ha, hb, hc⟩
          · exact hlive.imp fun {o1 o2} h => by
              have hclk : q'.arp.clock = q.arp.clock := by dsimp only [q']; rw [hq_at]
              have hanyc_n : ndNaAnycastOf q'.nd.own o2 = ndNaAnycastOf q.nd.own o2 := by
                simp only [ndNaAnycastOf, q']; exact hown_any_eq o2.target
              have hrep_n : ndNaReplyOf q'.nd.own s'.address o2 = ndNaReplyOf q.nd.own s.address o2 := by
                simp only [ndNaReplyOf, s', hanyc_n]
              exact {
                received_le := by rw [hclk]; exact h.received_le
                header_source := by rw [hrep_n]; exact h.header_source
                destination_eq := by rw [hrep_n]; exact h.destination_eq
                option_eq := by rw [hrep_n]; exact h.option_eq
                target_link_ok := by
                  have htl := h.target_link_ok
                  change match o1.target_link with
                    | .Known =>
                        if _root_.Link.Nd.isMulticast (ndNaReplyOf q'.nd.own s'.address o2).destination then
                          macOf o1.to = _root_.Link.Nd.multicastMac (ndNaReplyOf q'.nd.own s'.address o2).destination
                        else
                          ∀ en, q.nd.cache (ndNaReplyOf q'.nd.own s'.address o2).destination = some en → en.reach ≠ .incomplete →
                            en.linkAddr = some (macOf o1.to)
                    | .Resolve =>
                        _root_.Link.Nd.isMulticast (ndNaReplyOf q'.nd.own s'.address o2).destination = false ∧
                        (q.nd.cache (ndNaReplyOf q'.nd.own s'.address o2).destination).all (·.reach == .incomplete) = true
                  rw [hrep_n]; exact htl
                anycast_at_ok := by rw [hanyc_n]; exact h.anycast_at_ok
                target_assigned := by
                  have hass := h.target_assigned
                  change q'.nd.assigned o2.target = true
                  rw [show q'.nd.assigned o2.target = q.nd.assigned o2.target from hown_ass_eq o2.target]
                  exact hass
                target_nonmcast := h.target_nonmcast
                target_nonzero := h.target_nonzero
                src_nonloopback := h.src_nonloopback
                src_nonmcast := h.src_nonmcast
                icmp_type := h.icmp_type
                icmp_valid := h.icmp_valid
                icmp_target := h.icmp_target }
        owed_up_start_lt := inv.owed_up_start_lt
        owed_up_len_le := inv.owed_up_len_le
        owed_up_eq := inv.owed_up_eq
        ipv6_enabled := inv.ipv6_enabled
        own_len_le := inv.own_len_le
        own_nonzero := by
          intro i hi x hx
          dsimp only [s'] at hi hx; rw [hownArr'_val, List.getElem?_set] at hx
          split at hx
          · rename_i heq
            simp only [show idx.val < s.nd.own.val.length by omega, ↓reduceIte] at hx
            cases hx; exact hnonzero
          · exact inv.own_nonzero i hi x hx
        own_nodup := by
          dsimp only [s']; rw [hownArr'_val, List.take_set]
          have hmap_set : ((s.nd.own.val.take s.nd.own_len.val).set idx.val o').map nd.Own.address =
              (s.nd.own.val.take s.nd.own_len.val).map nd.Own.address := by
            rw [List.map_set]
            have hget : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[idx.val]? = some o.address := by
              rw [List.getElem?_map, List.getElem?_take_of_lt hidx, ho]; rfl
            apply List.ext_getElem (by simp)
            intro i h1 h2
            by_cases hi : i = idx.val
            · subst hi; rw [List.getElem_set_self]
              have := List.getElem?_eq_getElem h2
              rw [hget] at this; exact Option.some.inj this
            · rw [List.getElem_set_ne (Ne.symm hi)]
          rw [hmap_set]; exact inv.own_nodup
        own_eq := hq'_own
        dups_mem := by
          intro a
          dsimp only [q', s']; rw [hq_at, inv.dups_mem a, hownArr'_val, List.take_set]
          constructor
          · rintro ⟨x, hx, hxd, hxa⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            have hne : i ≠ idx.val := by
              intro heq; subst heq
              rw [List.getElem_take] at hxd
              have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
              rw [ho] at h1; rw [(Option.some.inj h1).symm, hst] at hxd; cases hxd
            refine ⟨((s.nd.own.val.take s.nd.own_len.val).set idx.val o')[i]'(by rw [List.length_set]; exact hi),
              List.getElem_mem _, ?_, ?_⟩
            · rw [List.getElem_set_ne (Ne.symm hne)]; exact hxd
            · rw [List.getElem_set_ne (Ne.symm hne)]; exact hxa
          · rintro ⟨x, hx, hxd, hxa⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            rw [List.length_set] at hi
            by_cases heq : i = idx.val
            · subst heq; rw [List.getElem_set_self] at hxd; simp [o', hst] at hxd
            · rw [List.getElem_set_ne (Ne.symm heq)] at hxd hxa
              exact ⟨(s.nd.own.val.take s.nd.own_len.val)[i]'hi, List.getElem_mem hi, hxd, hxa⟩
        dups_false := by dsimp only [q']; rw [hq_at]; exact inv.dups_false
        own_dad_inv := by
          intro i hi x hx hxs
          dsimp only [s', q'] at hi hx ⊢
          rw [hownArr'_val, List.getElem?_set] at hx
          by_cases heq : idx.val = i
          · subst heq
            simp only [show idx.val < s.nd.own.val.length by omega, ↓reduceIte] at hx
            cases hx
            refine ⟨by simp [o', hsent1v, hsent0], by simp [o', hdad_inv.2.1], hdad_inv.2.2.1,
              fun h => by simp [o', hsent1v, hsent0] at h,
              fun _ => ?_⟩
            refine ⟨?_, le_refl _, ?_⟩
            · simp [o', hdad0.1]
            · simp only [o', hdlv, u64_saturating_add_val]
              exact activeAt_min_u64_max _
          · simp only [heq, ↓reduceIte] at hx
            have hne_addr : x.address ≠ o.address := by
              have hnodup := inv.own_nodup
              have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
                rw [List.length_take, hown4]; have := inv.own_len_le; omega
              have hmap_len : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length = s.nd.own_len.val := by
                rw [List.length_map, htake_len]
              have hgx : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[i]'(by omega) = x.address := by
                simp only [List.getElem_map, List.getElem_take]
                have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := i) (by have := inv.own_len_le; omega)
                rw [hx] at h1; exact congrArg nd.Own.address (Option.some.inj h1).symm
              have hgo : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[idx.val]'(by omega) = o.address := by
                simp only [List.getElem_map, List.getElem_take]
                have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
                rw [ho] at h1; exact congrArg nd.Own.address (Option.some.inj h1).symm
              intro e
              have hinj := List.nodup_iff_injective_getElem.mp hnodup
              have hfin : (⟨i, by omega⟩ : Fin ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).length) =
                  ⟨idx.val, by omega⟩ := hinj (by dsimp only; rw [hgx, hgo, e])
              exact heq (congrArg Fin.val hfin).symm
            have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne_addr (ip6Of_inj e)
            simpa [hne_ip, _root_.Link.Calls.NdState.setTest] using inv.own_dad_inv i hi x hx hxs
        own_refused_inv := by
          intro i hi x hx hxs
          dsimp only [s', q'] at hi hx ⊢
          rw [hownArr'_val, List.getElem?_set] at hx
          by_cases heq : idx.val = i
          · subst heq
            simp only [show idx.val < s.nd.own.val.length by omega, ↓reduceIte] at hx
            cases hx
            refine ⟨by simp [o'], fun t ht => by simp [o'] at ht⟩
          · simp only [heq, ↓reduceIte] at hx
            have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e =>
              inv.own_addr_ne hi hidx (Ne.symm heq) hx ho (ip6Of_inj e)
            have h := inv.own_refused_inv i hi x hx hxs
            refine ⟨by simpa [hne_ip] using h.1, fun t ht => ?_⟩
            obtain ⟨h0, h1, h2⟩ := h.2 t ht
            exact ⟨h0, by simpa [hne_ip, _root_.Link.Calls.State.at, _root_.Link.Calls.NdState.setTest] using h1, h2⟩
        active_count_lt := inv.active_count_lt
        cache_nodup := inv.cache_nodup
        cache_nonmcast := inv.cache_nonmcast
        cache_eq := inv.cache_eq
        cache_fields := inv.cache_fields
        cache_failed := inv.cache_failed
        nd_cooldown := inv.nd_cooldown
        owedNs_perm := inv.owedNs_perm
        nsTimes_bound := inv.nsTimes_bound
        ns_unheld_le := inv.ns_unheld_le
        cache_spaced_le_since := inv.cache_spaced_le_since
        retransChangedAt_le := inv.retransChangedAt_le
        routers_nodup := inv.routers_nodup
        routers_eq := inv.routers_eq
        routers_fields := inv.routers_fields
        dests_nodup := inv.dests_nodup
        dests_nonmcast := inv.dests_nonmcast
        dest_next_lt := inv.dest_next_lt
        dests_eq := inv.dests_eq
        vars_eq := inv.vars_eq
        mtu_bounds := inv.mtu_bounds
        retrans_bounds := inv.retrans_bounds
        reachable_bounds := inv.reachable_bounds
        enabled_eq := inv.enabled_eq
        enabled_inv := inv.enabled_inv
        rs_len := inv.rs_len
        rs_last := inv.rs_last
        rs_solicit_at := inv.rs_solicit_at
        due_bound := hdue'_bound }
  exact ⟨s', out', optRawList msg s.address, ⟨ip6Of 0#u128, ip6Of group, 255, [], 0, none⟩, icmp, r, q', { run := hrun,
                                                                                                           out_len := by rw [hout'_len, hlen],
                                                                                                           step := hstep,
                                                                                                           inv := hinv' }⟩

/-- The reading's test of a tentative address held at `idx`. -/
theorem test_of_own_at {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (idx : Usize) (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative) :
    q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, o.dad.received.val⟩ := by
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hle4 := inv.own_len_le
  have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
    rw [List.length_take, hown4]; have := inv.own_len_le; omega
  have hget : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'(by omega) = o := by
    rw [List.getElem_take]
    have h1 := List.getElem?_eq_getElem (l := s.nd.own.val) (i := idx.val) (by omega)
    rw [ho] at h1; exact (Option.some.inj h1).symm
  let l1 := (s.nd.own.val.take s.nd.own_len.val).take idx.val
  let l2 := (s.nd.own.val.take s.nd.own_len.val).drop (idx.val + 1)
  have hlist : s.nd.own.val.take s.nd.own_len.val = l1 ++ o :: l2 := by
    dsimp only [l1, l2]
    rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hnodup := inv.own_nodup
  rw [hlist, List.map_append, List.map_cons, List.nodup_append] at hnodup
  have hne_l1 : ∀ x ∈ l1, x.address ≠ o.address := fun x hx heq =>
    hnodup.2.2 x.address (List.mem_map_of_mem hx) o.address (List.mem_cons_self ..) heq
  simp only [_root_.Link.Calls.NdState.test, inv.own_eq, hlist, List.filterMap_append,
    List.filterMap_cons, hst]
  rw [List.findSome?_append]
  let fOwn : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  have hnone1 : (l1.filterMap fOwn).findSome? (fun (x : _root_.Link.Nd.Host.OwnAddress) =>
        if x.address = ip6Of o.address then match x.status with | .tentative d => some d | .assigned _ => none else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro y hy
    rw [List.mem_filterMap] at hy
    obtain ⟨x, hx, hfx⟩ := hy
    have hne : ip6Of x.address ≠ ip6Of o.address := fun e => hne_l1 x hx (ip6Of_inj e)
    cases hxs : x.state <;> simp only [fOwn, hxs, Option.some.injEq, reduceCtorEq] at hfx <;>
      (subst hfx; simp [hne])
  change ((l1.filterMap fOwn).findSome? (fun (x : _root_.Link.Nd.Host.OwnAddress) =>
    if x.address = ip6Of o.address then match x.status with | .tentative d => some d | .assigned _ => none else none)).or _ = _
  rw [hnone1]; simp

/-- The filtered reading of the interface's addresses ignores a test's
deadline and refusal time. -/
theorem own_read_set_deadline (l : List nd.Own) (i : Nat) (o : nd.Own) (dl : U64) (w : When)
    (hi : l[i]? = some o) :
    (l.set i { o with deadline := dl, refused := w }).filterMap (fun x =>
        match x.state with
        | .Tentative => some (⟨ip6Of x.address, x.anycast,
            .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩ : _root_.Link.Nd.Host.OwnAddress)
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none) =
      l.filterMap (fun x =>
        match x.state with
        | .Tentative => some (⟨ip6Of x.address, x.anycast,
            .tentative ⟨x.dad.sent.val, x.dad.received.val⟩, none, none⟩ : _root_.Link.Nd.Host.OwnAddress)
        | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      simp only [List.set_cons_zero, List.filterMap_cons]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.set_cons_succ, List.filterMap_cons, ih k hi]

theorem nd_model_read_at {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (addr : U128) (hnz : addr ≠ 0#u128)
    {i : Nat} {n : nd.Neighbour6} (hi : i < 8) (hn : s.nd.cache.val[i]? = some n) (hna : n.address = addr) :
    q.nd.cache (ip6Of addr) = (if n.failed then none else some (readEntry n.entry)) := by
  rw [inv.cache_eq (ip6Of addr)]
  have hcache8 : s.nd.cache.val.length = 8 := s.nd.cache.property
  have hget : s.nd.cache.val[i]'(by omega) = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := i) (by omega)
    rw [hn] at h1; exact (Option.some.inj h1).symm
  let l1 := s.nd.cache.val.take i
  let l2 := s.nd.cache.val.drop (i + 1)
  have hsplit : s.nd.cache.val = l1 ++ n :: l2 := by
    dsimp only [l1, l2]; rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hnone1 : l1.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of addr)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj_lt : j < i := by dsimp only [l1] at hj; rw [List.length_take, hcache8] at hj; omega
    have hgx : s.nd.cache.val[j]? = some (l1[j]'hj) := by
      dsimp only [l1]; rw [List.getElem_take, List.getElem?_eq_getElem (by omega)]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and]
    intro hxz hip
    exact inv.cache_nodup j i (by omega) hi (by omega) _ n hgx hn hxz (by rw [hna]; exact hnz)
      (by rw [hna]; exact ip6Of_inj hip)
  rw [hsplit, List.find?_append, hnone1]
  simp [hna, hnz]

end LinkLayerNdWire
