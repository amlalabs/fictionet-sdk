import LinkLayer.Effect.WhenIs
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.CacheAt
import LinkLayer.Lemmas.Nd.Wire.EmitDad
import LinkLayer.Lemmas.Nd.Core.NextDue.Scheduling
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Sender
import Library
import LinkLayer.Effect.Constants

/-! # Link layer ND wire encoding, on-demand ND emission, and IPv6 send path

This file: `emit_ns_spec`, `emit_rs_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdWire

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `emit_ns_spec` gives about `s'`, `out'`, `act`, `opts`, `ip`, `icmp`, `r`, `q'`. -/
structure EmitNsSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (place : Usize) (out : Slice U8) (n : nd.Neighbour6) (s' : lm.State) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (act : _root_.Link.Nd.Host.Action) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.emit_ns lm.mem s s.now place out = ok (s', out')
  out_len : out'.val.length = 86
  step : _root_.Link.Calls.Step c q
      (.ns s.now.val (ip6Of n.address) act opts ip icmp r (out'.val.map _root_.Link.ofWire)) q'
  no_headers : ip.extensionHeaders = [] ∧ ip.securityOverhead = 0
  inv : StateInv c s' q'

theorem emit_ns_spec
    {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (place : Usize) (out : Slice U8)
    (hplace : place.val < s.nd.cache.val.length) (n : nd.Neighbour6)
    (hn : s.nd.cache.val[place.val]? = some n)
    (hready : nsReadyPred s s.now n)
    (src : U128) (hsrc : nd.Nd.assigned_source lm.mem s.nd = ok src) (hsrc_nz : src ≠ 0#u128)
    (hlen : out.val.length = 86) :
    ∃ s' out' act opts ip icmp r q', EmitNsSpecPost c s q place out n s' out' act opts ip icmp r q' := by
  have hn_mem : n ∈ s.nd.cache.val := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
    rw [hn] at h1; rw [Option.some.inj h1]; exact List.getElem_mem (by omega)
  obtain ⟨hn_nz, hn_want, hn_time⟩ := hready
  have hn_live : n.failed = false := by
    cases failed : n.failed with
    | false => rfl
    | true => exact (hn_want (inv.cache_failed n hn_mem hn_nz failed).2.1).elim
  have hcf := inv.cache_fields n hn_mem hn_nz
  have hnm := inv.cache_nonmcast n hn_mem hn_nz
  obtain ⟨hsent_lt3, hreach_ip⟩ := hcf.want_ns_sent hn_want
  have hne1 : n.address ≠ 1#u128 :=
    hcf.not_loopback (by rcases hreach_ip with h | h <;> simp [h])
  have hsrc_ass : q.nd.assignedUnicast (ip6Of src) = true :=
    (assigned_source_iff_assigned inv hsrc).1 hsrc_nz
  have hwf := solicitationSender_wellFormed inv
  have hsrc_wf := hwf.addresses_ok (ip6Of src) (Or.inl hsrc_ass)
  -- `q.nd.cache (ip6Of n.address) = some (readEntry n.entry)`
  have hcache_n : q.nd.cache (ip6Of n.address) = some (readEntry n.entry) := by
    simpa [hn_live] using nd_model_read_at inv n.address hn_nz hplace hn rfl
  -- Determine `act`, `destination`, `to`, and `NsAddressed` + `ndwire_write_eth_parts`
  have hact_cases :
      ∃ (act : _root_.Link.Nd.Host.Action) (dst : U128) (toMac : Std.Array U8 6#usize),
        readSolicit n.want_ns = some act ∧
        (match n.want_ns with
          | .Nothing => ok (n.entry, n.address, n.entry.link)
          | .Multicast => do
              let group ← nd.solicited_node n.address
              let a ← nd.group_link group
              ok (n.entry, group, a)
          | .Unicast => ok (n.entry, n.address, n.entry.link)) = ok (n.entry, dst, toMac) ∧
        (match act with
          | .multicastNs => ip6Of dst = _root_.Link.Nd.solicitedNode (ip6Of n.address) ∧
              macOf toMac = _root_.Link.Nd.multicastMac (ip6Of dst)
          | .unicastNs => dst = n.address ∧ n.entry.reach ≠ nd.Reach.Incomplete ∧
              toMac = n.entry.link
          | _ => False) := by
    cases hwn : n.want_ns with
    | Nothing => exact absurd hwn hn_want
    | Multicast =>
      obtain ⟨group, solicited_node_post⟩ := solicited_node_spec n.address
      have hgroup := solicited_node_post.run
      have hgroup_ip6 := solicited_node_post.ip6_eq
      obtain ⟨macArr, hmacArr, hmacArr_eq⟩ := group_link_spec group
      exact ⟨.multicastNs, group, macArr, rfl,
        by simp only [hgroup, hmacArr, Std.bind_ok], ⟨hgroup_ip6, hmacArr_eq⟩⟩
    | Unicast =>
      exact ⟨.unicastNs, n.address, n.entry.link, rfl, rfl,
        ⟨rfl, hcf.unicast_resolved hwn, rfl⟩⟩
  obtain ⟨act, dst, toMac, hact_read, hbranch, hact_props⟩ := hact_cases
  let msg : ndwire.NdOut :=
    { header := .NeighborSolicitation n.address,
      source := src,
      destination := dst,
      «to» := toMac,
      option := .Source,
      anycast_at := .Never }
  have hdst_ok : _root_.Link.Nd.isUnspecified (ip6Of dst) = false ∧
      _root_.Link.Nd.isLoopback (ip6Of dst) = false ∧
      (ip6Of dst = _root_.Link.Nd.solicitedNode (ip6Of n.address) ∨ ip6Of dst = ip6Of n.address) ∧
      (_root_.Link.Nd.isMulticast (ip6Of dst) = true → macOf toMac = _root_.Link.Nd.multicastMac (ip6Of dst)) := by
    cases act with
    | multicastNs =>
      obtain ⟨hsn, hmac⟩ := hact_props
      have hm : _root_.Link.Nd.isMulticast (ip6Of dst) = true := by
        rw [hsn]; unfold _root_.Link.Nd.isMulticast _root_.Link.Nd.solicitedNode; simp
      refine ⟨?_, ?_, Or.inl hsn, fun _ => hmac⟩
      · cases hu : _root_.Link.Nd.isUnspecified (ip6Of dst)
        · rfl
        · exfalso; have heq : ip6Of dst = _root_.Link.Nd.unspecified := (isUnspecified_eq_iff _).mp hu
          rw [heq] at hm; revert hm; decide
      · cases hl : _root_.Link.Nd.isLoopback (ip6Of dst)
        · rfl
        · exfalso; have heq : ip6Of dst = _root_.Link.Nd.loopback := beq_iff_eq.mp hl
          rw [heq] at hm; revert hm; decide
    | unicastNs =>
      obtain ⟨rfl, -, -⟩ := hact_props
      refine ⟨by rw [isUnspecified_ip6Of, decide_eq_false_iff_not]; exact hn_nz,
        by rw [isLoopback_ip6Of, decide_eq_false_iff_not]; exact hne1, Or.inr rfl,
        fun hm => by rw [isMulticast_ip6Of, decide_eq_true_eq] at hm; exact False.elim (hnm hm)⟩
    | _ => exact False.elim hact_props
  obtain ⟨out1, sl, back, sl1, icmp, r, hout1, hidx_sl, hsl1, hout'_len, hrdst, hrsrc, hrtag, hencEth⟩ :=
    ndwire_write_eth_parts_solicitation inv msg out .none s.address (fun _ => rfl)
      (by simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen, hlen])
      hdst_ok.2.2.2
      (fun h => by simp [msg] at h)
      (by
        refine ⟨hdst_ok.1, hdst_ok.2.1, hsrc_wf.2.1, ?_, ?_⟩
        · change 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg ≤ q.nd.vars.linkMtu
          rw [inv.vars_eq]; have := inv.mtu_bounds.1
          simp [msg, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen]; omega
        · have haddr_ip6 : LinkNdEmitRfc.addr n.address = ip6Of n.address := rfl
          simp only [msg, LinkNdEmitRfc.bodyOf, haddr_ip6]
          refine ⟨Or.inl hsrc_ass, hdst_ok.2.2.1,
            (by rw [isMulticast_ip6Of, decide_eq_false_iff_not]; exact hnm),
            (by rw [isUnspecified_ip6Of, decide_eq_false_iff_not]; exact hn_nz),
            (by rw [isLoopback_ip6Of, decide_eq_false_iff_not]; exact hne1),
            (fun hu => by rw [hsrc_wf.1] at hu; cases hu),
            (fun _ _ => by simp [optRawList, _root_.Link.Nd.hasOption, _root_.Link.Nd.optSourceLinkAddr])⟩)
  let out' := back sl1
  -- Execute remaining steps of `emit_ns`
  obtain ⟨n_idx, hn_idx, hn_idx_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, cache_slice_val]; omega))
  have hn_idx_is_n : n_idx = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
    rw [hn] at h1
    have h2 : n_idx = s.nd.cache.val[place.val] := by simpa [cache_slice_val] using hn_idx_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [hn_idx_is_n] at hn_idx
  obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add s.now s.nd.retrans_ms)
  obtain ⟨⟨ent, imback⟩, him, hent_eq, hback_eq⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s.nd.cache.to_slice place (by simp [Slice.length, cache_slice_val]; omega))
  have hent_is_n : ent = n := by
    have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
    rw [hn] at h1
    have h2 : ent = s.nd.cache.val[place.val] := by simpa [cache_slice_val] using hent_eq
    rw [h2]; exact (Option.some.inj h1).symm
  rw [hent_is_n] at him
  let sent1 := core.num.U8.saturating_add n.sent 1#u8
  have hsent1v : sent1.val = n.sent.val + 1 := by
    dsimp only [sent1]; rw [u8_saturating_add_val]; simp; omega
  let n' : nd.Neighbour6 :=
    { n with since := s.now, deadline := dl, sent := sent1, want_ns := .Nothing, ns_spaced_from := .At s.now }
  let s4 := imback n'
  have hs4_val : s4.val = s.nd.cache.val.set place.val n' := by
    dsimp only [s4]; rw [hback_eq]; simp [cache_slice_val]
  let cacheArr' := s.nd.cache.back s4
  have hcacheArr'_val : cacheArr'.val = s.nd.cache.val.set place.val n' := by
    dsimp only [cacheArr']; rw [Neighbours6.back_val _ _ (by rw [hs4_val, List.length_set]), hs4_val]
  have size : cacheArr'.val.length = s.nd.cache.val.length := by rw [hcacheArr'_val, List.length_set]
  let s_mid : lm.State := { s with nd := { s.nd with cache := cacheArr' } }
  obtain ⟨due', hdue', hdue'_bound, -⟩ := LinkLayerNdCore.next_due_spec s_mid inv.own_len_le
  let s' : lm.State := { s with nd := { s.nd with cache := cacheArr' }, due := due' }
  have hrun : discovery.Link.emit_ns lm.mem s s.now place out = ok (s', out') := by
    unfold discovery.Link.emit_ns
    have hsl1' : ndwire.write msg s.address sl = ok sl1 := hsl1
    rw [mem_cache_ref, Std.bind_ok, hn_idx, Std.bind_ok, hsrc, Std.bind_ok]
    have hbr' : (match n.want_ns with
        | nd.Solicit.Nothing => ok (n.entry, n.address, n.entry.link)
        | nd.Solicit.Multicast => do
            let group ← nd.solicited_node n.address
            let a ← nd.group_link group
            ok (n.entry, group, a)
        | nd.Solicit.Unicast => ok (n.entry, n.address, n.entry.link)) = ok (n.entry, dst, toMac) := hbranch
    have hbind3 : ∀ {α β γ δ : Type} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ),
        (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := fun _ _ _ _ => by rw [Std.bind_ok]; rfl
    have hdl_branch : (do
        let i ← lift (core.num.U64.saturating_add s.now s.nd.retrans_ms)
        let deadline1 ← discovery.active_at i
        ok (back sl1, deadline1)) = ok (back sl1, dl) := by
      simp only [lift, Std.bind_ok, hdl]
    cases hwn : n.want_ns <;> (
      simp only [hwn] at hbr' ⊢
      rw [hbr', hbind3, hout1, Std.bind_ok, hidx_sl, bind_pair_ok, hsl1', Std.bind_ok]
      rcases hreach_ip with hr | hr <;> (
        simp only [hr, hdl_branch]
        rw [bind_pair_ok, _root_.Link.Calls.LinkMemory.neighbours6_mut, bind_pair_ok, him, bind_pair_ok]
        simp only [lift, Std.bind_ok]
        rw [hdue', Std.bind_ok]))
  -- Build `Step.ns`
  have howed_mem : (ip6Of n.address, act) ∈ q.nd.owedNs := by
    rw [inv.owedNs_perm.mem_iff, List.mem_filterMap]
    exact ⟨n, hn_mem, by simp [hn_nz, hact_read]⟩
  have hns_addr : _root_.Link.Calls.NsAddressed q.nd (ip6Of n.address) act
      ⟨ip6Of src, ip6Of dst, 255, [], 0, none⟩ r := by
    refine ⟨⟨ip6Of src, hsrc_ass, fun _ => rfl⟩, ?_⟩
    cases act with
    | multicastNs => exact hact_props.1
    | unicastNs =>
      obtain ⟨rfl, hne_inc, rfl⟩ := hact_props
      refine ⟨rfl, readEntry n.entry, macOf n.entry.link, hcache_n, ?_, hrdst⟩
      cases hr : n.entry.reach <;> simp [readEntry, hr] at hne_inc ⊢
    | _ => exact False.elim hact_props
  have hns_spacing : _root_.Link.Nd.Host.NsSpacing q.nd.vars.retransTimer
      ((q.nd.nsTimes (ip6Of n.address)).getLast?.toList ++ [s.now.val]) := by
    cases hgl : (q.nd.nsTimes (ip6Of n.address)).getLast? with
    | none => simp [_root_.Link.Nd.Host.NsSpacing]
    | some t0 =>
      simp [_root_.Link.Nd.Host.NsSpacing]
      have ht0_mem : t0 ∈ q.nd.nsTimes (ip6Of n.address) := List.mem_of_getLast? hgl
      have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
      rw [hrt]
      rcases inv.nsTimes_bound (ip6Of n.address) t0 ht0_mem with
        ⟨n0, hn0_mem, hn0_nz, hn0_ip, l, hl_at, ht0_le⟩ | ⟨hnc, -⟩
      · have hn0_eq : n0 = n := by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn0_mem
          have hj_eq : j = place.val := by
            by_contra hne
            exact inv.cache_nodup j place.val (by omega) hplace hne _ n
              (List.getElem?_eq_getElem hj) hn hn0_nz hn_nz (ip6Of_inj hn0_ip)
          subst hj_eq
          have h1 := List.getElem?_eq_getElem hj; rw [hn] at h1; exact (Option.some.inj h1).symm
        subst hn0_eq
        rw [hl_at] at hn_time
        simp only at hn_time
        omega
      · exact absurd rfl (hnc n hn_mem hn_nz)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (ip6Of n.address, act)
      nsTimes := fun x => if x = ip6Of n.address then q.nd.nsTimes x ++ [s.now.val] else q.nd.nsTimes x
      sent := fun x => if x = ip6Of n.address then q.nd.sent x + 1 else q.nd.sent x
      since := fun x => if x = ip6Of n.address then s.now.val else q.nd.since x
      missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.ns s.now.val (ip6Of n.address) act (optRawList msg s.address)
        ⟨ip6Of src, ip6Of dst, 255, [], 0, none⟩ icmp r
        (out'.val.map _root_.Link.ofWire)) q' := by
    have haddr_ip6 : LinkNdEmitRfc.addr n.address = ip6Of n.address := rfl
    exact LinkStep.ns_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, owed := howed_mem, addressed := hns_addr, spacing := hns_spacing, encodes := by simpa [msg, LinkNdEmitRfc.bodyOf, haddr_ip6] using hencEth, missed := hm, next := rfl }⟩
  -- Preserve `StateInv c s' q'`
  have hinv' : StateInv c s' q' := by
    have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
    have hsplit_cache : ∃ l1 l2, s.nd.cache.val = l1 ++ n :: l2 ∧ l1.length = place.val ∧
        s'.nd.cache.val = l1 ++ n' :: l2 := by
      have hget : s.nd.cache.val[place.val]'(by omega) = n := by
        have h1 := List.getElem?_eq_getElem (l := s.nd.cache.val) (i := place.val) (by omega)
        rw [hn] at h1; exact (Option.some.inj h1).symm
      refine ⟨s.nd.cache.val.take place.val, s.nd.cache.val.drop (place.val + 1), ?_, ?_, ?_⟩
      · rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
      · rw [List.length_take]; omega
      · dsimp only [s']; rw [hcacheArr'_val]
        have h1 : s.nd.cache.val = s.nd.cache.val.take place.val ++ n :: s.nd.cache.val.drop (place.val + 1) := by
          rw [← hget, ← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
        conv_lhs => rw [h1]
        have hl : (s.nd.cache.val.take place.val).length = place.val := by rw [List.length_take]; omega
        have hset := list_set_append_eq (s.nd.cache.val.take place.val) (s.nd.cache.val.drop (place.val + 1)) n n'
        rwa [hl] at hset
    obtain ⟨c1, c2, hcsplit, hc1_len, hc'split⟩ := hsplit_cache
    refine
      (LinkStateFrame.inv_frame inv [.due, .ndCache] [.arpClock, .ndCache, .ndSince, .ndSent, .ndOwedNs, .ndNsTimes, .ndMissedDeadline]
        (by frame_same)
        (by frame_same [hq_at])
        (by
          state_frame_rest
          case noticePlaces =>
            exact inv.notice_places.same (tablePlaces_eq.mpr ⟨rfl, size, rfl⟩)
          case clockEq =>
            dsimp only [q', s']; rw [hq_at]; exact inv.clock_eq
          case owedNdRel =>
            obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
            refine ⟨dropped, live, hperm, fun x hx => ?_,
              hlive.imp fun {o1 o2} h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q', hq_at] using h⟩
            exact (hdrop x hx).imp_right (.imp_left fun hmd => hm.mpr (Or.inl hmd))
          case cacheNodup =>
            intro i j hi hj hij n1 n2 hn1 hn2 h1nz h2nz
            dsimp only [s'] at hn1 hn2
            rw [hcacheArr'_val, List.getElem?_set] at hn1 hn2
            have hf1 : ∃ m1, s.nd.cache.val[i]? = some m1 ∧ m1.address = n1.address := by
              split at hn1
              · rename_i heq; subst heq
                cases hn1; exact ⟨n, hn, rfl⟩
              · exact ⟨n1, hn1, rfl⟩
            have hf2 : ∃ m2, s.nd.cache.val[j]? = some m2 ∧ m2.address = n2.address := by
              split at hn2
              · rename_i heq; subst heq
                cases hn2; exact ⟨n, hn, rfl⟩
              · exact ⟨n2, hn2, rfl⟩
            obtain ⟨m1, hm1, hm1a⟩ := hf1; obtain ⟨m2, hm2, hm2a⟩ := hf2
            rw [← hm1a, ← hm2a]
            exact inv.cache_nodup i j (by rw [← size]; exact hi) (by rw [← size]; exact hj) hij m1 m2 hm1 hm2 (by rw [hm1a]; exact h1nz) (by rw [hm2a]; exact h2nz)
          case cacheNonmcast =>
            intro x hx hxz
            rw [hc'split, List.mem_append, List.mem_cons] at hx
            rcases hx with h1 | rfl | h2
            · exact inv.cache_nonmcast x (by rw [hcsplit]; simp [h1]) hxz
            · exact hnm
            · exact inv.cache_nonmcast x (by rw [hcsplit]; simp [h2]) hxz
          case cacheEq =>
            intro a
            rw [inv.cache_eq a, hc'split, hcsplit]
            simp only [List.find?_append, List.find?_cons]
            cases c1.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = a)) with
            | some x => rfl
            | none =>
              simp only [Option.none_or, n']
              cases (n.address != 0#u128 && decide (ip6Of n.address = a)) <;> rfl
          case cacheFields =>
            intro x hx hxz
            rw [hc'split, List.mem_append, List.mem_cons] at hx
            rcases hx with h1 | rfl | h2
            · have hmem_old : x ∈ s.nd.cache.val := by rw [hcsplit]; simp [h1]
              have hne_addr : x.address ≠ n.address := by
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
                have hj_lt : j < place.val := by omega
                have hgx : s.nd.cache.val[j]? = some (c1[j]'hj) := by
                  rw [hcsplit, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
                exact inv.cache_nodup j place.val (by omega) hplace (by omega) _ n hgx hn hxz hn_nz
              have hne_ip : ip6Of x.address ≠ ip6Of n.address := fun e => hne_addr (ip6Of_inj e)
              simpa [q', s', cacheDeadline, hne_ip] using inv.cache_fields x hmem_old hxz
            · refine { since_eq := fun _ _ => by simp [q', n']
                       since_owed := fun _ => by simp [q', n', s']
                       since_le := le_refl _
                       sent_eq := fun _ => by simp [q', n', hsent1v, hcf.sent_eq hn_live]
                       sent_le := by simp [n', hsent1v]; omega
                       unicast_resolved := fun h => by simp [n'] at h
                       multicast_incomplete := fun h => by simp [n'] at h
                       want_ns_sent := fun h => by simp [n'] at h
                       not_loopback := fun _ => hne1
                       deadline_eq := ?_
                       spaced_le := fun t ht => by simp [n'] at ht; rw [← ht] }
              intro _
              simp only [cacheDeadline, n', hdlv, Library.u64_saturating_add_val]
              rcases hreach_ip with hr | hr <;> simp only [hr] <;> exact activeAt_min_u64_max _
            · have hmem_old : x ∈ s.nd.cache.val := by rw [hcsplit]; simp [h2]
              have hne_addr : x.address ≠ n.address := by
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
                have hgx : s.nd.cache.val[place.val + 1 + j]? = some (c2[j]'hj) := by
                  rw [hcsplit, List.getElem?_append_right (by omega), hc1_len]
                  have : place.val + 1 + j - place.val = j + 1 := by omega
                  rw [this, List.getElem?_cons_succ, List.getElem?_eq_getElem hj]
                have hlen_c2 : c2.length = s.nd.cache.val.length - (place.val + 1) := by
                  have := congrArg List.length hcsplit; simp [hc1_len] at this; omega
                exact inv.cache_nodup (place.val + 1 + j) place.val (by omega) hplace (by omega) _ n hgx hn hxz hn_nz
              have hne_ip : ip6Of x.address ≠ ip6Of n.address := fun e => hne_addr (ip6Of_inj e)
              simpa [q', s', cacheDeadline, hne_ip] using inv.cache_fields x hmem_old hxz
          case cacheFailed =>
            intro x member nonzero failed
            rw [hc'split, List.mem_append, List.mem_cons] at member
            rcases member with before | rfl | after
            · exact inv.cache_failed x (by rw [hcsplit]; simp [before]) nonzero failed
            · change n.failed = true at failed
              rw [hn_live] at failed
              contradiction
            · exact inv.cache_failed x (by rw [hcsplit]; simp [after]) nonzero failed
          case ndCooldown =>
            change NdCooldownInv cacheArr'.val s.now.val q'.nd
            rw [hcacheArr'_val]
            refine inv.nd_cooldown.writeWithoutFailure hn ?_ ?_ rfl
            · simp [hn_live]
            · simp [n', hn_live]
          case owedNsPerm =>
            let f : nd.Neighbour6 → Option (_root_.Link.Nd.Ip6 × _root_.Link.Nd.Host.Action) := fun x =>
              if x.address == 0#u128 then none else (readSolicit x.want_ns).map (ip6Of x.address, ·)
            have h1 : s.nd.cache.val.filterMap f = c1.filterMap f ++ (ip6Of n.address, act) :: c2.filterMap f := by
              rw [hcsplit, List.filterMap_append, List.filterMap_cons]
              simp [f, hn_nz, hact_read]
            have h2 : s'.nd.cache.val.filterMap f = c1.filterMap f ++ c2.filterMap f := by
              rw [hc'split, List.filterMap_append, List.filterMap_cons]
              simp [f, n', readSolicit]
            change (q.nd.owedNs.erase (ip6Of n.address, act)).Perm (s'.nd.cache.val.filterMap f)
            rw [h2]
            have hperm0 : q.nd.owedNs.Perm (c1.filterMap f ++ (ip6Of n.address, act) :: c2.filterMap f) := by
              rw [← h1]; exact inv.owedNs_perm
            have hmid : (c1.filterMap f ++ (ip6Of n.address, act) :: c2.filterMap f).Perm
                ((ip6Of n.address, act) :: (c1.filterMap f ++ c2.filterMap f)) := List.perm_middle
            have herase := (hperm0.trans hmid).erase (ip6Of n.address, act)
            simpa [List.erase_cons_head] using herase
          case nsTimesBound =>
            intro a t ht
            dsimp only [q'] at ht
            by_cases ha : a = ip6Of n.address
            · subst ha
              simp only [↓reduceIte, List.mem_append, List.mem_singleton] at ht
              left
              refine ⟨n', by rw [hc'split]; simp, hn_nz, rfl, s.now, rfl, ?_⟩
              rcases ht with hold | rfl
              · rcases inv.nsTimes_bound (ip6Of n.address) t hold with
                  ⟨n0, hn0_mem, hn0_nz, hn0_ip, l, hl_at, ht_le⟩ | ⟨hnc, -⟩
                · have := (inv.cache_fields n0 hn0_mem hn0_nz).spaced_le l hl_at; omega
                · exact absurd rfl (hnc n hn_mem hn_nz)
              · exact le_refl _
            · simp only [ha, ↓reduceIte] at ht
              rcases inv.nsTimes_bound a t ht with
                ⟨n0, hn0_mem, hn0_nz, hn0_ip, l, hl_at, ht_le⟩ | ⟨hnc, hu⟩
              · left
                rw [hcsplit, List.mem_append, List.mem_cons] at hn0_mem
                rcases hn0_mem with h1 | rfl | h2
                · exact ⟨n0, by rw [hc'split]; simp [h1], hn0_nz, hn0_ip, l, hl_at, ht_le⟩
                · exact absurd hn0_ip.symm ha
                · exact ⟨n0, by rw [hc'split]; simp [h2], hn0_nz, hn0_ip, l, hl_at, ht_le⟩
              · refine Or.inr ⟨fun x hx hxz => ?_, hu⟩
                rw [hc'split, List.mem_append, List.mem_cons] at hx
                rcases hx with h1 | rfl | h2
                · exact hnc x (by rw [hcsplit]; simp [h1]) hxz
                · exact fun e => ha e.symm
                · exact hnc x (by rw [hcsplit]; simp [h2]) hxz
          case nsSourced =>
            rw [hc'split]
            exact (hcsplit ▸ inv.ns_sourced).solicited (by simp [hcache_n]) (fun _ => inv.nsTimes_le) rfl rfl
          case cacheSpacedLeSince =>
            intro x hx hxz l hl
            rw [hc'split, List.mem_append, List.mem_cons] at hx
            rcases hx with h1 | rfl | h2
            · exact inv.cache_spaced_le_since x (by rw [hcsplit]; simp [h1]) hxz l hl
            · simp [n'] at hl ⊢; rw [← hl]
            · exact inv.cache_spaced_le_since x (by rw [hcsplit]; simp [h2]) hxz l hl
          case cacheUnsendable =>
            intro x hx hxz hxl
            rw [hc'split, List.mem_append, List.mem_cons] at hx
            rcases hx with h1 | rfl | h2
            · have hmem_old : x ∈ s.nd.cache.val := by rw [hcsplit]; simp [h1]
              have hne_addr : x.address ≠ n.address := by
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h1
                have hj_lt : j < place.val := by omega
                have hgx : s.nd.cache.val[j]? = some (c1[j]'hj) := by
                  rw [hcsplit, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
                exact inv.cache_nodup j place.val (by omega) hplace (by omega) _ n hgx hn hxz hn_nz
              have hne_ip : ip6Of x.address ≠ ip6Of n.address := fun e => hne_addr (ip6Of_inj e)
              simpa [q', hne_ip] using inv.cache_unsendable x hmem_old hxz hxl
            · refine ⟨fun _ => ⟨s.now, rfl, by simp [q', n']⟩, fun h0 => by simp only [n', hsent1v] at h0; omega,
                fun _ _ => ⟨by simp only [n', hsent1v]; omega, rfl⟩⟩
            · have hmem_old : x ∈ s.nd.cache.val := by rw [hcsplit]; simp [h2]
              have hne_addr : x.address ≠ n.address := by
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
                have hgx : s.nd.cache.val[place.val + 1 + j]? = some (c2[j]'hj) := by
                  rw [hcsplit, List.getElem?_append_right (by omega), hc1_len]
                  have : place.val + 1 + j - place.val = j + 1 := by omega
                  rw [this, List.getElem?_cons_succ, List.getElem?_eq_getElem hj]
                have hlen_c2 : c2.length = s.nd.cache.val.length - (place.val + 1) := by
                  have := congrArg List.length hcsplit; simp [hc1_len] at this; omega
                exact inv.cache_nodup (place.val + 1 + j) place.val (by omega) hplace (by omega) _ n hgx hn hxz hn_nz
              have hne_ip : ip6Of x.address ≠ ip6Of n.address := fun e => hne_addr (ip6Of_inj e)
              simpa [q', hne_ip] using inv.cache_unsendable x hmem_old hxz hxl
          case dueBoundFld =>
            exact hdue'_bound))
  exact ⟨s', out', act, optRawList msg s.address, ⟨ip6Of src, ip6Of dst, 255, [], 0, none⟩, icmp, r, q', { run := hrun,
                                                                                                           out_len := by rw [hout'_len, hlen],
                                                                                                           step := hstep,
                                                                                                           no_headers := ⟨rfl, rfl⟩,
                                                                                                           inv := hinv' }⟩

/-- What `emit_rs_spec` gives about `s'`, `out'`, `opts`, `ip`, `icmp`, `r`, `q'`. -/
structure EmitRsSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (out : Slice U8) (s' : lm.State) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (opts : List _root_.Link.Nd.RawOption) (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes) (r : _root_.Link.Eth.Request) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.emit_rs lm.mem s s.now out = ok (s', out')
  out_len : out'.val.length = out.val.length
  step : _root_.Link.Calls.Step c q
      (.rs s.now.val opts ip icmp r (out'.val.map _root_.Link.ofWire)) q'
  inv : StateInv c s' q'

theorem emit_rs_spec
    {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (out : Slice U8)
    (hready : rsReadyPred s s.now)
    (src : U128) (hsrc : nd.Nd.assigned_source lm.mem s.nd = ok src)
    (hlen : out.val.length = if src = 0#u128 then 62 else 70) :
    ∃ s' out' opts ip icmp r q', EmitRsSpecPost c s q out s' out' opts ip icmp r q' := by
  obtain ⟨hsol_ne, hsol_lt3, hrs_time⟩ := hready
  obtain ⟨hen_yes, hrs_times, hras_no_after⟩ := inv.rs_solicit_at hsol_ne
  obtain ⟨hen_le, -⟩ := inv.enabled_inv.2 hen_yes
  have hq_en : q.nd.enabled = some s.nd.enabled_at.val := by rw [inv.enabled_eq, hen_yes]
  -- Build the RS message
  let opt : ndwire.LinkOption := if src = 0#u128 then .Nothing else .Source
  obtain ⟨macArr, hmacArr, hmacArr_eq⟩ := group_link_spec nd.ALL_ROUTERS
  let msg : ndwire.NdOut :=
    { header := .RouterSolicitation,
      source := src,
      destination := nd.ALL_ROUTERS,
      «to» := macArr,
      option := opt,
      anycast_at := .Never }
  have hwf := solicitationSender_wellFormed inv
  have hsrc_ok : (q.nd.solicitationSender c).assigned (ip6Of src) ∨
      (_root_.Link.Nd.isUnspecified (ip6Of src) = true ∧ ¬ ∃ a, (q.nd.solicitationSender c).assigned a) := by
    by_cases h0 : src = 0#u128
    · right
      refine ⟨by rw [h0, ip6Of_zero]; rfl, ?_⟩
      rintro ⟨a, ha⟩
      have hff := (assigned_source_iff_assigned inv hsrc).2 h0 a
      change q.nd.assignedUnicast a = true at ha
      rw [hff] at ha; cases ha
    · exact Or.inl ((assigned_source_iff_assigned inv hsrc).1 h0)
  have hsrc_nl : _root_.Link.Nd.isLoopback (ip6Of src) = false := by
    rcases hsrc_ok with hass | ⟨hu, -⟩
    · exact (hwf.addresses_ok (ip6Of src) (Or.inl hass)).2.1
    · have h0 : src = 0#u128 := by rw [isUnspecified_ip6Of] at hu; simpa using hu
      rw [h0, isLoopback_ip6Of]; decide
  have hlen_msg : out.val.length = 14 + 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg := by
    rw [hlen]; dsimp only [msg, opt]
    by_cases h0 : src = 0#u128 <;>
      simp [h0, LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen]
  obtain ⟨out1, sl, back, sl1, icmp, r, hout1, hidx_sl, hsl1, hout'_len, hrdst, hrsrc, hrtag, hencEth⟩ :=
    ndwire_write_eth_parts_solicitation inv msg out .none s.address (fun _ => rfl) hlen_msg
      (fun _ => hmacArr_eq)
      (fun h => by dsimp only [msg, opt] at h; split at h <;> cases h)
      (by
        refine ⟨by change _root_.Link.Nd.isUnspecified (ip6Of nd.ALL_ROUTERS) = false; rw [ip6Of_allRouters]; decide,
          by change _root_.Link.Nd.isLoopback (ip6Of nd.ALL_ROUTERS) = false; rw [ip6Of_allRouters]; decide,
          hsrc_nl, ?_, ?_⟩
        · change 40 + (LinkNdEmitRfc.kindOf msg.header).fixedLen + optLen msg ≤ q.nd.vars.linkMtu
          rw [inv.vars_eq]; have := inv.mtu_bounds.1
          dsimp only [msg, opt]; split <;>
            simp [LinkNdEmitRfc.kindOf, _root_.Link.Nd.Kind.fixedLen, optLen] <;> omega
        · simp only [msg, LinkNdEmitRfc.bodyOf]
          refine ⟨hsrc_ok, fun hu => ?_, ip6Of_allRouters⟩
          have h0 : src = 0#u128 := by rw [isUnspecified_ip6Of] at hu; simpa using hu
          simp [optRawList, opt, h0, _root_.Link.Nd.hasOption])
  let out' := back sl1
  -- Execute remaining steps of `emit_rs`
  obtain ⟨sol1, hsol1, hsol1v⟩ := LinkStationSend.ok_of_spec
    (U8.add_spec (x := s.nd.solicitations) (y := 1#u8) (by scalar_tac))
  have hsol1_eq : sol1.val = s.nd.solicitations.val + 1 := hsol1v
  have hmax3 : nd.MAX_RTR_SOLICITATIONS = 3#u8 := by simp [LinkEffect.max_rtr_solicitations_eq]
  have hint4000 : nd.RTR_SOLICITATION_INTERVAL_MS = 4000#u64 := by
    simp [LinkEffect.rtr_solicitation_interval_ms_eq]
  obtain ⟨dl, hdl, hdlv, -⟩ := active_at_val (core.num.U64.saturating_add s.now nd.RTR_SOLICITATION_INTERVAL_MS)
  let answered : Bool := match s.nd.last_rs with | .Never => false | .At t => decide (t = s.now)
  have hanswered : when_is s.nd.last_rs s.now = ok answered := when_is_spec _ _
  let solAt' : U64 :=
    if (¬ answered) && (sol1 < nd.MAX_RTR_SOLICITATIONS) then dl else core.num.U64.MAX
  let s_mid : lm.State :=
    { s with nd := { s.nd with solicitations := sol1, solicit_at := solAt', last_rs := .At s.now } }
  obtain ⟨due', hdue', hdue'_bound, -⟩ := LinkLayerNdCore.next_due_spec s_mid inv.own_len_le
  let s' : lm.State :=
    { s with nd := { s.nd with solicitations := sol1, solicit_at := solAt', last_rs := .At s.now }, due := due' }
  have hrun : discovery.Link.emit_rs lm.mem s s.now out = ok (s', out') := by
    unfold discovery.Link.emit_rs
    rw [hsrc, Std.bind_ok]
    have hopt_ok : (if src = 0#u128 then ok ndwire.LinkOption.Nothing else ok ndwire.LinkOption.Source) = ok opt := by
      dsimp only [opt]; split <;> rfl
    have hsl1' : ndwire.write msg s.address sl = ok sl1 := hsl1
    rw [hopt_ok, Std.bind_ok, hmacArr, Std.bind_ok, hout1, Std.bind_ok, hidx_sl, bind_pair_ok,
        hsl1', Std.bind_ok, hanswered, Std.bind_ok, hsol1, Std.bind_ok]
    have hbranch : (if (¬ answered) && (sol1 < nd.MAX_RTR_SOLICITATIONS) then do
        let i2 ← lift (core.num.U64.saturating_add s.now nd.RTR_SOLICITATION_INTERVAL_MS)
        let i3 ← discovery.active_at i2
        ok (back sl1, i3)
      else ok (back sl1, core.num.U64.MAX)) = ok (back sl1, solAt') := by
      dsimp only [solAt']
      split <;> simp only [lift, Std.bind_ok, hdl]
    rw [hbranch, bind_pair_ok, hdue', Std.bind_ok]
  -- Prove `RsTimes s.nd.enabled_at.val (q.nd.rs ++ [s.now.val]) q.nd.ras`
  have hrs_le : ∀ t ∈ q.nd.rs, t ≤ s.now.val := by
    intro t ht
    by_cases hs0 : s.nd.solicitations = 0#u8
    · have hnil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by rw [inv.rs_len.1, hs0]; rfl)
      rw [hnil] at ht; cases ht
    · obtain ⟨l, -, hl_le, hl_all⟩ := inv.rs_last.2 hs0
      exact Nat.le_trans (hl_all t ht) hl_le
  -- An advertisement of this very millisecond is the one `answered` tells of
  have hras_lt_now : answered = false → ∀ a ∈ q.nd.ras, a < s.now.val := by
    intro unanswered a ha
    have ha_le := inv.rs_len.2.2 a ha
    by_cases hs0 : s.nd.solicitations = 0#u8
    · rcases hrs_time with ⟨-, hdel_le⟩ | ⟨hsne, -⟩
      · by_contra hnot
        obtain ⟨m, hm_at, ham, hm_le⟩ := inv.rs_last.1 hs0 a ha (by omega)
        have hm : m = s.now := UScalar.eq_of_val_eq (by omega)
        simp [answered, hm_at, hm] at unanswered
      · exact absurd hs0 hsne
    · obtain ⟨l, -, hl_le, hl_all⟩ := inv.rs_last.2 hs0
      have hlen_pos : 0 < q.nd.rs.length := by
        rw [inv.rs_len.1]
        have : s.nd.solicitations.val ≠ 0 := fun e => hs0 (UScalar.eq_of_val_eq e)
        omega
      cases hqrs : q.nd.rs with
      | nil => simp [hqrs] at hlen_pos
      | cons t0 rest =>
        have ht0_mem : t0 ∈ q.nd.rs := by rw [hqrs]; exact List.mem_cons_self ..
        have hnot := hras_no_after a ha t0 ht0_mem
        have ht0_le := hl_all t0 ht0_mem
        omega
  have hrs_times' : _root_.Link.Nd.Host.RsTimes s.nd.enabled_at.val (q.nd.rs ++ [s.now.val]) q.nd.ras := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, inv.rs_len.1,
        _root_.Link.Nd.Host.maxRtrSolicitations]
      omega
    · intro t ht
      rcases hrs_time with ⟨hs0, hdel_le⟩ | ⟨hsne, hlr_ok⟩
      · have hnil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by rw [inv.rs_len.1, hs0]; rfl)
        rw [hnil, List.nil_append, List.head?_cons] at ht
        cases ht
        exact hen_le
      · have hne_nil : q.nd.rs ≠ [] := fun e => by
          have := inv.rs_len.1; rw [e] at this
          exact hsne (UScalar.eq_of_val_eq (by simpa using this.symm))
        cases hqrs : q.nd.rs with
        | nil => exact absurd hqrs hne_nil
        | cons t0 rest =>
          rw [hqrs, List.cons_append, List.head?_cons] at ht
          cases ht
          exact hrs_times.2.1 t (by rw [hqrs]; simp)
    · rw [List.pairwise_append]
      refine ⟨hrs_times.2.2.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      rcases hrs_time with ⟨hs0, -⟩ | ⟨hsne, hlr_ok⟩
      · have hnil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by rw [inv.rs_len.1, hs0]; rfl)
        rw [hnil] at ha; cases ha
      · obtain ⟨l, hl_at, -, hl_all⟩ := inv.rs_last.2 hsne
        rw [hl_at] at hlr_ok
        have ha_le := hl_all a ha
        simp only [_root_.Link.Nd.Host.rtrSolicitationInterval]
        omega
    · intro s0 hs0 a ha s1 hs1 hle
      simp only [List.mem_append, List.mem_singleton] at hs0 hs1
      rcases hs0 with h0 | rfl
      · exact absurd hle (hras_no_after a ha s0 h0)
      · rcases hs1 with h1 | rfl
        · have := hrs_le s1 h1; omega
        · omega
  -- Build `Step.rs`
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  let q' : _root_.Link.Calls.State :=
    { q.at s.now.val with nd := { q.nd with rs := q.nd.rs ++ [s.now.val], missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.rs s.now.val (optRawList msg s.address)
        ⟨ip6Of src, ip6Of nd.ALL_ROUTERS, 255, [], 0, none⟩ icmp r
        (out'.val.map _root_.Link.ofWire)) q' :=
    LinkStep.rs_iff.mpr ⟨m, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, ipv6_on := inv.ipv6_enabled, rs_times := ⟨s.nd.enabled_at.val, Or.inl hq_en, hrs_times'⟩, dst_eq := ip6Of_allRouters, encodes := by simpa [msg, LinkNdEmitRfc.bodyOf] using hencEth, missed := hm, next := rfl }⟩
  -- Preserve `StateInv c s' q'`
  have hinv' : StateInv c s' q' := by
    have hq_at : q.at s.now.val = q := state_at_self inv.clock_eq
    have hq'_eq : q' = { q with nd := { q.nd with rs := q.nd.rs ++ [s.now.val], missedDeadline := m } } := by
      dsimp only [q']; rw [hq_at]
    rw [hq'_eq]
    refine
      (LinkStateFrame.inv_frame inv [.due, .ndSolicitations, .ndSolicitAt, .ndLastRs] [.ndRs, .ndMissedDeadline]
        (by frame_same [hs0])
        (by frame_same)
        (by
          state_frame_rest
          case owedNdRel =>
            obtain ⟨dropped, live, hperm, hdrop, hlive⟩ := inv.owed_nd_rel
            refine ⟨dropped, live, hperm, fun x hx => ?_,
              hlive.imp fun {o1 o2} h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned] using h⟩
            exact (hdrop x hx).imp_right (.imp_left fun hmd => hm.mpr (Or.inl hmd))
          case enabledInv =>
            exact ⟨(fun hno => by rw [hen_yes] at hno; cases hno), inv.enabled_inv.2⟩
          case rsLen =>
            dsimp only [s']; rw [List.length_append, List.length_singleton, inv.rs_len.1, hsol1_eq]
            exact ⟨rfl, by omega, inv.rs_len.2.2⟩
          case rsLast =>
            dsimp only [s']
            refine ⟨(fun h0 => by
                exfalso
                have : sol1.val = 0 := by rw [h0]; rfl
                omega),
              fun _ => ⟨s.now, rfl, le_refl _, fun t ht => ?_⟩⟩
            simp only [List.mem_append, List.mem_singleton] at ht
            rcases ht with hold | rfl
            · exact hrs_le t hold
            · exact le_refl _
          case rsSolicitAt =>
            intro planned
            have unanswered : answered = false := by
              by_contra told
              exact planned (by dsimp only [s', solAt']; simp [told])
            exact ⟨hen_yes, hrs_times', fun a ha t ht => by
                have ha_lt := hras_lt_now unanswered a ha
                simp only [List.mem_append, List.mem_singleton] at ht
                rcases ht with hold | rfl
                · exact hras_no_after a ha t hold
                · omega⟩
          case rsAsked =>
            intro _ h0
            have : sol1.val = 0 := by rw [show sol1 = 0#u8 from h0]; rfl
            omega
          case dueBoundFld =>
            exact hdue'_bound))
  exact ⟨s', out', optRawList msg s.address, ⟨ip6Of src, ip6Of nd.ALL_ROUTERS, 255, [], 0, none⟩, icmp, r, q', { run := hrun,
                                                                                                                 out_len := hout'_len,
                                                                                                                 step := hstep,
                                                                                                                 inv := hinv' }⟩

end LinkLayerNdWire
