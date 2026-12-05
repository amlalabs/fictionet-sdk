import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.OweNd
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Recv.SolicitedDrop
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NoActions

/-! # Link layer Neighbor Discovery receive path

This file: `solicited_assigned_branch`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerNdRecv

/-- What `solicited_assigned_branch` gives about `s'`, `es`, `q'`. -/
structure SolicitedAssignedBranchPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (env : ndwire.Envelope) (target : U128) (slla : Option (Std.Array U8 6#usize)) (o : nd.Own) (dropPending : Bool) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : (do
      let before ← nd.Nd.entry Mem s.nd env.source
      let after1 ← nd.ns_learn env.source slla before
      if s.owed_len = 8#usize then do
        let (accepted, initial) ← discovery.Link.replace_pending_reply Mem s env.source after1
        if accepted then do
          let applied ← discovery.Link.apply6 Mem initial s.now env.source after1 nd.NO_ACTIONS discovery.Confirmed.No
          assignedReply applied s.now env target o.anycast false
        else ok initial
      else do
        let applied ← discovery.Link.apply6 Mem s s.now env.source after1 nd.NO_ACTIONS discovery.Confirmed.No
        assignedReply applied s.now env target o.anycast dropPending) = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_eq : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  clean : (∀ e ∈ es, IsRecvCleanEv s.now.val e)
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'

theorem solicited_assigned_branch {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (env : ndwire.Envelope) (target : U128)
    (slla : Option (Std.Array U8 6#usize)) (os : List _root_.Link.Nd.Option')
    (idx : Usize) (o : nd.Own)
    (dropPending : Bool)
    (admission : s.owed_len.val < 8 ∨
      dropPending = true ∧ s.owed_len.val = 8 ∧ ∀ (before learned : Option nd.Entry),
        nd.Nd.entry Mem s.nd env.source = ok before →
        nd.ns_learn env.source slla before = ok learned →
        ∃ initial, discovery.Link.replace_pending_reply Mem s env.source learned = ok (true, initial))
    (hquiesc : TimersQuiescent s)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hip_src : ip.src = ip6Of env.source)
    (hip_dst : ip.dst = ip6Of env.destination)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.Receives (q.nd.rx s.now.val) ip icmp (.accept (.ns (ip6Of target)) os))
    (hslla : slla.map macOf = _root_.Link.Calls.slla os)
    (hlt_val : idx.val < s.nd.own_len.val)
    (ho : s.nd.own.val[idx.val]? = some o)
    (ho_addr : o.address = target)
    (host : o.state = .Assigned) :
    ∃ s' es q', SolicitedAssignedBranchPost c s q b env target slla o dropPending s' es q' := by
  obtain ⟨hns_typ, hns_cb, hns_tar, _⟩ := receives_accept_ns hrec
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline <;> simp [hm0_mono, *]
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  have hsrc_nlb : env.source ≠ 1#u128 := (ip6Of_not_loopback_iff env.source).mp (hip_src ▸ hnlb)
  have hsrc_nm : env.source.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff env.source).mp (hip_src ▸ hnmc)
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.1 host
  have hass_any : ∃ a, q.nd.assigned a = true := ⟨ip6Of target, hta.2⟩
  -- Step 1: `entry`, `ns_learn`, `apply6`
  obtain ⟨before, hbefore_ok, hbefore_eq⟩ := deps.entry_spec s.nd env.source
  have hbefore_map : before.map readEntry = q.nd.cache (ip6Of env.source) := by
    rw [hbefore_eq, inv.cache_eq]
    cases (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of env.source))) with
    | none => rfl
    | some nb => cases h : nb.failed <;> simp [h]
  obtain ⟨after, hns_ok, hns_eq⟩ := ns_learn_ok env.source slla before
  rw [hbefore_map, hslla] at hns_eq
  have hafter_nz : after.isSome → env.source ≠ 0#u128 ∧ env.source.val / 2 ^ 120 ≠ 0xff := by
    intro hsome
    refine ⟨?_, hsrc_nm⟩
    intro h0
    have hnone : q.nd.cache (ip6Of 0#u128) = none := by
      rw [inv.cache_eq]
      have hf : s.nd.cache.val.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = ip6Of 0#u128)) = none := by
        rw [List.find?_eq_none]
        intro nb _ h; simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h
        exact h.1 (ip6Of_inj h.2)
      rw [hf]; rfl
    rw [h0, hnone, ip6Of_zero] at hns_eq
    simp only [_root_.Link.Nd.Host.nsLearn, ↓reduceIte] at hns_eq
    cases h : after <;> simp [h] at hsome hns_eq
  have hafter_reach : ∀ en, after = some en → en.reach = .Stale ∨
      ∃ en0, (s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of env.source))).bind
        (fun nb => if nb.failed then none else some nb.entry) = some en0 ∧
        en0.reach = en.reach := by
    intro en ha
    rw [ha, ← hbefore_map] at hns_eq
    have h1 : (readEntry en).reach = .stale ∨ ∃ en0, before = some en0 ∧ (readEntry en0).reach = (readEntry en).reach := by
      unfold _root_.Link.Nd.Host.nsLearn at hns_eq
      by_cases h0 : ip6Of env.source = _root_.Link.Nd.unspecified
      · simp only [h0, ↓reduceIte] at hns_eq
        cases hb : before with
        | none => rw [hb] at hns_eq; simp at hns_eq
        | some en0 => rw [hb] at hns_eq; simp at hns_eq; exact Or.inr ⟨en0, rfl, congrArg _root_.Link.Nd.Host.Entry.reach hns_eq.symm⟩
      · simp only [h0, ↓reduceIte] at hns_eq
        cases hs : _root_.Link.Calls.slla os with
        | none =>
          rw [hs] at hns_eq
          cases hb : before with
          | none => rw [hb] at hns_eq; simp at hns_eq
          | some en0 => rw [hb] at hns_eq; simp at hns_eq; exact Or.inr ⟨en0, rfl, congrArg _root_.Link.Nd.Host.Entry.reach hns_eq.symm⟩
        | some m =>
          rw [hs] at hns_eq
          cases hb : before with
          | none => rw [hb] at hns_eq; simp at hns_eq; rw [hns_eq]; exact Or.inl rfl
          | some en0 =>
            rw [hb] at hns_eq; simp only [Option.map_some] at hns_eq
            split at hns_eq
            · exact Or.inr ⟨en0, rfl, congrArg _root_.Link.Nd.Host.Entry.reach (Option.some.inj hns_eq).symm⟩
            · rw [Option.some.inj hns_eq]; exact Or.inl rfl
    have hreach_inj : ∀ r1 r2 : nd.Reach, readReach r1 = readReach r2 → r1 = r2 := by
      intro r1 r2 h; cases r1 <;> cases r2 <;> simp [readReach] at h <;> rfl
    rcases h1 with hst | ⟨en0, hb0, hreq⟩
    · exact Or.inl (hreach_inj en.reach .Stale hst)
    · exact Or.inr ⟨en0, by rw [← hbefore_eq, hb0], hreach_inj en0.reach en.reach hreq⟩
  have inv_m0 : StateInv c s { q with nd := { q.nd with missedDeadline := m0 } } :=
    inv.with_missedDeadline m0 hm0_mono
  obtain ⟨s1, es1, q1, happ_ok, hs1_eq, hs1_noact, hrun1, hkind1, inv1⟩ :=
    deps.apply6_spec inv_m0 (fun h => hm0.mpr (Or.inr h)) env.source after nd.NO_ACTIONS .No
      hafter_nz (fun _ _ _ => hsrc_nlb)
      (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])
      (active_existing_of_find (fun en ha => (hafter_reach en ha).elim Or.inl (fun h => Or.inr (Or.inr h))))
      (fun _ _ _ => rfl)
  obtain ⟨-, -, -, -, -, hs1_owed_le, hs1_quiesc_fn⟩ := hs1_noact rfl
  have hquiesc1 : TimersQuiescent s1 := hs1_quiesc_fn hquiesc hafter_reach
  have hs1_f : s1.address = s.address ∧ s1.now = s.now ∧ s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hq1_own : q1.nd.own = q.nd.own := by
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es, (∃ a, e = .collect s.now.val a) ∨ (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act)) →
        qb.nd.own = qa.nd.own := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; rfl
      | snoc _ hst ih =>
        have hp := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | ⟨act, rfl⟩
        · replace hst := LinkStep.collect_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
        · replace hst := LinkStep.nsUnsendable_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
    simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setObservedEntry,
      _root_.Link.Calls.NdState.setEntry] using haux hrun1 hkind1
  -- Step 2: `na_reply`
  obtain ⟨reply, hrep_ok, hrep_eq⟩ :=
    na_reply_ok false s1.address env.source env.destination target o.anycast false true
  have splice :
      (if s.owed_len = 8#usize then do
        let (accepted, initial) ← discovery.Link.replace_pending_reply Mem s env.source after
        if accepted then do
          let applied ← discovery.Link.apply6 Mem initial s.now env.source after nd.NO_ACTIONS discovery.Confirmed.No
          assignedReply applied s.now env target o.anycast false
        else ok initial
      else do
        let applied ← discovery.Link.apply6 Mem s s.now env.source after nd.NO_ACTIONS discovery.Confirmed.No
        assignedReply applied s.now env target o.anycast dropPending) =
          assignedReply s1 s.now env target o.anycast dropPending ∧
      (s1.owed_len.val < 8 ∨
        dropPending = true ∧
        reply.destination ≠ nd.ALL_NODES ∧ nd.Nd.resolved Mem s1.nd reply.destination = ok none ∧
        ∃ removed, discovery.Link.drop_oldest_unresolved Mem s1 reply.destination = ok removed ∧
          removed.owed_len.val < 8) := by
    rcases admission with room | ⟨hdp_t, full, pending⟩
    · have notFull : s.owed_len ≠ 8#usize := by
        intro h
        have : s.owed_len.val = 8 := by rw [h]; rfl
        omega
      exact ⟨by simp only [notFull, ↓reduceIte, happ_ok, Std.bind_ok], Or.inl (by omega)⟩
    · subst hdp_t
      obtain ⟨initial, hinitial⟩ := pending before after hbefore_ok hns_ok
      have fullNative : s.owed_len = 8#usize := UScalar.eq_of_val_eq full
      obtain ⟨localAddress, localRun, _, unavailable⟩ := LinkLayerNdCore.assigned_source_spec s.nd inv.own_len_le
        (fun i inside row atIndex => (inv.own_nonzero i inside row atIndex).1)
      have localNonzero : localAddress ≠ 0#u128 := by
        intro zero
        obtain ⟨saved, lookup, member⟩ := own_take_getElem_of_lt hlt_val inv.own_len_le
        have same : saved = o := Option.some.inj (lookup.symm.trans ho)
        subst saved
        exact unavailable zero o member host
      obtain ⟨nonzero, unresolved, removed, hdrop, room, fields, happlied⟩ :=
        replace_pending_reply_apply inv env.source slla before after hsrc_nm hsrc_nlb
          ⟨localAddress, localRun, localNonzero⟩ full hbefore_ok hns_ok hinitial happ_ok
      have destination := na_reply_nonzero_destination nonzero hrep_ok
      have notGroup : reply.destination ≠ nd.ALL_NODES := by
        intro all
        have multicast : _root_.Link.Nd.isMulticast (ip6Of nd.ALL_NODES) = true := by
          rw [ip6Of_allNodes]
          decide
        rw [← all, destination, ← hip_src, hnmc] at multicast
        cases multicast
      have sourceNotGroup : env.source ≠ nd.ALL_NODES := destination ▸ notGroup
      have haddress : removed.address = s1.address := by rw [fields]; rfl
      have hnd : removed.nd = s1.nd := by rw [fields]; rfl
      refine ⟨?_, Or.inr ⟨rfl, notGroup, by rwa [destination], removed, by rwa [destination], room⟩⟩
      simp only [fullNative, ↓reduceIte, hinitial, bind_ok_pair, Std.bind_ok, uncurry_apply_pair,
        happlied, assignedReply, haddress, hrep_ok, notGroup, sourceNotGroup, hnd, destination,
        unresolved, hdrop, Bool.false_eq_true]
  let sol : _root_.Link.Calls.Solicited := ⟨s.now.val, ip, icmp, ip6Of target⟩
  have hanyc_eq : (q.nd.own.any fun x => x.address == ip6Of target && x.anycast) = o.anycast := by
    rw [Bool.eq_iff_iff, inv.own_eq]
    simp only [List.any_eq_true, List.mem_filterMap, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨x, ⟨o2, ho2m, ho2f⟩, hxa, hxany⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho2m
      have hj' : j < s.nd.own_len.val := by
        have := inv.own_len_le
        rw [List.length_take, s.nd.own.property] at hj; omega
      have hg2 : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
        rw [List.getElem_take, List.getElem?_eq_getElem (by rw [hlen4]; have := inv.own_len_le; omega)]
      cases hst2 : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).state with
      | Duplicate => rw [hst2] at ho2f; cases ho2f
      | Tentative =>
        rw [hst2] at ho2f; cases ho2f
        have hij := own_nodup_unique inv.own_nodup inv.own_len_le hj' hlt_val hg2 ho (ip6Of_inj (hxa.trans (by rw [ho_addr])))
        subst hij; rw [ho] at hg2; cases hg2; exact hxany
      | Assigned =>
        rw [hst2] at ho2f; cases ho2f
        have hij := own_nodup_unique inv.own_nodup inv.own_len_le hj' hlt_val hg2 ho (ip6Of_inj (hxa.trans (by rw [ho_addr])))
        subst hij; rw [ho] at hg2; cases hg2; exact hxany
    · intro hoa
      obtain ⟨o', hg', hm'⟩ := own_take_getElem_of_lt hlt_val inv.own_len_le
      rw [ho] at hg'; cases hg'
      refine ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ⟨o, hm', by simp [host]⟩,
        by rw [ho_addr], hoa⟩
  let opt : ndwire.LinkOption := if reply.tlla.isSome then .Target else .Nothing
  let anyc_at : When := if o.anycast then .At s.now else .Never
  let mkOut : Std.Array U8 6#usize → ndwire.TargetLink → ndwire.NdOut := fun to1 tl =>
    { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
      source := target
      destination := reply.destination
      «to» := to1
      option := opt
      anycast_at := anyc_at
      target_link := tl }
  have hopt_ok : (if core.option.Option.is_some reply.tlla then ok ndwire.LinkOption.Target
      else ok ndwire.LinkOption.Nothing) = ok opt := by
    cases h : reply.tlla <;> simp [opt, h, core.option.Option.is_some]
  -- The owed advertisement and the whole run, once the state `sx` before `owe_nd` is reached.
  let q_app0 : _root_.Link.Calls.State :=
    { q with nd :=
        (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.setObservedEntry s.now.val (ip6Of env.source)
          (after.map readEntry) false) }
  let lift : _root_.Link.Calls.State → _root_.Link.Calls.State := fun x =>
    { x with nd := { x.nd with owedNa := x.nd.owedNa ++ [sol] } }
  have hstep_nd : _root_.Link.Calls.Step c q
      (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) (lift q_app0) := by
    let n_nd : _root_.Link.Calls.NdState :=
      { (q.nd.setObservedEntry s.now.val ip.src (_root_.Link.Nd.Host.nsLearn ip.src (_root_.Link.Calls.slla os) (q.nd.cache ip.src)) false) with
        owedNa := q.nd.owedNa ++ [sol] }
    refine LinkStep.nd_iff.mpr ⟨m0,
      { clock_le := by rw [inv.clock_eq]
        ethernet := inv.bareIp_false
        carries := hcarries
        recognized := hrecog
        receives := ?_
        missed := hm0
        outcome := ⟨n_nd, ?_, ?_, ?_⟩ }⟩
    · simp only [hcond_nd, and_self, ↓reduceIte]; exact hrec
    · simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, ↓reduceIte]; rfl
    · simp [n_nd, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry]
    · simp only [lift, q_app0, hqat, _root_.Link.Calls.NdState.tentative, hta.1,
        Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simp [n_nd, hip_src, hns_eq, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
  have hkind1' : ∀ e ∈ es1,
      (∃ a, e = .collect s.now.val a) ∨
      (∃ a act, e = .nsUnsendable s.now.val a act) ∨
      (∃ a, e = .resolve s.now.val a) ∨
      (∃ s0, e = .dropUnresolvedNa s.now.val s0) := by
    intro e he
    rcases hkind1 e he with ⟨a, rfl⟩ | ⟨act, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr (Or.inl ⟨ip6Of env.source, act, rfl⟩)
  have hrun1_lift : Machines.Rfc.Runs (fun x => x = lift q_app0) (_root_.Link.Calls.Step c) es1 (lift q1) :=
    lift_runs_append_sol (q₁ := q_app0) (q₂ := q1) sol rfl (by simpa [q_app0, _root_.Link.Calls.NdState.act] using hrun1) hkind1'
  have hfin : ∀ (sx : ArrayLink) (qx : _root_.Link.Calls.State) (es_mid : List _root_.Link.Calls.Ev)
      (to1 : Std.Array U8 6#usize) (tl : ndwire.TargetLink),
      sx.address = s.address → sx.now = s.now → sx.owed_len.val < 8 →
      RsFieldsPreserved s1 sx → qx.nd.own = q.nd.own →
      Machines.Rfc.Runs (fun x => x = lift q1) (_root_.Link.Calls.Step c) es_mid (lift qx) →
      (∀ e ∈ es_mid,
        (∃ a, e = .collect s.now.val a) ∨ (∃ a, e = .resolve s.now.val a) ∨
        (∃ s0, e = .dropUnresolvedNa s.now.val s0)) →
      StateInv c sx qx →
      (match tl with
       | .Known =>
           if _root_.Link.Nd.isMulticast (ip6Of reply.destination) then
             macOf to1 = _root_.Link.Nd.multicastMac (ip6Of reply.destination)
           else
             ∀ en, qx.nd.cache (ip6Of reply.destination) = some en → en.reach ≠ .incomplete →
               en.linkAddr = some (macOf to1)
       | .Resolve =>
           _root_.Link.Nd.isMulticast (ip6Of reply.destination) = false ∧
           (qx.nd.cache (ip6Of reply.destination)).all (·.reach == .incomplete) = true) →
      ∃ s3, discovery.Link.owe_nd Mem sx (mkOut to1 tl) = ok (true, s3) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
          ([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)) (lift qx) ∧
        (([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)).flatMap
          (_root_.Link.Calls.rfc c).below = [.frame b]) ∧
        (([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)).flatMap
          (_root_.Link.Calls.rfc c).above = []) ∧
        (([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)).flatMap
          (_root_.Link.Calls.rfc c).up = []) ∧
        (([_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid)).flatMap
          (_root_.Link.Calls.rfc c).down = []) ∧
        (∀ e ∈ [_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid),
          (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
        (∀ e ∈ [_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false] ++ (es1 ++ es_mid),
          IsRecvCleanEv s.now.val e) ∧
        RsFieldsPreserved s s3 ∧
        StateInv c s3 (lift qx) := by
    intro sx qx es_mid to1 tl hsx_addr hsx_now hsx_len hrs1x hqx_own hrun_mid hkind_mid invx htl_rel
    have hrep_qx : _root_.Link.Nd.Host.naReply false (macOf sx.address) sol.ip.src sol.ip.dst sol.target
          (qx.nd.own.any fun x => x.address == sol.target && x.anycast) false true =
        ⟨ip6Of reply.destination, reply.router, reply.solicited, reply.overrides, ip6Of reply.target,
          reply.tlla.map macOf⟩ := by
      rw [hqx_own, hsx_addr, ← hs1_f.1]
      simpa [sol, hip_src, hip_dst, hanyc_eq] using hrep_eq.symm
    have hna_rel : NdNaRel c qx sx.address (mkOut to1 tl) sol := by
      have hanycx : ndNaAnycastOf qx.nd.own sol = o.anycast := by
        simp only [ndNaAnycastOf, hqx_own]; exact hanyc_eq
      have hrepx : ndNaReplyOf qx.nd.own sx.address sol =
          { destination := ip6Of reply.destination
            router := reply.router
            solicited := reply.solicited
            override := reply.overrides
            target := ip6Of reply.target
            tlla := reply.tlla.map macOf } := by
        simpa only [ndNaReplyOf, ndNaAnycastOf] using hrep_qx
      have hnz_o := inv.own_nonzero idx.val hlt_val o ho
      have htar_nz : _root_.Link.Nd.isUnspecified (ip6Of target) = false :=
        (ip6Of_ne_zero_iff target).mpr (ho_addr ▸ hnz_o.1)
      have htar_nm : _root_.Link.Nd.isMulticast (ip6Of target) = false :=
        (ip6Of_not_multicast_iff target).mpr (ho_addr ▸ hnz_o.2.2)
      have hassx : qx.nd.assigned (ip6Of target) = true := by
        unfold _root_.Link.Calls.NdState.assigned; rw [hqx_own]; exact hta.2
      exact {
        received_le := by rw [invx.clock_eq, hsx_now]
        header_source := ⟨target, rfl, by rw [hrepx], rfl⟩
        destination_eq := by rw [hrepx]
        option_eq := by rw [hrepx]; cases ht : reply.tlla <;> simp [mkOut, opt, ht]
        target_link_ok := by rw [hrepx]; exact htl_rel
        anycast_at_ok := by
          rw [hanycx]
          cases ho_a : o.anycast with
          | true => simp [mkOut, anyc_at, ho_a, sol]
          | false => simp [mkOut, anyc_at, ho_a]
        target_assigned := hassx
        target_nonmcast := htar_nm
        target_nonzero := htar_nz
        src_nonloopback := hnlb
        src_nonmcast := hnmc
        icmp_type := hns_typ
        icmp_valid := hns_cb
        icmp_target := hns_tar }
    obtain ⟨s3, howe_nd_ok, hs3_eq, inv3⟩ := owe_nd_spec deps invx (mkOut to1 tl) sol hsx_len hna_rel
    have hkind_all : ∀ e ∈ es1 ++ es_mid,
        (∃ a, e = .collect s.now.val a) ∨
        (∃ a act, e = .nsUnsendable s.now.val a act) ∨
        (∃ a, e = .resolve s.now.val a) ∨
        (∃ s0, e = .dropUnresolvedNa s.now.val s0) := by
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact hkind1' e h1
      · rcases hkind_mid e h2 with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨s0, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨s0, rfl⟩))
    have hsil_all : ∀ e ∈ es1 ++ es_mid, SilentAt c s.now.val e := by
      intro e he
      rcases hkind_all e he with ⟨a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨a, rfl⟩ | ⟨s0, rfl⟩
      · exact nd_step_silent_of_collect
      · exact nd_step_silent_of_nsUnsendable
      · exact nd_step_silent_of_resolve
      · exact nd_step_silent_of_dropUnresolvedNa
    refine ⟨s3, howe_nd_ok,
      runs_append (runs_single hstep_nd) (runs_append hrun1_lift hrun_mid),
      by rw [List.flatMap_append, flatMap_silent_below hsil_all]; rfl,
      by rw [List.flatMap_append, flatMap_silent_above hsil_all]; rfl,
      by rw [List.flatMap_append, flatMap_silent_up hsil_all]; rfl,
      by rw [List.flatMap_append, flatMap_silent_down hsil_all]; rfl, ?_, ?_,
      rsFieldsPreserved_trans (by rw [hs1_eq]; exact rsFieldsPreserved_refl s)
        (rsFieldsPreserved_trans hrs1x (by rw [hs3_eq]; exact rsFieldsPreserved_refl sx)), inv3⟩
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
      · exact (hsil_all e h2).time_eq
    · intro e he
      rcases List.mem_append.mp he with h1 | h2
      · simp only [List.mem_singleton] at h1; subst h1; rfl
      · rcases hkind_all e h2 with ⟨a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨a, rfl⟩ | ⟨s0, rfl⟩ <;> rfl
  -- `owe_nd` on either anycast branch.
  have howe_branch : ∀ (sx s3 : ArrayLink) (to1 : Std.Array U8 6#usize) (tl : ndwire.TargetLink),
      discovery.Link.owe_nd Mem sx (mkOut to1 tl) = ok (true, s3) →
      (if o.anycast then do
          let (_, self2) ← discovery.Link.owe_nd Mem sx
            { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
              source := target, destination := reply.destination, «to» := to1, option := opt,
              anycast_at := .At s.now, target_link := tl }
          ok self2
        else do
          let (_, self2) ← discovery.Link.owe_nd Mem sx
            { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
              source := target, destination := reply.destination, «to» := to1, option := opt,
              anycast_at := .Never, target_link := tl }
          ok self2) = ok s3 := by
    intro sx s3 to1 tl howe
    cases hoa : o.anycast with
    | true =>
      simp only [↓reduceIte]
      have h1 : discovery.Link.owe_nd Mem sx
          { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
            source := target, destination := reply.destination, «to» := to1, option := opt,
            anycast_at := .At s.now, target_link := tl } = ok (true, s3) := by
        simpa [mkOut, anyc_at, hoa] using howe
      rw [h1, bind_ok_pair]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : discovery.Link.owe_nd Mem sx
          { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
            source := target, destination := reply.destination, «to» := to1, option := opt,
            anycast_at := .Never, target_link := tl } = ok (true, s3) := by
        simpa [mkOut, anyc_at, hoa] using howe
      rw [h1, bind_ok_pair]
  have afterAdmission := splice.2
  by_cases hall : reply.destination = nd.ALL_NODES
  · have hs1_len : s1.owed_len.val < 8 :=
      afterAdmission.resolve_right (fun rejected => rejected.2.1 hall)
    obtain ⟨m_grp, hm_grp, hm_mac⟩ := deps.group_link_spec nd.ALL_NODES
    have hmc_all : _root_.Link.Nd.isMulticast (ip6Of nd.ALL_NODES) = true := by
      rw [ip6Of_allNodes]; decide
    obtain ⟨s3, howe, hrun, hb, ha, hu, hd, htm, hcl, hrs, inv3⟩ :=
      hfin s1 q1 [] m_grp .Known hs1_f.1 hs1_f.2.1 hs1_len (rsFieldsPreserved_refl s1) hq1_own (.nil rfl)
        (fun _ h => by cases h) inv1 (by simp [hall, hmc_all, hm_mac])
    refine ⟨s3, _, _, {
      run := ?_, runs := hrun, below_eq := hb, above_nil := ha, up_nil := hu,
      down_nil := hd, time_ok := htm, clean := hcl, preserved := hrs, inv := inv3 }⟩
    rw [hbefore_ok, Std.bind_ok, hns_ok, Std.bind_ok, splice.1]
    unfold assignedReply
    rw [hrep_ok, Std.bind_ok]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    simp only [hm_grp, bind_ok_triple, Std.bind_ok, uncurry_apply_pair, hopt_ok]
    exact howe_branch s1 s3 m_grp .Known howe
  · have hsrc_nz : ip6Of env.source ≠ _root_.Link.Nd.unspecified := by
      intro h0
      have h1 : ip6Of reply.destination =
          (_root_.Link.Nd.Host.naReply false (macOf s1.address) (ip6Of env.source)
            (ip6Of env.destination) (ip6Of target) o.anycast false true).destination :=
        congrArg _root_.Link.Nd.Host.Reply.destination hrep_eq
      unfold _root_.Link.Nd.Host.naReply at h1
      simp only [h0, _root_.Link.Nd.isUnspecified, beq_self_eq_true, ↓reduceIte] at h1
      rw [← ip6Of_allNodes] at h1
      exact hall (ip6Of_inj h1)
    have hdst_eq_src : reply.destination = env.source := by
      have h1 : ip6Of reply.destination =
          (_root_.Link.Nd.Host.naReply false (macOf s1.address) (ip6Of env.source)
            (ip6Of env.destination) (ip6Of target) o.anycast false true).destination :=
        congrArg _root_.Link.Nd.Host.Reply.destination hrep_eq
      unfold _root_.Link.Nd.Host.naReply at h1
      simp only [_root_.Link.Nd.isUnspecified, beq_iff_eq, hsrc_nz, ↓reduceIte] at h1
      exact ip6Of_inj h1
    have hdst_nm : _root_.Link.Nd.isMulticast (ip6Of reply.destination) = false := by
      rw [hdst_eq_src, ← hip_src]; exact hnmc
    obtain ⟨ores, hres_ok, hres_eq⟩ := deps.resolved_spec s1.nd reply.destination
    cases ores with
    | some link =>
      have hs1_len : s1.owed_len.val < 8 := afterAdmission.resolve_right (fun rejected => by
        have same := Result.ok_injective (hres_ok.symm.trans rejected.2.2.1)
        cases same)
      have hrel : ∀ en, q1.nd.cache (ip6Of reply.destination) = some en → en.reach ≠ .incomplete →
          en.linkAddr = some (macOf link) := by
        intro en hen hne_inc
        rw [inv1.cache_eq] at hen
        cases hf : s1.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of reply.destination)) with
        | none => rw [hf] at hen; cases hen
        | some nb =>
          rw [hf] at hen hres_eq
          simp only [Option.bind_some] at hen hres_eq
          cases hfl : nb.failed
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hen hres_eq
            cases hr : nb.entry.reach <;> simp [hr] at hres_eq
            all_goals (cases hres_eq; rw [← hen]; simp [readEntry, hr])
          · simp [hfl] at hen
      obtain ⟨s3, howe, hrun, hb, ha, hu, hd, htm, hcl, hrs, inv3⟩ :=
        hfin s1 q1 [] link .Known hs1_f.1 hs1_f.2.1 hs1_len (rsFieldsPreserved_refl s1) hq1_own (.nil rfl)
          (fun _ h => by cases h) inv1 (by simp only [hdst_nm, Bool.false_eq_true, ↓reduceIte]; exact hrel)
      refine ⟨s3, _, _, {
        run := ?_, runs := hrun, below_eq := hb, above_nil := ha, up_nil := hu,
        down_nil := hd, time_ok := htm, clean := hcl, preserved := hrs, inv := inv3 }⟩
      rw [hbefore_ok, Std.bind_ok, hns_ok, Std.bind_ok, splice.1]
      unfold assignedReply
      rw [hrep_ok, Std.bind_ok]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
      rw [hres_ok, Std.bind_ok]
      simp only [bind_ok_triple, Std.bind_ok, uncurry_apply_pair, hopt_ok]
      exact howe_branch s1 s3 link .Known howe
    | none =>
      have hall_inc1 : (q1.nd.cache (ip6Of reply.destination)).all (·.reach == .incomplete) = true := by
        rw [inv1.cache_eq]
        cases hf : s1.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of reply.destination)) with
        | none => rfl
        | some nb =>
          rw [hf] at hres_eq; simp only [Option.bind_some] at hres_eq
          cases hfl : nb.failed
          · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hres_eq
            cases hr : nb.entry.reach <;> simp [hr] at hres_eq
            simp [hfl, readEntry, hr, readReach]
          · simp [hfl]
      have hsol_src : sol.ip.src = ip6Of reply.destination := by
        show ip.src = _; rw [hip_src, hdst_eq_src]
      have hsol_unsp : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
        show _root_.Link.Nd.isUnspecified ip.src = false
        rw [hip_src]
        exact (ip6Of_ne_zero_iff env.source).mpr (fun h0 => hsrc_nz (by rw [h0, ip6Of_zero]))
      obtain ⟨s2, q2, es_d, hdrop_ok, hs2_eq, hs2_room, hq2_own, hq2_cache, hrun_d, hkind_d, inv2⟩ :
          ∃ s2 q2 es_d,
            (if dropPending = true then discovery.Link.drop_oldest_unresolved Mem s1 reply.destination else ok s1) = ok s2 ∧
            s2 = { s1 with owed := s2.owed, owed_start := s2.owed_start, owed_len := s2.owed_len } ∧
            s2.owed_len.val < 8 ∧
            q2.nd.own = q1.nd.own ∧ q2.nd.cache = q1.nd.cache ∧
            Machines.Rfc.Runs (fun x => x = lift q1) (_root_.Link.Calls.Step c) es_d (lift q2) ∧
            (∀ e ∈ es_d, ∃ s0, e = .dropUnresolvedNa s1.now.val s0) ∧
            StateInv c s2 q2 := by
        cases dropPending with
        | false =>
          have hs1_lt8 : s1.owed_len.val < 8 := afterAdmission.resolve_right (fun r => by cases r.1)
          exact ⟨s1, q1, [], by simp, rfl, hs1_lt8, rfl, rfl, .nil rfl, by simp, inv1⟩
        | true =>
          obtain ⟨s2, q2, es_d, hdrop_ok, hs2_eq, hs2_len, hq2_own, hq2_cache, hrun_d, hkind_d, inv2⟩ :=
            solicited_drop_part deps inv1 reply.destination sol (by rw [hs1_f.2.1])
              hsol_unsp (by rw [hsol_src]; exact hall_inc1)
          have hs2_room : s2.owed_len.val < 8 := by
            rcases afterAdmission with room | ⟨_, _, _, removed, removal, room⟩
            · omega
            · have same := Result.ok_injective (hdrop_ok.symm.trans removal)
              rwa [same]
          exact ⟨s2, q2, es_d, by simpa using hdrop_ok, hs2_eq, hs2_room, hq2_own, hq2_cache, hrun_d, hkind_d, inv2⟩
      have hs2_f : s2.address = s.address ∧ s2.now = s.now ∧ s2.nd = s1.nd := by
        rw [hs2_eq]; exact ⟨hs1_f.1, hs1_f.2.1, rfl⟩
      have hquiesc2 : TimersQuiescent s2 := by rw [hs2_eq]; exact hquiesc1
      have hass_q2 : ∃ a, q2.nd.assigned a = true := by
        obtain ⟨a, ha⟩ := hass_any
        exact ⟨a, by unfold _root_.Link.Calls.NdState.assigned at ha ⊢; rw [hq2_own, hq1_own]; exact ha⟩
      obtain ⟨s3, es3, q3, hres6_ok, hs3_eq, hs3_sol, hrun3, hkind3, hall_inc3, inv3⟩ :=
        deps.resolve6_spec inv2 hquiesc2 hass_q2 reply.destination (by rw [hq2_cache]; exact hall_inc1)
      have hres6_ok' : discovery.Link.resolve6 Mem s2 s.now reply.destination = ok s3 :=
        hs2_f.2.1 ▸ hres6_ok
      have hs3_f : s3.address = s.address ∧ s3.now = s.now ∧ s3.owed = s2.owed ∧
          s3.owed_start = s2.owed_start ∧ s3.owed_len = s2.owed_len := by
        rw [hs3_eq]; exact ⟨hs2_f.1, hs2_f.2.1, rfl, rfl, rfl⟩
      have hq3_own : q3.nd.own = q.nd.own := by
        have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
            Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
            (∀ e ∈ es, (∃ a, e = .collect s2.now.val a) ∨ e = .resolve s2.now.val (ip6Of reply.destination)) →
            qb.nd.own = qa.nd.own := by
          intro qa qb es hr hk
          induction hr with
          | nil h => subst h; rfl
          | snoc _ hst ih =>
            have hp := ih (fun e he => hk e (List.mem_append_left _ he))
            rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with ⟨a, rfl⟩ | rfl
            · replace hst := LinkStep.collect_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; obtain rfl := hst.next; exact hp
            · replace hst := LinkStep.resolve_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
        exact (haux hrun3 hkind3).trans (hq2_own.trans hq1_own)
      have hkind3' : ∀ e ∈ es3,
          (∃ a, e = .collect s.now.val a) ∨
          (∃ a act, e = .nsUnsendable s.now.val a act) ∨
          (∃ a, e = .resolve s.now.val a) ∨
          (∃ s0, e = .dropUnresolvedNa s.now.val s0) := by
        intro e he
        rcases hkind3 e he with ⟨a, rfl⟩ | rfl
        · exact Or.inl ⟨a, by rw [hs2_f.2.1]⟩
        · exact Or.inr (Or.inr (Or.inl ⟨ip6Of reply.destination, by rw [hs2_f.2.1]⟩))
      have hrun3_lift : Machines.Rfc.Runs (fun x => x = lift q2) (_root_.Link.Calls.Step c) es3 (lift q3) :=
        lift_runs_append_sol (q₁ := q2) (q₂ := q3) sol rfl hrun3 hkind3'
      have hs3_len : s3.owed_len.val < 8 := by rw [hs3_f.2.2.2.2]; exact hs2_room
      obtain ⟨s4, howe, hrun, hb, ha, hu, hd, htm, hcl, hrs, inv4⟩ :=
        hfin s3 q3 (es_d ++ es3) (Array.repeat 6#usize 0#u8) .Resolve hs3_f.1 hs3_f.2.1 hs3_len
          (rsFieldsPreserved_trans (s₂ := s2) (by rw [hs2_eq]; exact rsFieldsPreserved_refl s1)
            ⟨by rw [hs3_eq], by rw [hs3_eq], by rw [hs3_eq], by rw [hs3_eq], hs3_sol⟩)
          hq3_own (runs_append hrun_d hrun3_lift)
          (by
            intro e he
            rcases List.mem_append.mp he with h1 | h2
            · obtain ⟨s0, rfl⟩ := hkind_d e h1
              exact Or.inr (Or.inr ⟨s0, by rw [hs1_f.2.1]⟩)
            · rcases hkind3 e h2 with ⟨a, rfl⟩ | rfl
              · exact Or.inl ⟨a, by rw [hs2_f.2.1]⟩
              · exact Or.inr (Or.inl ⟨ip6Of reply.destination, by rw [hs2_f.2.1]⟩))
          inv3 ⟨hdst_nm, hall_inc3⟩
      refine ⟨s4, _, _, {
        run := ?_, runs := hrun, below_eq := hb, above_nil := ha, up_nil := hu,
        down_nil := hd, time_ok := htm, clean := hcl, preserved := hrs, inv := inv4 }⟩
      rw [hbefore_ok, Std.bind_ok, hns_ok, Std.bind_ok, splice.1]
      unfold assignedReply
      rw [hrep_ok, Std.bind_ok]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
      rw [hres_ok, Std.bind_ok]
      simp only
      rw [hdrop_ok, Std.bind_ok]
      simp only [hres6_ok', bind_ok_triple, Std.bind_ok, uncurry_apply_pair, hopt_ok]
      exact howe_branch s3 s4 (Array.repeat 6#usize 0#u8) .Resolve howe

end LinkLayerNdRecv
