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
import LinkLayer.Effect.Constants
import LinkLayer.Effect.Discovery.ReplyLink

/-! # Link layer Neighbor Discovery receive path

This file: `solicited_assigned_branch`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

private theorem nsLearn_some_link {src : Ip6} {mac : Mac} {old : Option Entry} {en : Entry}
    (source : src ≠ unspecified) (learned : nsLearn src (some mac) old = some en) :
    en.linkAddr = some mac := by
  simp only [nsLearn, source, ↓reduceIte] at learned
  cases old with
  | none =>
    exact congrArg Entry.linkAddr (Option.some.inj learned).symm
  | some previous =>
    change (if previous.linkAddr = some mac then some previous else
      some { previous with reach := .stale, linkAddr := some mac }) = some en at learned
    by_cases same : previous.linkAddr = some mac
    · rw [ite_eq_left same] at learned
      exact (congrArg Entry.linkAddr (Option.some.inj learned)).symm.trans same
    · rw [ite_eq_right same] at learned
      exact congrArg Entry.linkAddr (Option.some.inj learned).symm

/-- What `solicited_assigned_branch` gives about `s'`, `es`, `q'`. -/
structure SolicitedAssignedBranchPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State)
    (b : _root_.Link.Bytes) (env : ndwire.Envelope) (target : U128)
    (slla : Option (Std.Array U8 6#usize)) (o : nd.Own)
    (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : (do
      let before ← nd.Nd.entry Mem s.nd env.source
      let after1 ← nd.ns_learn env.source slla before
      let applied ← discovery.Link.apply6 Mem s s.now env.source after1 nd.NO_ACTIONS discovery.Confirmed.No
      assignedReply applied s.now env target slla o.anycast) = ok s'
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
    (hroom : s.owed_len.val < 8)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hip_src : ip.src = ip6Of env.source)
    (hip_dst : ip.dst = ip6Of env.destination)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp (.accept (.ns (ip6Of target)) os))
    (hslla : slla.map macOf = _root_.Link.Calls.slla os)
    (hlt_val : idx.val < s.nd.own_len.val)
    (ho : s.nd.own.val[idx.val]? = some o)
    (ho_addr : o.address = target)
    (host : o.state = .Assigned) :
    ∃ s' es q', SolicitedAssignedBranchPost c s q b env target slla o s' es q' := by
  obtain ⟨hns_typ, hns_cb, hns_tar, _⟩ := receives_accept_ns hrec
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hm0_or : (q.nd.missedDeadline || m0) = m0 := by
    cases hqm : q.nd.missedDeadline <;> simp [*]
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  have hcond_nd : q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
      _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false :=
    ⟨inv.ipv6_enabled, hident, hnlb, hnmc⟩
  have hsrc_nlb : env.source ≠ 1#u128 := (ip6Of_not_loopback_iff env.source).mp (hip_src ▸ hnlb)
  have hsrc_nm : env.source.val / 2 ^ 120 ≠ 0xff :=
    (ip6Of_not_multicast_iff env.source).mp (hip_src ▸ hnmc)
  have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.1 host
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
  obtain ⟨_, s1, es1, q1, _, happ_ok, hs1_eq, hs1_noact, hrun1, hkind1, _, hcache1, inv1⟩ :=
    deps.apply6_spec inv_m0 (fun h => hm0.mpr (Or.inr h)) env.source after nd.NO_ACTIONS .No
      hafter_nz (fun _ _ _ => hsrc_nlb)
      (by simp [LinkEffect.no_actions_eq]) (by simp [LinkEffect.no_actions_eq])
      (active_existing_of_find (fun en ha => (hafter_reach en ha).elim Or.inl (fun h => Or.inr (Or.inr h))))
      (fun _ _ _ => rfl) (by simp [LinkEffect.no_actions_eq])
  obtain ⟨declined, hdeclined, observationRun⟩ := apply6_observation_run (s := s) (s' := s1)
    (q := { q with nd := { q.nd with missedDeadline := m0 } }) (address := env.source) (after := after)
    (by simpa [_root_.Link.Calls.NdState.act] using hrun1)
  have canDecline (hd : declined = true) : q.nd.CanDecline c ip.src
      (_root_.Link.Nd.Host.nsLearn ip.src (_root_.Link.Calls.slla os) (q.nd.cache ip.src)) := by
    rw [hip_src, ← hns_eq]
    exact (hdeclined hd).1
  obtain ⟨-, -, -, hs1_owed_le, -⟩ := hs1_noact rfl
  have hs1_room : s1.owed_len.val < 8 := by omega
  have hs1_f : s1.address = s.address ∧ s1.now = s.now ∧ s1.nd.own = s.nd.own ∧ s1.nd.own_len = s.nd.own_len := by
    rw [hs1_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hq1_own : q1.nd.own = q.nd.own := by
    have haux : ∀ {qa qb : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev},
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es qb →
        (∀ e ∈ es,
          (∃ cl a, a ≠ ip6Of env.source ∧ e = .evict s.now.val cl a) ∨
          (∃ act, e = .nsUnsendable s.now.val (ip6Of env.source) act) ∨
          (∃ sol mac, e = .retargetNa sol mac)) →
        qb.nd.own = qa.nd.own := by
      intro qa qb es hr hk
      induction hr with
      | nil h => subst h; rfl
      | snoc _ hst ih =>
        have hp := ih (fun e he => hk e (List.mem_append_left _ he))
        rcases hk _ (List.mem_append_right _ (List.mem_singleton_self _)) with
          ⟨cl, a, _, rfl⟩ | ⟨act, rfl⟩ | ⟨sol, mac, rfl⟩
        · replace hst := LinkStep.evict_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hb := hst.body
          cases cl with
          | peer => rcases hb with ⟨_, _, _, _, _, hq'⟩ | ⟨_, _, hq'⟩ <;> (subst hq'; exact hp)
          | send => rcases hb with ⟨_, _, _, _, _, hq'⟩ | ⟨_, _, _, _, hq'⟩ | ⟨_, _, hq'⟩ <;> (subst hq'; exact hp)
          | router => rcases hb with ⟨_, _, _, _, hq'⟩ | ⟨_, _, _, hq'⟩ | ⟨_, _, hq'⟩ <;> (subst hq'; exact hp)
        · replace hst := LinkStep.nsUnsendable_iff.mp hst; obtain ⟨_, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
        · replace hst := LinkStep.retargetNa_iff.mp hst; obtain ⟨_, _, hst⟩ := hst; have hq' := hst.next; subst hq'; exact hp
    cases declined <;> simpa [_root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry,
      _root_.Link.Calls.NdState.setEntry] using haux observationRun hkind1
  have hkind1' : ∀ e ∈ es1,
      (∃ cl a, e = .evict s.now.val cl a) ∨
      (∃ a act, e = .nsUnsendable s.now.val a act) ∨
      (∃ s0 mac, e = .retargetNa s0 mac) := by
    intro e he
    rcases hkind1 e he with ⟨cl, a, _, rfl⟩ | ⟨act, rfl⟩ | ⟨s0, mac, rfl⟩
    · exact Or.inl ⟨cl, a, rfl⟩
    · exact Or.inr (Or.inl ⟨ip6Of env.source, act, rfl⟩)
    · exact Or.inr (Or.inr ⟨s0, mac, rfl⟩)
  have hsil1 : ∀ e ∈ es1, SilentAt c s.now.val e := by
    intro e he
    rcases hkind1' e he with ⟨cl, a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨s0, mac, rfl⟩
    · exact nd_step_silent_of_evict
    · exact nd_step_silent_of_nsUnsendable
    · exact nd_step_silent_of_retargetNa
  -- Step 2: `na_reply`
  obtain ⟨reply, hrep_ok, hrep_eq⟩ :=
    na_reply_ok false s1.address env.source env.destination target o.anycast false true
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
  let mkOut : Std.Array U8 6#usize → ndwire.NdOut := fun to1 =>
    { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
      source := target
      destination := reply.destination
      «to» := to1
      option := opt
      anycast_at := anyc_at }
  have hopt_ok : (if core.option.Option.is_some reply.tlla then ok ndwire.LinkOption.Target
      else ok ndwire.LinkOption.Nothing) = ok opt := by
    cases h : reply.tlla <;> simp [opt, h, core.option.Option.is_some]
  let q_app0 : _root_.Link.Calls.State :=
    { q with nd :=
        (({ q with nd := { q.nd with missedDeadline := m0 } }).nd.observe s.now.val (ip6Of env.source)
          (after.map readEntry) declined) }
  have hrun1' : Machines.Rfc.Runs (fun x => x = q_app0) (_root_.Link.Calls.Step c) es1 q1 := by
    exact observationRun
  -- Shared finisher when a reply link `to1` is chosen (`reply_link = ok (some to1)`) and `sol` is queued.
  have hfin_some : ∀ (to1 : Std.Array U8 6#usize) (rmac : Option _root_.Link.Eth.Mac),
      discovery.Link.reply_link Mem s1 reply.destination slla = ok (some to1) →
      let sol : _root_.Link.Calls.Solicited := ⟨s.now.val, ip, icmp, ip6Of target, rmac⟩
      let n_nd : _root_.Link.Calls.NdState :=
        { (q.nd.observe s.now.val ip.src (_root_.Link.Nd.Host.nsLearn ip.src (_root_.Link.Calls.slla os) (q.nd.cache ip.src)) declined) with
          owedNa := q.nd.owedNa ++ [sol] }
      _root_.Link.Calls.Accepts c q.nd s.now.val ip icmp (.ns (ip6Of target)) os n_nd declined →
      (if _root_.Link.Nd.isMulticast (ip6Of reply.destination) then
        macOf to1 = _root_.Link.Nd.multicastMac (ip6Of reply.destination) ∧ rmac = none
      else rmac = some (macOf to1)) →
      (_root_.Link.Nd.isMulticast (ip6Of reply.destination) = false →
        ∀ en mac, q1.nd.cache (ip6Of reply.destination) = some en → en.reach ≠ .incomplete →
          en.linkAddr = some mac → macOf to1 = mac) →
      ∃ s' es q', SolicitedAssignedBranchPost c s q b env target slla o s' es q' := by
    intro to1 rmac hrl sol n_nd hacc hrl_ok cache
    let lift : _root_.Link.Calls.State → _root_.Link.Calls.State := fun x =>
      { x with nd := { x.nd with owedNa := x.nd.owedNa ++ [sol] } }
    have hstep_nd : _root_.Link.Calls.Step c q
        (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false declined) (lift q_app0) := by
      refine LinkStep.nd_iff.mpr ⟨m0,
        { clock_le := by rw [inv.clock_eq]
          ethernet := inv.bareIp_false
          carries := hcarries
          recognized := hrecog
          receives := by simp only [hcond_nd, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, and_self, ↓reduceIte]; exact hrec
          missed := hm0
          outcome := ⟨n_nd, hacc,
            by cases declined <;> simp [n_nd, _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_⟩ }⟩
      simp only [lift, q_app0, hqat, _root_.Link.Calls.NdState.tentative, hta.1,
        Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases declined <;> simp [n_nd, hip_src, hns_eq, _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
    have hrun1_lift : Machines.Rfc.Runs (fun x => x = lift q_app0) (_root_.Link.Calls.Step c) es1 (lift q1) :=
      lift_runs_append_sol (q₁ := q_app0) (q₂ := q1) sol rfl hrun1' hkind1'
    have hrep_q1 : _root_.Link.Nd.Host.naReply false (macOf s1.address) sol.ip.src sol.ip.dst sol.target
          (q1.nd.own.any fun x => x.address == sol.target && x.anycast) false true =
        ⟨ip6Of reply.destination, reply.router, reply.solicited, reply.overrides, ip6Of reply.target,
          reply.tlla.map macOf⟩ := by
      rw [hq1_own]
      simpa [sol, hip_src, hip_dst, hanyc_eq] using hrep_eq.symm
    have hna_rel : NdNaRel c q1 s1.address (mkOut to1) sol := by
      have hanyc1 : ndNaAnycastOf q1.nd.own sol = o.anycast := by
        simp only [ndNaAnycastOf, hq1_own]; exact hanyc_eq
      have hrep1 : ndNaReplyOf q1.nd.own s1.address sol =
          { destination := ip6Of reply.destination
            router := reply.router
            solicited := reply.solicited
            override := reply.overrides
            target := ip6Of reply.target
            tlla := reply.tlla.map macOf } := by
        simpa only [ndNaReplyOf, ndNaAnycastOf] using hrep_q1
      have hnz_o := inv.own_nonzero idx.val hlt_val o ho
      have htar_nz : _root_.Link.Nd.isUnspecified (ip6Of target) = false :=
        (ip6Of_ne_zero_iff target).mpr (ho_addr ▸ hnz_o.1)
      have htar_nm : _root_.Link.Nd.isMulticast (ip6Of target) = false :=
        (ip6Of_not_multicast_iff target).mpr (ho_addr ▸ hnz_o.2.2)
      have hass1 : q1.nd.assigned (ip6Of target) = true := by
        unfold _root_.Link.Calls.NdState.assigned; rw [hq1_own]; exact hta.2
      exact {
        received_le := by rw [inv1.clock_eq, hs1_f.2.1]
        header_source := ⟨target, rfl, by rw [hrep1], rfl⟩
        destination_eq := by rw [hrep1]
        option_eq := by rw [hrep1]; cases ht : reply.tlla <;> simp [mkOut, opt, ht]
        reply_link_ok := by rw [hrep1]; exact hrl_ok
        cache_agree := cache
        anycast_at_ok := by
          rw [hanyc1]
          cases ho_a : o.anycast with
          | true => simp [mkOut, anyc_at, ho_a, sol]
          | false => simp [mkOut, anyc_at, ho_a]
        target_assigned := hass1
        target_nonmcast := htar_nm
        target_nonzero := htar_nz
        src_nonloopback := hnlb
        src_nonmcast := hnmc
        icmp_type := hns_typ
        icmp_valid := hns_cb
        icmp_target := hns_tar }
    obtain ⟨s3, howe_nd_ok, hs3_eq, inv3⟩ := owe_nd_spec deps inv1 (mkOut to1) sol hs1_room hna_rel
      (fun t0 hat => by
        simp only [mkOut, anyc_at] at hat
        split at hat
        · cases hat; rw [hs1_f.2.1]; omega
        · cases hat)
    have hrun_full : (do
        let before ← nd.Nd.entry Mem s.nd env.source
        let after1 ← nd.ns_learn env.source slla before
        let applied ← discovery.Link.apply6 Mem s s.now env.source after1 nd.NO_ACTIONS discovery.Confirmed.No
        assignedReply applied s.now env target slla o.anycast) = ok s3 := by
      rw [hbefore_ok, Std.bind_ok, hns_ok, Std.bind_ok, happ_ok, Std.bind_ok]
      unfold assignedReply
      rw [hrep_ok, Std.bind_ok, hrl, Std.bind_ok]
      dsimp only
      rw [hopt_ok, Std.bind_ok]
      cases hoa : o.anycast with
      | true =>
        simp only [↓reduceIte]
        have h1 : discovery.Link.owe_nd Mem s1
            { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
              source := target, destination := reply.destination, «to» := to1, option := opt,
              anycast_at := .At s.now } = ok (true, s3) := by
          simpa [mkOut, anyc_at, hoa] using howe_nd_ok
        rw [h1, bind_ok_pair]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : discovery.Link.owe_nd Mem s1
            { header := .NeighborAdvertisement reply.router reply.solicited reply.overrides target
              source := target, destination := reply.destination, «to» := to1, option := opt,
              anycast_at := .Never } = ok (true, s3) := by
          simpa [mkOut, anyc_at, hoa] using howe_nd_ok
        rw [h1, bind_ok_pair]
    refine ⟨s3, [_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false declined] ++ es1, lift q1,
      { run := hrun_full
        runs := runs_append (runs_single hstep_nd) hrun1_lift
        below_eq := by rw [List.flatMap_append, flatMap_silent_below hsil1]; rfl
        above_nil := by rw [List.flatMap_append, flatMap_silent_above hsil1]; rfl
        up_nil := by rw [List.flatMap_append, flatMap_silent_up hsil1]; rfl
        down_nil := by rw [List.flatMap_append, flatMap_silent_down hsil1]; rfl
        time_ok := fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
          · exact (hsil1 e h2).time_eq
        clean := fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · simp only [List.mem_singleton] at h1; subst h1; rfl
          · rcases hkind1' e h2 with ⟨cl, a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨s0, mac, rfl⟩ <;> first | rfl | trivial
        preserved := rsFieldsPreserved_trans (s₂ := s1)
          (by rw [hs1_eq]; exact rsFieldsPreserved_refl s)
          (by rw [hs3_eq]; exact rsFieldsPreserved_refl s1)
        inv := inv3 }⟩
  -- Step 3: Case split on unspecified source vs unicast source
  by_cases hsrc0 : env.source = 0#u128
  · -- Unspecified source -> multicast NA to `ALL_NODES` (`replyMac = none`)
    have hunsp : _root_.Link.Nd.isUnspecified ip.src = true := by
      rw [hip_src, hsrc0, ip6Of_zero]; rfl
    have hdst_all : reply.destination = nd.ALL_NODES := by
      have hdst := congrArg _root_.Link.Nd.Host.Reply.destination hrep_eq
      rw [hsrc0, ip6Of_zero] at hdst
      apply ip6Of_inj
      simpa [_root_.Link.Nd.Host.naReply, _root_.Link.Nd.isUnspecified, ip6Of_allNodes] using hdst
    have hmcast_dst : _root_.Link.Nd.isMulticast (ip6Of reply.destination) = true := by
      rw [hdst_all, ip6Of_allNodes]; decide
    obtain ⟨m_all, hm_all_ok, hm_all_mac⟩ := deps.group_link_spec nd.ALL_NODES
    have hrl : discovery.Link.reply_link Mem s1 reply.destination slla = ok (some m_all) := by
      exact (LinkEffect.reply_link_effect Mem s1 _ _ _).mpr (.allNodes hdst_all hm_all_ok)
    exact hfin_some m_all none hrl
      (by
        simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, ↓reduceIte, _root_.Link.Calls.NdState.WithObservation]
        exact ⟨canDecline, by simp only [inv.answerOnlyKnownNs_eq, hunsp, ↓reduceIte]⟩)
      (by simp only [hmcast_dst, ↓reduceIte]; exact ⟨by rw [hdst_all]; exact hm_all_mac, trivial⟩)
      (fun unicast => by rw [hmcast_dst] at unicast; cases unicast)
  · -- Unicast source -> `reply.destination = env.source`
    have hunsp : _root_.Link.Nd.isUnspecified ip.src = false := by
      rw [hip_src]; exact (ip6Of_ne_zero_iff env.source).mpr hsrc0
    have hdst_src : reply.destination = env.source := na_reply_nonzero_destination hsrc0 hrep_ok
    have hmcast_dst : _root_.Link.Nd.isMulticast (ip6Of reply.destination) = false := by
      rw [hdst_src, ← hip_src]; exact hnmc
    have hne_all : reply.destination ≠ nd.ALL_NODES := by
      intro h; rw [h, ip6Of_allNodes] at hmcast_dst; exact absurd hmcast_dst (by decide)
    cases hslla_v : slla with
    | some m =>
      -- SLLA present: takes precedence over any cached MAC
      have hslla_os : _root_.Link.Calls.slla os = some (macOf m) := by
        rw [← hslla, hslla_v]; rfl
      have hrmac : _root_.Link.Calls.nsReplyMac os (q.nd.cache ip.src) = some (macOf m) := by
        simp [_root_.Link.Calls.nsReplyMac, hslla_os]
      have hrl : discovery.Link.reply_link Mem s1 reply.destination slla = ok (some m) := by
        exact (LinkEffect.reply_link_effect Mem s1 _ _ _).mpr (.fromSlla hne_all hslla_v)
      rw [← hslla_v]
      exact hfin_some m (some (macOf m)) hrl
        (by
          simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, ↓reduceIte, _root_.Link.Calls.NdState.WithObservation]
          exact ⟨canDecline, by simp only [inv.answerOnlyKnownNs_eq, hunsp, Bool.false_eq_true, ↓reduceIte, hrmac]⟩)
        (by simp [hmcast_dst])
        (by
          intro _ en mac found _ link
          rw [hdst_src] at found
          have learned := hcache1.2 en found
          rw [hns_eq, hslla_os] at learned
          have source : ip6Of env.source ≠ _root_.Link.Nd.unspecified := by
            intro eq
            exact hsrc0 (ip6Of_inj (eq.trans ip6Of_zero.symm))
          exact Option.some.inj ((nsLearn_some_link source learned).symm.trans link))
    | none =>
      -- No SLLA: `ns_learn` keeps `before`, and `reply_link` queries `resolved` in `s1`
      have hslla_os : _root_.Link.Calls.slla os = none := by
        rw [← hslla, hslla_v]; rfl
      have hafter_bef : after = before := by
        have h1 : nd.ns_learn env.source none before = ok before := by
          unfold nd.ns_learn; simp [hsrc0]
        rw [hslla_v] at hns_ok
        exact Result.ok_injective (hns_ok.symm.trans h1)
      have hcache1_src : q1.nd.cache (ip6Of env.source) = q.nd.cache (ip6Of env.source) := by
        have hcond : after = none ∨ ∃ nb ∈ s.nd.cache.val, nb.address = env.source := by
          rw [hafter_bef]
          cases hb : before with
          | none => exact Or.inl rfl
          | some en =>
            right
            rw [hb] at hbefore_eq
            cases hf : s.nd.cache.val.find? (fun nb => nb.address != 0#u128 && decide (ip6Of nb.address = ip6Of env.source)) with
            | none => rw [hf] at hbefore_eq; simp at hbefore_eq
            | some nb =>
              have hmem := List.mem_of_find?_eq_some hf
              have hp := List.find?_some hf
              simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
              exact ⟨nb, hmem, ip6Of_inj hp.2⟩
        rw [hcache1.1 hcond, hafter_bef, hbefore_map]
      obtain ⟨res, hres_ok, resolved, unresolved⟩ := LinkLayerNdCore.resolved_iff_cache inv1 env.source
      have hrl : discovery.Link.reply_link Mem s1 reply.destination slla = ok res := by
        exact (LinkEffect.reply_link_effect Mem s1 _ _ _).mpr
          (.fromCache hne_all hslla_v (hdst_src.symm ▸ hres_ok))
      cases hres_v : res with
      | some m =>
        rw [hres_v] at hrl
        obtain ⟨entry, found, reach, link⟩ := resolved m hres_v
        have hrmac : _root_.Link.Calls.nsReplyMac os (q.nd.cache ip.src) = some (macOf m) := by
          rw [hip_src, ← hcache1_src, found]
          simp [_root_.Link.Calls.nsReplyMac, hslla_os, reach, link]
        rw [← hslla_v]
        exact hfin_some m (some (macOf m)) hrl
          (by
            simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, ↓reduceIte, _root_.Link.Calls.NdState.WithObservation]
            exact ⟨canDecline, by simp only [inv.answerOnlyKnownNs_eq, hunsp, Bool.false_eq_true, ↓reduceIte, hrmac]⟩)
          (by simp [hmcast_dst])
          (by
            intro _ en mac actual _ macEq
            rw [hdst_src, found] at actual
            cases actual
            exact Option.some.inj (link.symm.trans macEq))
      | none =>
        rw [hres_v] at hrl
        have hrmac : _root_.Link.Calls.nsReplyMac os (q.nd.cache ip.src) = none := by
          rw [hip_src, ← hcache1_src]
          cases found : q1.nd.cache (ip6Of env.source) with
          | none => simp [_root_.Link.Calls.nsReplyMac, hslla_os]
          | some entry =>
            simp [_root_.Link.Calls.nsReplyMac, hslla_os, unresolved hres_v entry found]
        let n_nd : _root_.Link.Calls.NdState :=
          q.nd.observe s.now.val ip.src (_root_.Link.Nd.Host.nsLearn ip.src (_root_.Link.Calls.slla os) (q.nd.cache ip.src)) declined
        have hstep_nd : _root_.Link.Calls.Step c q
            (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false declined) q_app0 := by
          refine LinkStep.nd_iff.mpr ⟨m0,
            { clock_le := by rw [inv.clock_eq]
              ethernet := inv.bareIp_false
              carries := hcarries
              recognized := hrecog
              receives := by simp only [hcond_nd, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, and_self, ↓reduceIte]; exact hrec
              missed := hm0
              outcome := ⟨n_nd,
                by
                  simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, ↓reduceIte, _root_.Link.Calls.NdState.WithObservation]
                  exact ⟨canDecline, by simp only [n_nd, inv.answerOnlyKnownNs_eq, hunsp, Bool.false_eq_true, ↓reduceIte, hrmac]⟩,
                by cases declined <;> simp [n_nd, _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry], ?_⟩ }⟩
          simp only [q_app0, hqat, _root_.Link.Calls.NdState.tentative, hta.1,
            Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          cases declined <;> simp [n_nd, hip_src, hns_eq, _root_.Link.Calls.NdState.observe, _root_.Link.Calls.NdState.setObservedEntry, _root_.Link.Calls.NdState.setEntry, hm0_or]
        have hrun_full : (do
            let before ← nd.Nd.entry Mem s.nd env.source
            let after1 ← nd.ns_learn env.source slla before
            let applied ← discovery.Link.apply6 Mem s s.now env.source after1 nd.NO_ACTIONS discovery.Confirmed.No
            assignedReply applied s.now env target slla o.anycast) = ok s1 := by
          rw [hbefore_ok, Std.bind_ok, hns_ok, Std.bind_ok, happ_ok, Std.bind_ok]
          unfold assignedReply
          rw [hrep_ok, Std.bind_ok, hrl, Std.bind_ok]
        rw [← hslla_v]
        refine ⟨s1, [_root_.Link.Calls.Ev.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false declined] ++ es1, q1,
          { run := hrun_full
            runs := runs_append (runs_single hstep_nd) hrun1'
            below_eq := by rw [List.flatMap_append, flatMap_silent_below hsil1]; rfl
            above_nil := by rw [List.flatMap_append, flatMap_silent_above hsil1]; rfl
            up_nil := by rw [List.flatMap_append, flatMap_silent_up hsil1]; rfl
            down_nil := by rw [List.flatMap_append, flatMap_silent_down hsil1]; rfl
            time_ok := fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · simp only [List.mem_singleton] at h1; subst h1; exact Or.inr rfl
              · exact (hsil1 e h2).time_eq
            clean := fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · simp only [List.mem_singleton] at h1; subst h1; rfl
              · rcases hkind1' e h2 with ⟨cl, a, rfl⟩ | ⟨a, act, rfl⟩ | ⟨s0, mac, rfl⟩ <;> first | rfl | trivial
            preserved := by rw [hs1_eq]; exact rsFieldsPreserved_refl s
            inv := inv1 }⟩

end LinkLayerNdRecv
