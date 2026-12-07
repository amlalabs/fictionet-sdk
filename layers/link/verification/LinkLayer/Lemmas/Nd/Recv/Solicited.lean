import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.Nd.Recv.Advertised
import LinkLayer.Lemmas.Nd.Recv.Deps
import LinkLayer.Lemmas.Nd.Recv.Lift
import LinkLayer.Lemmas.Nd.Recv.OweNd
import LinkLayer.Lemmas.Nd.Recv.RouterAdvertised
import LinkLayer.Lemmas.Nd.Recv.SilentAt
import LinkLayer.Lemmas.Nd.Recv.SolicitedAssigned
import LinkLayer.Lemmas.Nd.Recv.SolicitedDrop
import LinkLayer.Lemmas.Receive.Octets
import LinkLayer.Lemmas.Receive.Read
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls

/-! # Link layer Neighbor Discovery receive path

This file: `solicited_spec`, `discovery_read_dispatch_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerNdRecv

/-- What `solicited_spec` gives about `s'`, `es`, `q'`. -/
structure SolicitedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (env : ndwire.Envelope) (target : U128) (rd : ndwire.Read) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.solicited Mem s s.now env target rd = ok s'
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

/-- A `SolicitedAssignedBranchPost` gives `SolicitedSpecPost` once `hrun` shows
`discovery.Link.solicited` reaches the same state. -/
private theorem solicitedSpecPost_of_branch {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {b : _root_.Link.Bytes} {env : ndwire.Envelope} {target : U128}
    {rd : ndwire.Read} {o : nd.Own} {s' : ArrayLink}
    {es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
    (h : SolicitedAssignedBranchPost c s q b env target rd.slla o s' es q')
    (hrun : discovery.Link.solicited Mem s s.now env target rd = ok s') :
    SolicitedSpecPost c s q b env target rd s' es q' :=
  { run := hrun, runs := h.runs, below_eq := h.below_eq, above_nil := h.above_nil,
    up_nil := h.up_nil, down_nil := h.down_nil, time_ok := h.time_ok, clean := h.clean,
    preserved := h.preserved, inv := h.inv }

/-- Refinement of `discovery.Link.solicited` against
`Step.nd (.accept (.ns (ip6Of target)) os)`. -/
theorem solicited_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame)
    (ip : _root_.Link.Nd.IpFields) (icmp : _root_.Link.Bytes)
    (env : ndwire.Envelope) (target : U128)
    (rd : ndwire.Read) (os : List _root_.Link.Nd.Option')
    (hroom : s.owed_len.val < 8)
    (hup_len : s.owed_up_len.val ≤ 32)
    (_hquiesc : TimersQuiescent s)
    (hcarries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst)
    (hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst)
    (hip_src : ip.src = ip6Of env.source)
    (hip_dst : ip.dst = ip6Of env.destination)
    (hnlb : _root_.Link.Nd.isLoopback ip.src = false)
    (hnmc : _root_.Link.Nd.isMulticast ip.src = false)
    (hrec : _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp (.accept (.ns (ip6Of target)) os))
    (hslla : rd.slla.map macOf = _root_.Link.Calls.slla os)
    (hnonce : (if rd.nonce = 0#u64 then none else some rd.nonce.val) =
      _root_.Link.Nd.Host.firstNonceSix os) :
    ∃ s' es q', SolicitedSpecPost c s q b env target rd s' es q' := by
  obtain ⟨hns_typ, hns_cb, hns_tar, hns_nm⟩ := receives_accept_ns hrec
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
  obtain ⟨idx, hidx_ok, hidx_le, hidx_ne, hidx_lt⟩ :=
    deps.own_place_spec s.nd target inv.own_len_le
  by_cases heq_len : idx = s.nd.own_len
  · have hnone_both : q.nd.test (ip6Of target) = none ∧ q.nd.assigned (ip6Of target) = false := by
      apply (own_mem_iff_of_stateInv inv target).1.mpr
      intro i hi o ho ha
      have hne := hidx_ne i (by rw [heq_len]; exact hi)
      rw [ho] at hne; exact absurd ha (by simpa using hne)
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
    have hstep_nd : _root_.Link.Calls.Step c q
        (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
      refine LinkStep.nd_iff.mpr ⟨m0,
        { clock_le := by rw [inv.clock_eq]
          ethernet := inv.bareIp_false
          carries := hcarries
          recognized := hrecog
          receives := ?_
          missed := hm0
          outcome := ⟨q.nd, ?_, ?_, ?_⟩ }⟩
      · simp only [hcond_nd, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, and_self, ↓reduceIte]; exact hrec
      · simp only [_root_.Link.Calls.Accepts, hnone_both.1, hnone_both.2, Bool.false_eq_true, ↓reduceIte]
      · simp
      · simp [q', hqat, _root_.Link.Calls.NdState.tentative, hnone_both.1, hm0_or]
    refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
      { run := ?_, runs := runs_single hstep_nd, below_eq := rfl, above_nil := rfl, up_nil := rfl,
        down_nil := rfl, time_ok := ?_, clean := ?_, preserved := rsFieldsPreserved_refl s,
        inv := inv.with_missedDeadline m0 hm0_mono }⟩
    · unfold discovery.Link.solicited
      rw [hidx_ok, Std.bind_ok]
      simp only [heq_len, ↓reduceIte]
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
    · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
  · have hlt_val : idx.val < s.nd.own_len.val := by
      have hne : idx.val ≠ s.nd.own_len.val := fun e => heq_len (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨o, ho, ho_addr⟩ := hidx_lt hlt_val
    have hlen4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hidx4 : idx.val < 4 := by have := inv.own_len_le; omega
    have hidx_get : Slice.index_usize s.nd.own.to_slice idx = ok o := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, ho]
    cases host : o.state with
    | Tentative =>
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).1 host
      have hnonce_inv := (inv.own_nonce_inv idx.val hlt_val o ho host).2
      rw [ho_addr] at hnonce_inv
      obtain ⟨verdict, hdad_ok, hdad_rfc⟩ := LinkStationSend.ok_of_spec
        (LinkNdHostRfc.dad_on_ns_rfc env.source rd.nonce o.nonce o.dad)
      have hsrc_ip6 : _root_.Link.Nd.ip6At (List.map _root_.Link.ofWire (Wire.beBytes 16 env.source.val)) 0 =
          ip.src := by
        rw [hip_src, ip6Of_eq_linkWire, LinkRfc.ip6At_beBytes]
      rw [hsrc_ip6, hnonce, ← hnonce_inv] at hdad_rfc
      cases verdict with
      | Duplicate =>
        have hdad_dup : _root_.Link.Nd.Host.dadOnNsNonce ip.src (_root_.Link.Nd.Host.firstNonceSix os)
            (q.nd.dadNonce (ip6Of target)) o.dad.sent.val = .duplicate := hdad_rfc.symm
        obtain ⟨s', hfd_ok, hs'_eq, hown_val', hup_len', hup_ring'⟩ :=
          deps.found_duplicate_spec s idx o hidx4 ho inv.owed_up_start_lt hup_len
            (Nat.le_trans inv.upward_notices_le (by decide))
        obtain ⟨hends, _, ht_b, ht_a, ha_a, inv'⟩ :=
          found_duplicate_stateInv inv idx o o.dad hlt_val ho host
            hs'_eq hown_val' hup_len' hup_ring' hm0
        let n' : _root_.Link.Calls.NdState :=
          { q.nd with
            own := _root_.Link.Nd.Host.without q.nd.own (ip6Of o.address)
            owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp
              [.report (.duplicate (ip6Of o.address).toList false)] }
        let q' : _root_.Link.Calls.State :=
          { q.at s.now.val with
            nd := { n' with missedDeadline := n'.missedDeadline || m0 }
            dups := if q.dups.any (fun p => p.1 == ip6Of o.address) then q.dups
              else q.dups ++ [(ip6Of o.address, false)] }
        have hstep_nd : _root_.Link.Calls.Step c q
            (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
          refine LinkStep.nd_iff.mpr ⟨m0,
            { clock_le := by rw [inv.clock_eq]
              ethernet := inv.bareIp_false
              carries := hcarries
              recognized := hrecog
              receives := ?_
              missed := hm0
              outcome := ⟨n', ?_, ?_, ?_⟩ }⟩
          · simp only [hcond_nd, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, and_self, ↓reduceIte]; exact hrec
          · simp only [_root_.Link.Calls.Accepts, hta.1, inv.enhancedDad_c, ↓reduceIte, hdad_dup]
            rw [← ho_addr]; exact hends
          · simp [n', inv.ipv6_enabled]
          · simp only [ho_addr, inv.ipv6_enabled] at ht_b ht_a ha_a ⊢
            simp [q', n', ht_b, ht_a, ha_a, ho_addr, inv.ipv6_enabled]
        refine ⟨s', [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
          { run := ?_, runs := runs_single hstep_nd, below_eq := rfl, above_nil := rfl, up_nil := rfl,
            down_nil := rfl, time_ok := ?_, clean := ?_,
            preserved := by rw [hs'_eq]; exact rsFieldsPreserved_refl s, inv := inv' }⟩
        · unfold discovery.Link.solicited
          rw [hidx_ok, Std.bind_ok]
          simp only [heq_len, ↓reduceIte, array_as_ref_eq, Std.bind_ok]
          rw [hidx_get, Std.bind_ok]
          simp only [host, bind_ok_pair, ↓reduceIte]
          rw [hdad_ok, Std.bind_ok]
          simp only [Std.bind_ok, ↓reduceIte]
          exact hfd_ok
        · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
        · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
      | Pending =>
        have hdad_pend : _root_.Link.Nd.Host.dadOnNsNonce ip.src (_root_.Link.Nd.Host.firstNonceSix os)
            (q.nd.dadNonce (ip6Of target)) o.dad.sent.val = .pending := hdad_rfc.symm
        let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
        have hstep_nd : _root_.Link.Calls.Step c q
            (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
          refine LinkStep.nd_iff.mpr ⟨m0,
            { clock_le := by rw [inv.clock_eq]
              ethernet := inv.bareIp_false
              carries := hcarries
              recognized := hrecog
              receives := ?_
              missed := hm0
              outcome := ⟨q.nd, ?_, ?_, ?_⟩ }⟩
          · simp only [hcond_nd, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, and_self, ↓reduceIte]; exact hrec
          · simp only [_root_.Link.Calls.Accepts, hta.1, inv.enhancedDad_c, ↓reduceIte, hdad_pend]
          · simp
          · have htent_t : q.nd.tentative (ip6Of target) = true := by
              simp [_root_.Link.Calls.NdState.tentative, hta.1]
            simp [q', hqat, htent_t, hm0_or]
        refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
          { run := ?_, runs := runs_single hstep_nd, below_eq := rfl, above_nil := rfl, up_nil := rfl,
            down_nil := rfl, time_ok := ?_, clean := ?_, preserved := rsFieldsPreserved_refl s,
            inv := inv.with_missedDeadline m0 hm0_mono }⟩
        · unfold discovery.Link.solicited
          rw [hidx_ok, Std.bind_ok]
          simp only [heq_len, ↓reduceIte, array_as_ref_eq, Std.bind_ok]
          rw [hidx_get, Std.bind_ok]
          simp only [host, bind_ok_pair, ↓reduceIte]
          rw [hdad_ok, Std.bind_ok]
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
        · intro e he; simp only [List.mem_singleton] at he; subst he; rfl
      | Unique =>
        exfalso
        unfold _root_.Link.Nd.Host.dadOnNsNonce at hdad_rfc
        by_cases hu : ip.src ≠ _root_.Link.Nd.unspecified
        · simp [hu] at hdad_rfc
        · simp only [hu, ↓reduceIte] at hdad_rfc
          split at hdad_rfc
          · split_ifs at hdad_rfc
          · cases hdad_rfc
    | Assigned =>
      have hsize : Slice.len s.owed.to_slice = 8#usize := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Array.val_to_slice, s.owed.property]
      have hne8 : s.owed_len ≠ 8#usize := fun h => by
        have hval := congrArg UScalar.val h
        have h8 : (8#usize).val = 8 := rfl
        omega
      have hlt8 : s.owed_len < 8#usize := hroom
      have admitted := solicited_assigned_branch deps inv b f ip icmp env target rd.slla os idx o
        hroom hcarries hrecog hident hip_src hip_dst hnlb hnmc hrec hslla
        hlt_val ho ho_addr host
      obtain ⟨s', es, q', branch_post⟩ := admitted
      obtain ⟨before, hbefore, -⟩ := deps.entry_spec s.nd env.source
      obtain ⟨after1, hafter1, -⟩ := ns_learn_ok env.source rd.slla before
      have hrun := branch_post.run
      refine ⟨s', es, q', solicitedSpecPost_of_branch branch_post ?_⟩
      simp only [hbefore, hafter1, assignedReply, Std.bind_ok] at hrun
      unfold discovery.Link.solicited
      rw [hidx_ok, Std.bind_ok]
      simp only [heq_len, ↓reduceIte, array_as_ref_eq, Std.bind_ok]
      rw [hidx_get, Std.bind_ok]
      simp only [host, bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
      simp only [discovery.Link.admit_solicited, array_as_ref_eq, Std.bind_ok,
        hsize, hne8, hlt8, ↓reduceIte, decide_true]
      change (if true = true then _ else _) = ok s'
      simp only [↓reduceIte, hbefore, hafter1, Std.bind_ok]
      exact hrun
    | Duplicate =>
      have hta := ((own_mem_iff_of_stateInv inv target).2 idx.val hlt_val o ho ho_addr).2.2 host
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
      have hstep_nd : _root_.Link.Calls.Step c q
          (.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false) q' := by
        refine LinkStep.nd_iff.mpr ⟨m0,
          { clock_le := by rw [inv.clock_eq]
            ethernet := inv.bareIp_false
            carries := hcarries
            recognized := hrecog
            receives := ?_
            missed := hm0
            outcome := ⟨q.nd, ?_, ?_, ?_⟩ }⟩
        · simp only [hcond_nd, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, and_self, ↓reduceIte]; exact hrec
        · simp only [_root_.Link.Calls.Accepts, hta.1, hta.2, Bool.false_eq_true, ↓reduceIte]
        · simp
        · simp [q', hqat, _root_.Link.Calls.NdState.tentative, hta.1, hm0_or]
      refine ⟨s, [.nd b f s.now.val ip icmp (.accept (.ns (ip6Of target)) os) false], q',
        { run := ?_, runs := runs_single hstep_nd, below_eq := rfl, above_nil := rfl, up_nil := rfl,
          down_nil := rfl, time_ok := ?_, clean := ?_, preserved := rsFieldsPreserved_refl s,
          inv := inv.with_missedDeadline m0 hm0_mono }⟩
      · unfold discovery.Link.solicited
        rw [hidx_ok, Std.bind_ok]
        simp only [heq_len, ↓reduceIte, array_as_ref_eq, Std.bind_ok]
        rw [hidx_get, Std.bind_ok]
        simp only [host, bind_ok_pair, Bool.false_eq_true, ↓reduceIte]
        simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro e he; simp only [List.mem_singleton] at he; subst he; rfl

/-! ## Section 6: `discovery_spec` -/

/-- What `discovery_read_dispatch_spec` gives about `s'`, `es`, `q'`. -/
structure DiscoveryReadDispatchSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (p : Slice U8) (env : ndwire.Envelope) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : (do
      let b_l ← nd.Nd.listens Mem s.nd env.destination
      let b1 ← nd.is_multicast env.source
      if ((¬ b_l) || (env.source = 1#u128)) || b1 then ok (true, s)
      else do
        let s4 ← nd.Nd.owned Mem s.nd
        let s5 ← lift (Array.to_slice s.nd.dests)
        let s6 ← Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s.nd.cache
        let s7 ← Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref s.nd.routers
        let o1 ← ndwire.read p env s4 s5 s6 s7 s.device_mtu
        match o1 with
        | none => ok (true, s)
        | some read => do
          let self3 ← if s.owed_len > 0#usize then discovery.Link.expire_anycast_owed Mem s s.now else ok s
          match read.header with
          | .RouterSolicitation => ok (true, self3)
          | .RouterAdvertisement _ _ _ _ _ _ => do
            let self4 ← discovery.Link.router_advertised Mem self3 s.now env read
            ok (true, self4)
          | .NeighborSolicitation target => do
            let self4 ← discovery.Link.solicited Mem self3 s.now env target read
            ok (true, self4)
          | .NeighborAdvertisement router solicited overrides target => do
            let self4 ← discovery.Link.advertised Mem self3 s.now target (router, solicited, overrides) read.tlla
            ok (true, self4)
          | .Redirect target destination => do
            let self4 ← discovery.Link.redirected Mem self3 s.now target destination read.tlla
            ok (true, self4)) = ok (true, s')
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_eq : es.flatMap (_root_.Link.Calls.rfc c).below = [.frame b]
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some s.now.val)
  clean : (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
      q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c s.now.val)
  preserved : RsFieldsPreserved s s'
  inv : StateInv c s' q'

/-- Shared read-and-dispatch tail of `discovery.Link.discovery` once
`owed_up_len ≤ 32` and `TimersQuiescent` hold, and a Neighbor Solicitation
finds room for its answer in the owed ring (`hroom`). -/
theorem discovery_read_dispatch_spec {c : _root_.Link.Calls.Config} (deps : NdRecvDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8) (env : ndwire.Envelope)
    (hstart : 40 ≤ env.start.val) (hlt : env.start.val < env.end.val)
    (hend : env.end.val ≤ p.val.length) (hsize : env.end.val - env.start.val ≤ 65535)
    (hroom : _root_.Link.byteAt (LinkLayerReceive.wireSlice p env.start.val env.end.val) 0 =
        _root_.Link.Nd.Kind.neighborSolicitation.type → s.owed_len.val < 8)
    (hup_len : s.owed_up_len.val ≤ 32)
    (hquiesc : TimersQuiescent s)
    (hcarries :
      let ip : _root_.Link.Nd.IpFields :=
        { src := ip6Of env.source, dst := ip6Of env.destination,
          hopLimit := env.hop_limit.val,
          extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
          securityOverhead := 0, checksumDestination := none }
      let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
      _root_.Link.Calls.CarriesNd b f ip icmp)
    (hrecog : c.station.recog.Recognizes f.dst) :
    ∃ s' es q', DiscoveryReadDispatchSpecPost c s q b p env s' es q' := by
  let ip : _root_.Link.Nd.IpFields :=
    { src := ip6Of env.source, dst := ip6Of env.destination,
      hopLimit := env.hop_limit.val,
      extensionHeaders := LinkLayerReceive.wireSlice p 40 env.start.val,
      securityOverhead := 0, checksumDestination := none }
  let icmp := LinkLayerReceive.wireSlice p env.start.val env.end.val
  obtain ⟨m0, hm0⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hm0_mono : q.nd.missedDeadline = true → m0 = true := fun h => hm0.mpr (Or.inl h)
  have hqat : q.at s.now.val = q := state_at_eq inv.clock_eq
  by_cases hdrop : (((¬ decide (_root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) (ip6Of env.destination))) ||
      (env.source = 1#u128)) || _root_.Link.Nd.isMulticast (ip6Of env.source)) = true
  · have hnot_cond : ¬ (q.nd.ipv6Disabled = false ∧ _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst ∧
        _root_.Link.Nd.isLoopback ip.src = false ∧ _root_.Link.Nd.isMulticast ip.src = false) := by
      rintro ⟨_, hident, hnlb, hnmc⟩
      have h1 : env.source ≠ 1#u128 := (ip6Of_not_loopback_iff env.source).mp hnlb
      simp [ip, hident, h1, hnmc] at hdrop
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
    have hstep_dis : _root_.Link.Calls.Step c q (.nd b f s.now.val ip icmp .discard false) q' := by
      refine LinkStep.nd_iff.mpr ⟨m0, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm0, outcome := ⟨rfl, by rw [hqat]⟩ }⟩
      simp only [hnot_cond, ↓reduceIte]
    refine ⟨s, [.nd b f s.now.val ip icmp .discard false], q',
      { run := ?_, runs := runs_single hstep_dis, below_eq := rfl, above_nil := rfl, up_nil := rfl,
        down_nil := rfl, time_ok := ?_, clean := ?_, preserved := rsFieldsPreserved_refl s,
        inv := inv.with_missedDeadline m0 hm0_mono }⟩
    · rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
      simp only [hdrop, ↓reduceIte]
    · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
    · intro hnm hnod
      have hmf : m0 = false := by
        cases h : m0 with
        | false => rfl
        | true =>
          exfalso
          rcases hm0.mp h with h1 | h2
          · rw [hnm] at h1; cases h1
          · exact hnod h2
      exact ⟨hmf, hnod⟩
  · have hdrop0 := hdrop
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_not, Bool.not_eq_true] at hdrop
    have hident : _root_.Link.Nd.Host.Identifies q.nd.own (fun _ => false) ip.dst := hdrop.1.1
    have hnlb : _root_.Link.Nd.isLoopback ip.src = false := (ip6Of_not_loopback_iff env.source).mpr hdrop.1.2
    have hnmc : _root_.Link.Nd.isMulticast ip.src = false := hdrop.2
    obtain ⟨ownSl, hown_ok, hown_val, -⟩ := deps.owned_spec s.nd inv.own_len_le
    obtain ⟨res, hread_ok, hread_spec⟩ :=
      LinkLayerReceive.read_spec inv p env hstart hlt hend hsize ownSl hown_val hquiesc.2.2
    cases res with
    | none =>
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m0 } }
      have hstep_dis : _root_.Link.Calls.Step c q (.nd b f s.now.val ip icmp .discard false) q' := by
        refine LinkStep.nd_iff.mpr ⟨m0, { clock_le := by rw [inv.clock_eq], ethernet := inv.bareIp_false, carries := hcarries, recognized := hrecog, receives := ?_, missed := hm0, outcome := ⟨rfl, by rw [hqat]⟩ }⟩
        simp only [inv.ipv6_enabled, inv.configured_mtu_bound, inv.enhancedDad_c, Bool.true_or, hident, hnlb, hnmc, and_self, ↓reduceIte]
        exact hread_spec
      refine ⟨s, [.nd b f s.now.val ip icmp .discard false], q',
        { run := ?_, runs := runs_single hstep_dis, below_eq := rfl, above_nil := rfl, up_nil := rfl,
          down_nil := rfl, time_ok := ?_, clean := ?_, preserved := rsFieldsPreserved_refl s,
          inv := inv.with_missedDeadline m0 hm0_mono }⟩
      · rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
        simp only [hdrop0, Bool.false_eq_true, ↓reduceIte]
        rw [hown_ok, Std.bind_ok]
        simp only [lift, array_as_ref_eq, Std.bind_ok]
        rw [hread_ok, Std.bind_ok]
      · intro e he; simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl
      · intro hnm hnod
        have hmf : m0 = false := by
          cases h : m0 with
          | false => rfl
          | true =>
            exfalso
            rcases hm0.mp h with h1 | h2
            · rw [hnm] at h1; cases h1
            · exact hnod h2
        exact ⟨hmf, hnod⟩
    | some rd =>
      obtain ⟨os, hrec, hslla, htlla, hmtu_bound, hmtu, hnonce⟩ := hread_spec
      change _root_.Link.Nd.ReceivesConfiguredFor true (q.nd.rx c s.now.val) ip icmp
        (.accept (LinkNdValidate.bodyView rd.header) os) at hrec
      -- Expire any expired anycast NAs before acting on the accepted message!
      obtain ⟨s_e, es_e, q_e, hexp_ok, hs_e_eq, hs_e_len, hrun_e, hsil_e, hqe_own, hqe_cache,
        hqe_routers, hqe_dest, hqe_vars, hqe_dis, hqe_clean, inv_e, hnoexp_e⟩ :
          ∃ s_e es_e q_e,
            (if s.owed_len > 0#usize then discovery.Link.expire_anycast_owed Mem s s.now else ok s) = ok s_e ∧
            s_e = { s with owed := s_e.owed, owed_start := s_e.owed_start, owed_len := s_e.owed_len } ∧
            s_e.owed_len.val ≤ s.owed_len.val ∧
            Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_e q_e ∧
            (∀ e ∈ es_e, SilentAt c s.now.val e) ∧
            q_e.nd.own = q.nd.own ∧ q_e.nd.cache = q.nd.cache ∧ q_e.nd.routers = q.nd.routers ∧
            q_e.nd.dest = q.nd.dest ∧ q_e.nd.vars = q.nd.vars ∧ q_e.nd.ipv6Disabled = q.nd.ipv6Disabled ∧
            (q.nd.missedDeadline = false → ¬ q.nd.Overdue c s.now.val →
              q_e.nd.missedDeadline = false ∧ ¬ q_e.nd.Overdue c s.now.val) ∧
            StateInv c s_e q_e ∧
            NoExpiredAnycast s_e := by
        by_cases hpos : s.owed_len > 0#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos)]
          exact deps.expire_anycast_owed_spec inv
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos)]
          have h0 : s.owed_len.val = 0 := by
            have : ¬ (0 < s.owed_len.val) := fun h => hpos (by scalar_tac)
            omega
          refine ⟨s, [], q, rfl, rfl, le_refl _, .nil rfl, (fun _ h => by cases h),
            rfl, rfl, rfl, rfl, rfl, rfl, (fun h1 h2 => ⟨h1, h2⟩), inv, ?_⟩
          intro out hout; rw [h0, ringElems_zero] at hout; simp [owedNds] at hout
      have hs_e_now : s_e.now = s.now := by rw [hs_e_eq]
      have hs_e_up : s_e.owed_up_len.val ≤ 32 := by rw [hs_e_eq]; exact hup_len
      have hs_e_quiesc : TimersQuiescent s_e := by
        unfold TimersQuiescent at hquiesc ⊢; rw [hs_e_eq]; exact hquiesc
      have hident_e : _root_.Link.Nd.Host.Identifies q_e.nd.own (fun _ => false) ip.dst := by
        rw [hqe_own]; exact hident
      have hrx_e : q_e.nd.rx c s_e.now.val = q.nd.rx c s.now.val := by
        rw [hs_e_now]
        unfold _root_.Link.Calls.NdState.rx
        have h1 : q_e.nd.firstHopRouter s.now.val = q.nd.firstHopRouter s.now.val := by
          funext a; simp only [_root_.Link.Calls.NdState.firstHopRouter, hqe_routers, hqe_cache, hqe_dest]
        have h2 : q_e.nd.assigned = q.nd.assigned := by
          funext a; simp only [_root_.Link.Calls.NdState.assigned, hqe_own]
        have h3 : q_e.nd.tentative = q.nd.tentative := by
          funext a; simp only [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test, hqe_own]
        rw [h1, h2, h3]
      have hrec_e : _root_.Link.Nd.ReceivesConfiguredFor true (q_e.nd.rx c s_e.now.val) ip icmp
          (.accept (LinkNdValidate.bodyView rd.header) os) := by
        rw [hrx_e]; exact hrec
      -- Builds the result from a run of the whole tail and the dispatched step's facts.
      have hfinish_e := fun {s' : ArrayLink} {es_d : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
          hrun_top
          (hrun_d : Machines.Rfc.Runs (fun x => x = q_e) (_root_.Link.Calls.Step c) es_d q')
          (hb_d : es_d.flatMap (_root_.Link.Calls.rfc c).below = [.frame b])
          (ha_d : es_d.flatMap (_root_.Link.Calls.rfc c).above = [])
          (hu_d : es_d.flatMap (_root_.Link.Calls.rfc c).up = [])
          (hd_d : es_d.flatMap (_root_.Link.Calls.rfc c).down = [])
          (ht_d : ∀ e ∈ es_d, (_root_.Link.Calls.rfc c).time e = none ∨
            (_root_.Link.Calls.rfc c).time e = some s_e.now.val)
          (hcl_d : ∀ e ∈ es_d, IsRecvCleanEv s_e.now.val e)
          (hrs_d : RsFieldsPreserved s_e s')
          (inv' : StateInv c s' q') =>
        ({ run := hrun_top
           runs := runs_append hrun_e hrun_d
           below_eq := by rw [List.flatMap_append, flatMap_silent_below hsil_e, List.nil_append, hb_d]
           above_nil := by rw [List.flatMap_append, flatMap_silent_above hsil_e, List.nil_append, ha_d]
           up_nil := by rw [List.flatMap_append, flatMap_silent_up hsil_e, List.nil_append, hu_d]
           down_nil := by rw [List.flatMap_append, flatMap_silent_down hsil_e, List.nil_append, hd_d]
           time_ok := fun e he => (List.mem_append.mp he).elim (fun h1 => (hsil_e e h1).time_eq) (fun h2 => hs_e_now ▸ ht_d e h2)
           clean := fun hnm hnod => by
            obtain ⟨hnm_e, hnod_e⟩ := hqe_clean hnm hnod
            have hnoexp_q := no_expired_of_clean_noExpiredAnycast inv_e hnoexp_e hnm_e (hs_e_now.symm ▸ hnod_e)
            have hcomp_e : OwedNsReachCompat q_e.nd := by
              intro a act hm
              have hm' := inv_e.owedNs_perm.mem_iff.mp hm
              rw [List.mem_filterMap] at hm'
              obtain ⟨nb, hnb, hfm⟩ := hm'
              by_cases hnz : nb.address = 0#u128
              · simp [hnz] at hfm
              · simp only [hnz, beq_iff_eq, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at hfm
                obtain ⟨act', hws, hax, _⟩ := hfm
                have hsome : ∃ en, q_e.nd.cache a = some en := by
                  have hwant : nb.want_ns ≠ .Nothing := by
                    intro h; rw [h] at hws; simp [readSolicit] at hws
                  rw [← hax]
                  exact ⟨_, LinkLayerNdCore.cache_of_live inv_e hnb hnz
                    (LinkLayerNdCore.live_of_want inv_e hnb hnz hwant)⟩
                obtain ⟨en, hca⟩ := hsome
                have hcompat := owedNs_reach_compat inv_e hca
                exact ⟨fun h => by subst h; simp [hca, hcompat.1 hm],
                       fun h => by subst h; simp [hca, hcompat.2 hm]⟩
            obtain ⟨h1, h2, -, -⟩ := runs_recv_clean_preserves hrun_d hcl_d hnm_e (hs_e_now.symm ▸ hnod_e) hcomp_e hnoexp_q
            exact ⟨h1, hs_e_now ▸ h2⟩
           preserved := rsFieldsPreserved_trans (by rw [hs_e_eq]; exact rsFieldsPreserved_refl s) hrs_d
           inv := inv' } : DiscoveryReadDispatchSpecPost c s q b p env s' (es_e ++ es_d) q')
      cases hhdr : rd.header with
      | RouterSolicitation =>
        obtain ⟨me, hme⟩ := _root_.Link.Calls.exists_missedAt c q_e.nd s_e.now.val
        have hme_mono : q_e.nd.missedDeadline = true → me = true := fun h => hme.mpr (Or.inl h)
        have hme_or : (q_e.nd.missedDeadline || me) = me := by
          cases hqm : q_e.nd.missedDeadline <;> simp [*]
        have hqat_e : q_e.at s_e.now.val = q_e := state_at_eq inv_e.clock_eq
        let q' : _root_.Link.Calls.State := { q_e with nd := { q_e.nd with missedDeadline := me } }
        have hstep_rs : _root_.Link.Calls.Step c q_e (.nd b f s_e.now.val ip icmp (.accept .rs os) false) q' := by
          refine LinkStep.nd_iff.mpr ⟨me,
            { clock_le := by rw [inv_e.clock_eq]
              ethernet := inv_e.bareIp_false
              carries := hcarries
              recognized := hrecog
              receives := ?_
              missed := hme
              outcome := ⟨q_e.nd, rfl, by simp, ?_⟩ }⟩
          · simp only [inv_e.ipv6_enabled, inv_e.configured_mtu_bound, inv_e.enhancedDad_c, Bool.true_or, hident_e, hnlb, hnmc, and_self, ↓reduceIte]
            simpa [hhdr, LinkNdValidate.bodyView] using hrec_e
          · simp [q', hqat_e, hme_or]
        exact ⟨s_e, es_e ++ [.nd b f s_e.now.val ip icmp (.accept .rs os) false], q',
          hfinish_e (by
            rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
            simp only [hdrop0, Bool.false_eq_true, ↓reduceIte]
            rw [hown_ok, Std.bind_ok]
            simp only [lift, array_as_ref_eq, Std.bind_ok]
            rw [hread_ok, Std.bind_ok]
            dsimp only
            rw [hexp_ok, Std.bind_ok]
            simp only [hhdr]
            ) (runs_single hstep_rs) rfl rfl rfl rfl
            (fun e he => by simp only [List.mem_singleton] at he; subst he; exact Or.inr rfl)
            (fun e he => by simp only [List.mem_singleton] at he; subst he; rfl)
            (rsFieldsPreserved_refl s_e) (inv_e.with_missedDeadline me hme_mono)⟩
      | RouterAdvertisement hop managed other lifetime reachable_time retrans_timer =>
        obtain ⟨s', es_d, q', ra_post⟩ :=
          router_advertised_spec deps inv_e b f ip icmp env rd hop managed other lifetime
            reachable_time retrans_timer os hs_e_up hs_e_quiesc.2.2 hnoexp_e hcarries hrecog hident_e
            hnlb hnmc rfl hhdr hrec_e hslla hmtu_bound hmtu
        have hra_ok := ra_post.run
        rw [hs_e_now] at hra_ok
        exact ⟨s', es_e ++ es_d, q', hfinish_e (by
            rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
            simp only [hdrop0, Bool.false_eq_true, ↓reduceIte]
            rw [hown_ok, Std.bind_ok]
            simp only [lift, array_as_ref_eq, Std.bind_ok]
            rw [hread_ok, Std.bind_ok]
            dsimp only
            rw [hexp_ok, Std.bind_ok]
            simp only [hhdr]
            rw [hra_ok, Std.bind_ok]
            ) ra_post.runs ra_post.below_eq ra_post.above_nil ra_post.up_nil ra_post.down_nil
          ra_post.time_ok ra_post.clean ra_post.preserved ra_post.inv⟩
      | NeighborSolicitation target =>
        have hrec_ns : _root_.Link.Nd.ReceivesConfiguredFor true (q_e.nd.rx c s_e.now.val) ip icmp (.accept (.ns (ip6Of target)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        obtain ⟨s', es_d, q', ns_post⟩ :=
          solicited_spec deps inv_e b f ip icmp env target rd os
            (by have h1 := hroom (receives_accept_ns hrec_ns).1; omega) hs_e_up hs_e_quiesc
            hcarries hrecog hident_e rfl rfl hnlb hnmc hrec_ns hslla hnonce
        have hsol_ok := ns_post.run
        rw [hs_e_now] at hsol_ok
        exact ⟨s', es_e ++ es_d, q', hfinish_e (by
            rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
            simp only [hdrop0, Bool.false_eq_true, ↓reduceIte]
            rw [hown_ok, Std.bind_ok]
            simp only [lift, array_as_ref_eq, Std.bind_ok]
            rw [hread_ok, Std.bind_ok]
            dsimp only
            rw [hexp_ok, Std.bind_ok]
            simp only [hhdr]
            rw [hsol_ok, Std.bind_ok]
            ) ns_post.runs ns_post.below_eq ns_post.above_nil ns_post.up_nil ns_post.down_nil
          ns_post.time_ok ns_post.clean ns_post.preserved ns_post.inv⟩
      | NeighborAdvertisement router solicited overrides target =>
        have hrec_na : _root_.Link.Nd.ReceivesConfiguredFor true (q_e.nd.rx c s_e.now.val) ip icmp
            (.accept (.na router solicited overrides (ip6Of target)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        obtain ⟨s', es_d, q', na_post⟩ :=
          advertised_spec deps inv_e b f ip icmp router solicited overrides target rd.tlla os hs_e_up
            hcarries hrecog hident_e hnlb hnmc hrec_na htlla
        have hadv_ok := na_post.run
        rw [hs_e_now] at hadv_ok
        exact ⟨s', es_e ++ es_d, q', hfinish_e (by
            rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
            simp only [hdrop0, Bool.false_eq_true, ↓reduceIte]
            rw [hown_ok, Std.bind_ok]
            simp only [lift, array_as_ref_eq, Std.bind_ok]
            rw [hread_ok, Std.bind_ok]
            dsimp only
            rw [hexp_ok, Std.bind_ok]
            simp only [hhdr]
            rw [hadv_ok, Std.bind_ok]
            ) na_post.runs na_post.below_eq na_post.above_nil na_post.up_nil na_post.down_nil
          na_post.time_ok na_post.clean na_post.preserved na_post.inv⟩
      | Redirect target destination =>
        have hrec_rd : _root_.Link.Nd.ReceivesConfiguredFor true (q_e.nd.rx c s_e.now.val) ip icmp
            (.accept (.redirect (ip6Of target) (ip6Of destination)) os) := by
          rw [hhdr] at hrec_e; simpa [LinkNdValidate.bodyView, ip6Of_eq_linkWire] using hrec_e
        obtain ⟨s', es_d, q', rd_post⟩ :=
          redirected_spec deps inv_e b f ip icmp target destination rd.tlla os
            hcarries hrecog hident_e hnlb hnmc hrec_rd htlla
        have hred_ok := rd_post.run
        rw [hs_e_now] at hred_ok
        exact ⟨s', es_e ++ es_d, q', hfinish_e (by
            rw [deps.listens_spec inv env.destination, Std.bind_ok, is_multicast_ok, Std.bind_ok]
            simp only [hdrop0, Bool.false_eq_true, ↓reduceIte]
            rw [hown_ok, Std.bind_ok]
            simp only [lift, array_as_ref_eq, Std.bind_ok]
            rw [hread_ok, Std.bind_ok]
            dsimp only
            rw [hexp_ok, Std.bind_ok]
            simp only [hhdr]
            rw [hred_ok, Std.bind_ok]
            ) rd_post.runs rd_post.below_eq rd_post.above_nil rd_post.up_nil rd_post.down_nil
          rd_post.time_ok rd_post.clean rd_post.preserved rd_post.inv⟩

end LinkLayerNdRecv
