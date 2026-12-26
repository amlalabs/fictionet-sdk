import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Wire.EmitDad
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Progress.Deadline
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Nd.Wire
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Quiet
import LinkLayer.Inv.State.QuietNext
import LinkLayer.Top.Deps.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Lemmas.Progress.StateAgree
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `silentAt_runs_preserves_not_overdue`, `send6_nud_preserves`, `send6_preserves_not_overdue`, `nd_ready_len_zero_of_lt_due`, `FlushExpiredCleanPost`, `flush_expired_clean`, and more. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerTop

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize) (Std.Array fictionet_layer_link.OwedUp 32#usize))

local macro "linkTakes!" : term =>
  `(fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple memInst!)

local macro "macOf!" a:term:max : term =>
  `(Vector.ofFn fun i : Fin 6 => _root_.Link.ofWire (($a).val.getD i.val 0#u8))

local macro "bytes4!" a:term:max : term =>
  `((Wire.beBytes 4 ($a).val).map _root_.Link.ofWire)

local macro "bytes16!" a:term:max : term =>
  `((Wire.beBytes 16 ($a).val).map _root_.Link.ofWire)

local macro "readSendRefusal!" f:term:max : term =>
  `(match ($f : fictionet_interface_datagrams.SendRefusal) with
    | .Arguments => StackBoundary.SendRefusal.arguments
    | .NoRoute => StackBoundary.SendRefusal.noRoute
    | .TooLarge _ => StackBoundary.SendRefusal.tooLarge
    | .LocalNetwork => StackBoundary.SendRefusal.localNetwork
    | .AddressUnreachable6 => StackBoundary.SendRefusal.addressUnreachable6)

local macro "readAddress!" a:term:max : term =>
  `(match ($a : fictionet_core.addresses.Address) with
    | .V4 b => b.val.map _root_.Link.ofWire
    | .V6 b => b.val.map _root_.Link.ofWire)

local macro "readAddressReport!" r:term:max : term =>
  `(match ($r : fictionet_interface_packets.AddressReport) with
    | .Assigned a => StackBoundary.AddressReport.assigned (bytes16! a)
    | .Duplicate a d => StackBoundary.AddressReport.duplicate (bytes16! a) d
    | .Preferred a => StackBoundary.AddressReport.preferred (bytes16! a)
    | .Deprecated a => StackBoundary.AddressReport.deprecated (bytes16! a)
    | .Invalid a => StackBoundary.AddressReport.invalid (bytes16! a))

local macro "readParameters!" p:term:max : term =>
  `(StackBoundary.LinkParameters.mk ($p).link_mtu.val ($p).cur_hop_limit.val)

local macro "linkReading!" : term =>
  `(Machines.Reading.mk
      (B := _root_.Link.Calls.Below) (U := _root_.Link.Calls.Up)
      (W := _root_.Link.Calls.Above) (D := _root_.Link.Calls.Down)
      (B' := Machines.Calls.Took (fictionet_interface_frames.Wire (Aeneas.Std.Slice Aeneas.Std.U8))
        fictionet_interface_datagrams.SendRefusal)
      (U' := Machines.Calls.Told (fictionet_interface_packets.ToIp (Aeneas.Std.Slice Aeneas.Std.U8))
        fictionet_interface_packets.LinkAnswer fictionet_interface_datagrams.SendRefusal)
      (W' := Machines.Calls.Asked (fictionet_interface_packets.Frame Aeneas.Std.U32)
        fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
      (D' := Machines.Calls.Item fictionet_interface_frames.Device fictionet_interface_frames.Device)
      (fun _ t => match t with
        | .record w => _root_.Link.Calls.Below.frame (w.bytes.val.map _root_.Link.ofWire)
        | .never f => _root_.Link.Calls.Below.deviceRefused (readSendRefusal! f))
      (fun _ a => match a with
        | .unit rq body =>
            _root_.Link.Calls.Above.send
              ⟨readAddress! rq.next_hop, body.map _root_.Link.ofWire, rq.tos.val⟩
        | .request rq =>
            _root_.Link.Calls.Above.sendRequest (readAddress! rq.next_hop) rq.bytes.val
        | .refusal _ => _root_.Link.Calls.Above.taken
        | .call q => match q with
          | .Address4 (.Install addr) =>
              _root_.Link.Calls.Above.address4 (.install (bytes4! addr))
          | .Address4 (.Withdraw addr) =>
              _root_.Link.Calls.Above.address4 (.withdraw (bytes4! addr))
          | .Address (.Install addr anyc pref val) =>
              _root_.Link.Calls.Above.request
                (.install (bytes16! addr) anyc (pref.map (·.val)) (val.map (·.val)))
          | .Address (.Withdraw addr) =>
              _root_.Link.Calls.Above.request (.withdraw (bytes16! addr))
          | .Confirm cf =>
              _root_.Link.Calls.Above.confirm ⟨bytes16! cf.neighbor⟩
          | .Report addr =>
              _root_.Link.Calls.Above.queryReport (bytes16! addr)
          | .Parameters =>
              _root_.Link.Calls.Above.queryParameters)
      (fun t u => match t with
        | .record x => u = match x with
          | .Packet (.Ipv4 b cst) =>
              _root_.Link.Calls.Up.ip (.ipv4 (b.val.map _root_.Link.ofWire)
                (match cst with
                  | .Unicast => StackBoundary.LinkCast.unicast
                  | .Multicast => StackBoundary.LinkCast.multicast
                  | .Broadcast => StackBoundary.LinkCast.broadcast))
          | .Packet (.Ipv6 b m) =>
              _root_.Link.Calls.Up.ip (.ipv6 (b.val.map _root_.Link.ofWire) m)
          | .Packet (.Failure fl) =>
              _root_.Link.Calls.Up.ip (.failure
                { ipv6 := match fl.destination with | .V4 _ => false | .V6 _ => true
                  source := readAddress! fl.source
                  destination := readAddress! fl.destination
                  tos := fl.tos.val
                  nextHop := readAddress! fl.next_hop })
          | .Address r => _root_.Link.Calls.Up.report (readAddressReport! r)
          | .Parameters p => _root_.Link.Calls.Up.parameters (readParameters! p)
          | .Unreachable un => _root_.Link.Calls.Up.unreachable (readAddress! un.next_hop)
        | .answer a => u = match a with
          | .Done => _root_.Link.Calls.Up.answerDone
          | .Reported r => _root_.Link.Calls.Up.answerReport (some (readAddressReport! r))
          | .Unreported => _root_.Link.Calls.Up.answerReport none
          | .Parameters p => _root_.Link.Calls.Up.answerParameters (readParameters! p)
        | .never f => u = _root_.Link.Calls.Up.sendRefused (readSendRefusal! f))
      (fun d o => match d with
        | .unit _ body => o = _root_.Link.Calls.Down.frame (body.map _root_.Link.ofWire)
        | .request _ => o = _root_.Link.Calls.Down.deviceRequest
        | .refusal _ => False)
      none)

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun _ _ => True))

local macro "linkCfg!" address:term:max individual:term:max reachable:term:max : term =>
  `(_root_.Link.Calls.Config.mk
      { st := ⟨_root_.Link.Arp.hrdEthernet, ($address).val.map _root_.Link.ofWire, []⟩
        recog := ⟨macOf! ($address), ($individual), _root_.Link.Eth.isGroup, fun _ g => g, false⟩
        timeout := fictionet_layer_link.KEEP_MS.val
        flushes := ⟨by simp, by simp [LinkEffect.keep_ms_eq]⟩ }
      ⟨1500, 0, 30000, ($reachable), 1000⟩
      1
      false
      600
      198
      1000
      false
      (some 4)
      (some 4)
      (some 16)
      (some 32)
      false)

local macro "validCfg!" config:term:max : term =>
  `(($config).addresses.val ≤ 4 ∧ ($config).neighbours.val ≤ 8 ∧ ($config).addresses6.val ≤ 4 ∧
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).destinations6.val ≤ 8 ∧ ($config).owed.val ≤ 8)

/-- Multi-step lift of `silentAt_step_preserves_not_overdue`. -/
theorem silentAt_runs_preserves_not_overdue {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, LinkLayerNdCore.SilentAt c t e)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  induction hrun with
  | nil h => subst h; exact ⟨hnm, hnod, hnd_own, hmatch⟩
  | snoc _ hstep ih =>
    obtain ⟨hnm1, hnod1, hnd1, hm1⟩ := ih (fun e he => hsil e (List.mem_append_left _ he))
    exact silentAt_step_preserves_not_overdue hstep
      (hsil _ (List.mem_append_right _ (List.mem_singleton_self _))) hnm1 hnod1 hnd1 hm1

/-- Helper for `send6_preserves_not_overdue`: applying `nudStep (some en) (.send en.isRouter)` to a
state `q1` preserves `missedDeadline = false ∧ ¬ Overdue ∧ Nodup ∧ OwedNsMatchesCache`. -/
private theorem send6_nud_preserves {c : _root_.Link.Calls.Config} {t : Nat}
    {q1 : _root_.Link.Calls.State} {hop : _root_.Link.Nd.Ip6} {en : _root_.Link.Nd.Host.Entry}
    (hc : q1.nd.cache hop = some en) (hne_inc : en.reach ≠ .incomplete)
    (hq1_nm : q1.nd.missedDeadline = false) (hq1_nod : ¬ Late c q1.nd t)
    (hq1_own : (q1.nd.own.map (·.address)).Nodup) (hq1_match : OwedNsMatchesCache q1.nd) :
    let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
    let nd' := (q1.nd.setEntry t hop ns.1 false).act hop ns.2
    nd'.missedDeadline = false ∧ ¬ Late c nd' t ∧
      (nd'.own.map (·.address)).Nodup ∧ OwedNsMatchesCache nd' := by
  dsimp only
  cases hr : en.reach with
  | incomplete => exact absurd hr hne_inc
  | stale =>
    have hnud : _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter) =
        (some { en with reach := .delay }, []) := by simp [_root_.Link.Nd.Host.nudStep, hr]
    rw [hnud]
    refine ⟨hq1_nm, ?_, hq1_own, ?_⟩
    · intro hod; apply hq1_nod; refine ⟨hod.1, ?_⟩
      rcases hod.2 with h1 | ⟨x, en', hcx, hcas⟩ | ⟨x, act', hmem, hlt⟩ | ⟨sol, hsol, hany, hready, hlt⟩ | h5
      · exact Or.inl h1
      · by_cases hxh : x = hop
        · subst hxh; exfalso
          simp [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hc, hr] at hcx hcas
          subst hcx
          omega
        · right; left
          simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxh, ↓reduceIte] at hcx hcas
          refine ⟨x, en', hcx, ?_⟩
          rcases hcas with h | ⟨hr', hnm', hnu', hlt⟩
          · exact Or.inl h
          · exact Or.inr ⟨hr',
              fun h => hnm' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxh]⟩)),
              fun h => hnu' (List.mem_append_left _ (List.mem_filter.mpr ⟨h, by simp [hxh]⟩)), hlt⟩
      · simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
          List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hmem hlt
        by_cases hxh : x = hop
        · subst hxh; simp at hmem
        · simp only [hxh] at hlt
          exact Or.inr (Or.inr (Or.inl ⟨x, act', hmem.1, hlt⟩))
      · right; right; right; left
        have hsol0 : sol ∈ q1.nd.owedNa := by
          simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using hsol
        refine ⟨sol, hsol0, hany, ?_, hlt⟩
        rcases hready with hu0 | hres
        · exact Or.inl hu0
        · right
          by_cases hxh : sol.ip.src = hop
          · subst hxh; simp [hc, hr]
          · simpa [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, hxh] using hres
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
    · intro x act' hx
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        List.filter_nil, List.map_nil, List.append_nil, List.mem_filter] at hx ⊢
      by_cases hxh : x = hop
      · subst hxh; simp at hx
      · simp only [hxh, ↓reduceIte]; exact hq1_match x act' hx.1
  | reachable | delay | probe =>
    have hnud : _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter) = (some en, []) := by
      simp [_root_.Link.Nd.Host.nudStep, hr]
    have hnd_eq : (q1.nd.setEntry t hop (some en) false).act hop [] = q1.nd := by
      have hns_f : (q1.nd.owedNs.filter fun p =>
          if p.1 = hop then (p.2 == .multicastNs && (en.reach == .incomplete)) ||
            (p.2 == .unicastNs && (en.reach == .probe)) else true) = q1.nd.owedNs := by
        apply List.filter_eq_self.mpr
        intro ⟨x, act'⟩ hm'
        by_cases hxh : x = hop
        · subst hxh
          obtain ⟨en1, hce1, hcas⟩ := hq1_match x act' hm'
          rw [hc] at hce1; cases hce1
          rcases hcas with ⟨rfl, hr1⟩ | ⟨rfl, hr1⟩ <;> simp [hr1]
        · simp [hxh]
      cases hq1nd : q1.nd
      simp only [_root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry,
        _root_.Link.Calls.pushOwedUp_nil,
        List.contains_nil, List.filter_nil, List.map_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
      rw [hq1nd] at hc hns_f
      dsimp only at hc hns_f
      simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.or_false, Bool.false_eq_true, and_false, ↓reduceIte]
      congr 1
      funext x; by_cases hxh : x = hop <;> simp [hxh, hc]
    rw [hnud]; dsimp only; rw [hnd_eq]
    exact ⟨hq1_nm, hq1_nod, hq1_own, hq1_match⟩

/-- `Step.send6` at time `t` preserves `missedDeadline = false ∧ ¬ Overdue c t ∧ Nodup ∧ OwedNsMatchesCache`. -/
theorem send6_preserves_not_overdue {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {f : StackBoundary.Frame} {hop : _root_.Link.Nd.Ip6}
    {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (hstep : _root_.Link.Calls.Step c q (.send6 t f hop r w) q')
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  replace hstep := LinkStep.send6_iff.mp hstep
  obtain ⟨m, hstep⟩ := hstep
  have hm := hstep.missed
  have hrest := hstep.next
  have hm_f : m = false := by
    cases hmv : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hmv with h1 | h2
      · rw [hnm] at h1; cases h1
      · exact hnod (.of_overdue h2)
  cases hmc : _root_.Link.Nd.isMulticast hop with
  | true =>
    simp only [hmc, Bool.true_or, ↓reduceIte] at hrest; subst hrest
    exact ⟨hm_f, hnod, hnd_own, hmatch⟩
  | false =>
    simp only [hmc, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨en, m', hc, hne_inc, -, -, hq'⟩ := hrest
    cases hdu : (_root_.Link.Nd.isMulticast (_root_.Link.Nd.ip6At f.bytes 24) ||
        _root_.Link.Nd.isUnspecified (_root_.Link.Nd.ip6At f.bytes 24)) with
    | true =>
      simp only [hdu, ↓reduceIte] at hq'
      subst hq'
      exact send6_nud_preserves (q1 := { q.at t with nd := { q.nd with missedDeadline := m } })
        hc hne_inc hm_f hnod hnd_own hmatch
    | false =>
      simp only [hdu, Bool.false_eq_true, ↓reduceIte] at hq'
      subst hq'
      exact send6_nud_preserves
        (q1 := { q.at t with nd := { q.nd with dest := q.nd.dest.sent (_root_.Link.Nd.ip6At f.bytes 24) hop, missedDeadline := m } })
        hc hne_inc hm_f hnod hnd_own hmatch

/-- Under `StateInv c s q` and `SolicitAtInv s`, if `s.now < s.due` then `nd_ready_len s s.now = 0`. -/
theorem nd_ready_len_zero_of_lt_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (hlt : s.now.val < s.due.val) :
    ∀ len, discovery.Link.nd_ready_len Mem s s.now = ok len → len.val = 0 := by
  intro len hlen
  obtain ⟨len', dad, ns, src, rs, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
  have hdad := nd_ready_len_post.dad_run
  have hns := nd_ready_len_post.ns_run
  have hsrc := nd_ready_len_post.assigned
  have hrs := nd_ready_len_post.rs_run
  have hrl := nd_ready_len_post.len_run
  have hiff0 := nd_ready_len_post.len_zero_iff
  rw [hlen, ok.injEq] at hrl; subst hrl
  apply hiff0.mpr
  refine ⟨?_, ?_, ?_⟩
  · -- `dad.val = s.nd.own_len.val`
    obtain ⟨dad', ready_dad_post⟩ :=
      LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
    have hdad' := ready_dad_post.run
    have hdad_le := ready_dad_post.le
    have hdad_found := ready_dad_post.found
    rw [hdad, ok.injEq] at hdad'; subst hdad'
    by_contra hne
    have hlt_d : dad.val < s.nd.own_len.val := by omega
    obtain ⟨o, ho, htent, hlt_tr, -, hpass⟩ := hdad_found hlt_d
    have hdb := inv.due_bound.2.1 dad.val hlt_d o ho htent
    have hdad1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
    have hs0 : o.dad.sent.val = 0 := by omega
    have h_dad := inv.own_dad_inv dad.val hlt_d o ho htent
    have hst_le := h_dad.started_le
    have hsent0 := h_dad.unsent
    obtain ⟨-, hdl⟩ := hsent0 hs0
    have hra : ownRetryAt o s.nd.retrans_ms ≤ s.now.val := by
      unfold ownRetryAt
      cases hr : o.refused with
      | Never => exact Nat.zero_le _
      | At t => exact hpass t hr
    have hact : activeAt (max (q.nd.started (ip6Of o.address)) (ownRetryAt o s.nd.retrans_ms)) ≤
        max (q.nd.started (ip6Of o.address)) (ownRetryAt o s.nd.retrans_ms) := Nat.min_le_left _ _
    omega
  · -- `ns.val = 8`
    obtain ⟨ns', src', ready_ns_post⟩ :=
      LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
    have hns' := ready_ns_post.run
    have hns_le := ready_ns_post.idx_le
    have hns_found := ready_ns_post.found
    rw [hns, ok.injEq] at hns'; subst hns'
    by_contra hne
    have hlt_n : ns.val < 8 := by omega
    obtain ⟨source, n, hn, hnz, hwn, hsp⟩ := hns_found hlt_n
    have sends : ¬ awaitsTest s.nd := fun waits =>
      source ((Library.ok_inj (ready_ns_post.assigned.symm.trans
        (LinkLayerNdCore.assigned_source_eq s.nd inv.own_len_le))).trans waits.1)
    have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
    have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).2 hwn
    have hwr_le : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤ s.now.val := by
      cases hwm : n.ns_spaced_from with
      | Never => simp [whenReady]
      | At t0 =>
        rw [hwm] at hsp
        simp only [whenReady]; omega
    have hact : nsDueAt s.nd n.ns_spaced_from ≤
        whenReady n.ns_spaced_from s.nd.retrans_ms.val := by
      rw [nsDueAt_sends sends]; exact Nat.min_le_left _ _
    omega
  · -- `rs = false`
    obtain ⟨rs', hrs', hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s s.now
    rw [hrs, ok.injEq] at hrs'; subst hrs'
    cases hrsv : rs with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨hsa_ne, -, hcas⟩ := hrs_iff.mp hrsv
      have hdb := inv.due_bound.1
      rcases hsol hsa_ne with ⟨hs0, hsa_eq⟩ | ⟨hpos, -, l, hl_eq, hsa_eq⟩
      · rcases hcas with ⟨-, hle_d⟩ | ⟨hne0, -⟩
        · have hact : activeAt (s.nd.enabled_at.val + s.nd.rs_delay.val) ≤
              s.nd.enabled_at.val + s.nd.rs_delay.val := Nat.min_le_left _ _
          omega
        · exact hne0 hs0
      · rcases hcas with ⟨hs0, -⟩ | ⟨-, hlr⟩
        · have : s.nd.solicitations.val = 0 := by rw [hs0]; rfl
          omega
        · rw [hl_eq] at hlr
          have hact : activeAt (l.val + 4000) ≤ l.val + 4000 := Nat.min_le_left _ _
          omega

/-- What `flush_expired_clean` gives about `es`, `q'`. -/
structure FlushExpiredCleanPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : (∀ e ∈ es,
      LinkSilentStamped c q.arp.clock e)
  clock_eq : q'.arp.clock = q.arp.clock
  asked_eq : q'.arp.asked = q.arp.asked
  table_sublist : q'.arp.table.Sublist q.arp.table
  inv : StateInv c s q'
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout)
  clean : (∀ t, q.arp.clock ≤ t → SettledAt c s q t → SettledAt c s q' t)
  quiet : Quiet c s q'
  flushes : ∀ e ∈ es, ∃ entry after, e = .station (.flush q.arp.clock entry after)

/-- `StateInv.flush_expired` preserves `SettledAt` and does not modify `s`. -/
theorem flush_expired_clean {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (quiet : Quiet c s q) :
    ∃ es q', FlushExpiredCleanPost c s q es q' := by
  obtain ⟨es, q', run, silent, clock, asked, valid, sublist, fresh, sameNd, flushes⟩ := inv.flush_expired_with_nd
  have keep : ∀ time, q.arp.clock ≤ time → SettledAt c s q time → SettledAt c s q' time := by
    intro time bound clean
    have notOverdue : ¬ q.nd.Overdue c q.arp.clock :=
      fun overdue => clean.2.1 (LinkLayerProgress.overdue_mono overdue bound
        (no_deferral_of_quiet inv quiet clean.1 (le_of_eq inv.clock_eq.symm) overdue))
    have nd := sameNd clean.1 notOverdue
    have current : s.now.val ≤ time := by rwa [← inv.clock_eq]
    exact settledAt_of_not_overdue valid current (by rw [nd]; exact clean.1) (by rw [nd]; exact clean.2.1)
  exact ⟨es, q', { runs := run,
                   silent := silent,
                   clock_eq := clock,
                   asked_eq := asked,
                   table_sublist := sublist,
                   inv := valid,
                   fresh := fresh,
                   clean := keep,
                   flushes := flushes,
                   quiet := Quiet.of_clean run inv quiet (le_refl _)
                     (fun e he t heq => by
                       have hb := (silent e he).below_nil
                       subst heq
                       simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb)
                     (keep s.now.val (le_of_eq inv.clock_eq)) }⟩

/-- What `write_request_preserves_nd` gives about `s'`, `out'`, `es`, `q'`. -/
structure WriteRequestPreservesNdPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (out : Slice U8) (s' : ArrayLink) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.write_request Mem s out = ok (s', out')
  out_len : out'.val.length = 60
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_out : (es.flatMap (_root_.Link.Calls.rfc c).below) = []
  above_out : (es.flatMap (_root_.Link.Calls.rfc c).above) = []
  up_out : (es.flatMap (_root_.Link.Calls.rfc c).up) = []
  down_frame : (es.flatMap (_root_.Link.Calls.rfc c).down) = [.frame (out'.val.map _root_.Link.ofWire)]
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s' q'
  nd_eq : s'.nd = s.nd
  table_held : (∀ entry ∈ q.arp.table, ArpEntryHasRow s entry) →
    ∀ entry ∈ q'.arp.table, ArpEntryHasRow s' entry
  requests_recorded : ArpRequestsRecorded s q → ArpRequestsRecorded s' q'
  clean : (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val)
  no_dad_frames : FramesNotDad c es

/-- `Link.write_request` preserves `StateInv`, `s.nd`, and `CleanAt` (using `flush_expired_clean`
followed by a single `.station (.request ...)` step). -/
theorem write_request_preserves_nd {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (idx : Usize)
    (hwanted : fictionet_layer_link.Link.wanted Mem s s.now = ok idx)
    (hidx_lt : idx.val < 8) (out : Slice U8) (hout_len : out.val.length = 60) :
    ∃ s' out' es q', WriteRequestPreservesNdPost c s q out s' out' es q' := by
  obtain ⟨s', out', events, q', write_request_post⟩ := write_request_spec inv idx hwanted hidx_lt out hout_len
  have read := write_request_post.run
  have length := write_request_post.out_len
  have run := write_request_post.runs
  have below := write_request_post.below_out
  have above := write_request_post.above_out
  have up := write_request_post.up_out
  have down := write_request_post.down_frame
  have times := write_request_post.time_ok
  have valid := write_request_post.inv
  have nd := write_request_post.nd_eq
  have clock := write_request_post.now_eq
  have sameNd := write_request_post.nd_same
  have notDad := write_request_post.not_dad
  refine ⟨s', out', events, q', { run := read,
                                  out_len := length,
                                  runs := run,
                                  below_out := below,
                                  above_out := above,
                                  up_out := up,
                                  down_frame := down,
                                  time_ok := times,
                                  inv := valid,
                                  nd_eq := nd,
                                  table_held := write_request_post.table_held,
                                  requests_recorded := write_request_post.requests_recorded,
                                  clean := ?_,
                                  no_dad_frames := notDad }⟩
  intro clean
  have frame := sameNd clean.1 clean.settled.2.1
  exact cleanAt_of_not_overdue valid (by rw [clock]) (by rw [frame]; exact clean.1)
    (by rw [frame]; exact clean.2.1)

/-! ### Trivial `Takes` / `Layer` / `Holds` trait method specs (self-contained) -/

/-- Postcondition for `Takes.refused` at the top layer. -/
structure RefusedSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) (now : U64) (why : fictionet_interface_packets.Taken) : Prop where
  refused_ok : linkTakes.refused s now why = ok s
  step : _root_.Link.Calls.Step c q (.station .taken) q
  below_nil : (_root_.Link.Calls.rfc c).below (.station .taken) = []
  above_eq : (_root_.Link.Calls.rfc c).above (.station .taken) = [.taken]
  up_nil : (_root_.Link.Calls.rfc c).up (.station .taken) = []
  down_nil : (_root_.Link.Calls.rfc c).down (.station .taken) = []
  time_none : (_root_.Link.Calls.rfc c).time (.station .taken) = none
  inv : StateInv c s q

theorem refused_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (now : U64) (why : fictionet_interface_packets.Taken) :
    RefusedSpecPost c s q now why := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, inv⟩
  exact LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := rfl, missed := rfl, next := (by cases q; rfl), ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inl rfl }⟩

theorem scratch_slice_ok (n : Usize) (hle : n.val ≤ 96) :
    ∃ (s1 : Slice U8) (back : Slice U8 → Std.Array U8 96#usize),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := n } = ok (s1, back) ∧
      s1.length = n.val := by
  unfold core.array.Array.index_mut
  have hlen : n.val ≤ (Array.repeat 96#usize 0#u8).to_slice.length := by
    simp [Slice.length, Array.val_to_slice, Array.repeat_val]; exact hle
  obtain ⟨⟨s1, b⟩, hs1, -, hs1_len, -⟩ := LinkStationSend.ok_of_spec (show
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 96#usize 0#u8).to_slice { «end» := n } ⦃ p =>
        p.1.val = (Array.repeat 96#usize 0#u8).to_slice.val.slice 0 n.val ∧ p.1.length = n.val ∧
        ∀ s', (p.2 s').val = (Array.repeat 96#usize 0#u8).to_slice.val.setSlice! 0 s'.val ⦄ by
    step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
  exact ⟨s1, fun o => (Array.repeat 96#usize 0#u8).from_slice (b o), by simp [core.ops.index.IndexMutSlice, hs1], hs1_len⟩

theorem ownRefused_of_step {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} {w : _root_.Link.Bytes}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hnd : ∀ t a opts ip icmp r w0, e ≠ .dadNs t a opts ip icmp r w0)
    (hb : (_root_.Link.Calls.rfc c).below e = [])
    (ha : (_root_.Link.Calls.rfc c).above e = [])
    (hu : (_root_.Link.Calls.rfc c).up e = [])
    (hd : (_root_.Link.Calls.rfc c).down e = [.frame w])
    (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ d : _root_.Link.Calls.OwnRefused,
      _root_.Link.Calls.Step c q (.deviceRefusedOwn (readSendRefusal f) d) q' ∧
      (_root_.Link.Calls.rfc c).below (.deviceRefusedOwn (readSendRefusal f) d) =
        [.deviceRefused (readSendRefusal f)] ∧
      (_root_.Link.Calls.rfc c).above (.deviceRefusedOwn (readSendRefusal f) d) = [] ∧
      (_root_.Link.Calls.rfc c).up (.deviceRefusedOwn (readSendRefusal f) d) = [] ∧
      (_root_.Link.Calls.rfc c).down (.deviceRefusedOwn (readSendRefusal f) d) = [.deviceRequest] ∧
      (_root_.Link.Calls.rfc c).time (.deviceRefusedOwn (readSendRefusal f) d) =
        (_root_.Link.Calls.rfc c).time e := by
  cases e with
  | station se =>
    cases se with
    | reply r w0 =>
      replace hstep := LinkStep.station_iff.mp hstep
      obtain ⟨arp', m, hstep⟩ := hstep
      have hst := hstep.station
      have hm := hstep.missed
      have hq' := hstep.next
      have hb := hstep.medium
      exact ⟨.reply r w0, LinkStepOwn.reply_iff.mpr ⟨arp', m, { station := hst, missed_kept := hm, next := hq', ethernet := hb.resolve_left (by intro h; cases h) }⟩, rfl, rfl, rfl, rfl, rfl⟩
    | request t target req r w0 =>
      replace hstep := LinkStep.station_iff.mp hstep
      obtain ⟨arp', m, hstep⟩ := hstep
      have hst := hstep.station
      have hm := hstep.missed
      have hq' := hstep.next
      have hb := hstep.medium
      exact ⟨.request t target req r w0, LinkStepOwn.request_iff.mpr ⟨arp', m, { station := hst, missed := hm, next := hq', ethernet := hb.resolve_left (by intro h; cases h) }⟩, rfl, rfl, rfl, rfl, rfl⟩
    | bad _ _ | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ | arp _ _ _ _ _
    | send _ _ | flush _ _ _ | taken | forget _ _ =>
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ha hd
  | na t s reply opts ip icmp r w0 =>
    exact ⟨.na t s reply opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | ns t target act opts ip icmp r w0 =>
    exact ⟨.ns t target act opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | dadNs t a opts ip icmp r w0 => exact absurd rfl (hnd t a opts ip icmp r w0)
  | rs t opts ip icmp r w0 =>
    exact ⟨.rs t opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | arpResolutionFailed _ | ipv6DisabledDrop _ _ | tick _ | deferred _ | nd _ _ _ _ _ _ _ _ | dropUnresolvedNa _ _
  | expireUnresolvedAnycastNa _ _ | retargetNa _ _ | evict _ _ _ | nsUnsendable _ _ _ | nsEnds _ _ | dadEnd _ _ | nud _ _ _ _
  | resolve _ _ | send6 _ _ _ _ _ | collect _ _ | collectDest _ | collectRouter _ _
  | routerExpires _ _ | age _ _ _ | address4 _ | request _ _ _ _ | confirm _ _
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ | deviceRefusedSend _ _ _
  | deviceRefusedOwn _ _ | up _ | bareIpIn _ _ | bareIpOut _ =>
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ha hd

/-- A Duplicate Address Detection solicitation the reading allows at `s.now`
is one `ready_dad` finds. -/
theorem dad_ready_of_step {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q q' : _root_.Link.Calls.State} (inv : StateInv c s q)
    {a : _root_.Link.Nd.Ip6} {opts ip icmp r w}
    (hstep : _root_.Link.Calls.Step c q (.dadNs s.now.val a opts ip icmp r w) q') :
    ∃ dad, discovery.Link.ready_dad Mem s s.now = ok dad ∧ dad.val < s.nd.own_len.val := by
  replace hstep := LinkStep.dadNs_iff.mp hstep
  obtain ⟨d, _, hstep⟩ := hstep
  have htest := hstep.test_eq
  have hlt_tr := hstep.sent_lt
  have hdue := hstep.due_le
  have htr1 : c.transmits = 1 := by rw [inv.transmits_eq, inv.dad_one]; rfl
  unfold _root_.Link.Calls.NdState.test at htest
  rw [List.findSome?_eq_some_iff] at htest
  obtain ⟨l₁, ox, l₂, hown_eq, hox, -⟩ := htest
  have hox_mem : ox ∈ q.nd.own := by rw [hown_eq]; simp
  rw [inv.own_eq, List.mem_filterMap] at hox_mem
  obtain ⟨o, ho_take, ho_eq⟩ := hox_mem
  obtain ⟨i, hi_len, ho_get⟩ : ∃ i < s.nd.own_len.val, s.nd.own.val[i]? = some o := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ho_take
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown_le := inv.own_len_le
    have hi1 : i < s.nd.own_len.val := by simp only [List.length_take] at hi; omega
    have hi2 : i < s.nd.own.val.length := by omega
    refine ⟨i, hi1, ?_⟩
    rw [List.getElem?_eq_getElem hi2]
    rw [List.getElem_take] at hget
    exact congrArg some hget
  obtain ⟨dad, ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  have hdad := ready_dad_post.run
  have hdad_le := ready_dad_post.le
  have hprev := ready_dad_post.before
  refine ⟨dad, hdad, ?_⟩
  by_contra hge
  cases hst : o.state with
  | Tentative =>
    simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
    simp only at hox
    split at hox
    · rename_i haeq
      simp only [Option.some.injEq] at hox; subst hox
      have hs0 : o.dad.sent.val = 0 := by dsimp only at hlt_tr; omega
      obtain ⟨hdt, -⟩ := (inv.own_dad_inv i hi_len o ho_get hst).unsent hs0
      rw [← haeq, hdt, inv.dadRetryAt_eq hi_len ho_get hst] at hdue
      simp only [List.getLast?_nil] at hdue
      apply hprev i (by omega) o ho_get
      have h1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
      refine ⟨hst, by omega, Or.inl hs0, fun t ht => ?_⟩
      have hle := le_trans (le_max_right _ _) hdue
      simp only [ownRetryAt, ht] at hle
      exact hle
    · cases hox
  | Assigned =>
    simp only [hst, Option.some.injEq] at ho_eq; subst ho_eq
    simp only at hox; split at hox <;> cases hox
  | Duplicate => simp [hst] at ho_eq

/-- What `dad_unsent_spec` gives about `s_u`, `es_u`, `q_u`. -/
structure DadUnsentSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (now : U64) (f : fictionet_interface_datagrams.SendRefusal) (s_u : ArrayLink) (es_u : List _root_.Link.Calls.Ev) (q_u : _root_.Link.Calls.State) : Prop where
  run : linkLayer.unsent s now f = ok s_u
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_u q_u
  below_eq : es_u.flatMap (_root_.Link.Calls.rfc c).below = [.deviceRefused (readSendRefusal f)]
  above_nil : es_u.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es_u.flatMap (_root_.Link.Calls.rfc c).up = []
  down_eq : es_u.flatMap (_root_.Link.Calls.rfc c).down = [.deviceRequest]
  times : (∀ e ∈ es_u, (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s_u q_u
  solicit_at : SolicitAtInv s_u
  clock_eq : q_u.arp.clock = s.now.val
  clean : (CleanAt c s q s.now.val → CleanAt c s_u q_u s.now.val)

/-- `unsent` of a ready Duplicate Address Detection solicitation the layer
below refused: the reading's refused `dadNs`, which counts nothing. -/
theorem dad_unsent_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hsol : SolicitAtInv s)
    (now : U64) (hnow : min now.val (U64.max - 1) ≤ s.now.val)
    (hready : s.owed_len = 0#usize)
    (dad : Usize) (hdad : discovery.Link.ready_dad Mem s s.now = ok dad)
    (hlt : dad.val < s.nd.own_len.val) (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ s_u es_u q_u, DadUnsentSpecPost c s q now f s_u es_u q_u := by
  have hadv : fictionet_layer_link.Link.advance Mem s now = ok s := by
    rw [advance_spec]
    have hnot : ¬ (callNow now > s.now) := by intro h; have : s.now.val < (callNow now).val := h; rw [callNow_val] at this; omega
    simp only [hnot, ↓reduceIte]
  obtain ⟨dad', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
  have hdad' := ready_dad_post.run
  have hfound := ready_dad_post.found
  rw [hdad, ok.injEq] at hdad'; subst hdad'
  obtain ⟨o, ho, hst, hsent, -, hpass⟩ := hfound hlt
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨s', dad_refused_post⟩ :=
    LinkLayerNdWire.dad_refused_spec inv dad hlt o ho hst hsent hpass m hm
  have hrun := dad_refused_post.run
  have hstep_own := dad_refused_post.step_own
  have inv' := dad_refused_post.inv
  have hs' := dad_refused_post.frame
  have hun : linkLayer.unsent s now f = ok s' := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s now f = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
    have hlt' : dad < s.nd.own_len := hlt
    rw [hadv, Std.bind_ok, ite_eq_left hready, hdad, Std.bind_ok,
      ite_eq_left_of_eq_true _ _ (eq_true hlt')]
    exact hrun
  let ev : _root_.Link.Calls.Ev :=
    .deviceRefusedOwn (readSendRefusal f) (.dadNs s.now.val (ip6Of o.address))
  let q_u : _root_.Link.Calls.State :=
    { q with nd := { q.nd with
        dadRefused := fun x => if x = ip6Of o.address then some s.now.val else q.nd.dadRefused x
        missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q ev q_u := hstep_own
  have hRA : q_u.nd.dadRetryAt (ip6Of o.address) = s.now.val + s.nd.retrans_ms.val := by
    simp only [q_u, _root_.Link.Calls.NdState.dadRetryAt, ite_true]
    rw [inv.vars_eq]
  refine ⟨s', [ev], q_u, { run := hun,
                           runs := runs_single hstep,
                           below_eq := by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
                           above_nil := by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
                           up_nil := by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
                           down_eq := by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
                           times := by intro e he; simp only [List.mem_singleton] at he; subst he; rfl,
                           inv := inv',
                           solicit_at := solicitAtInv_of_rsFields (by rw [hs']; rfl) hsol,
                           clock_eq := inv.clock_eq,
                           clean := ?_ }⟩
  rintro ⟨hmd, hnod, live, hperm, hlive⟩
  have hm_f : m = false := by
    cases hmb : m with
    | false => rfl
    | true =>
      exfalso; rcases hm.mp hmb with h1 | h2
      · rw [hmd] at h1; cases h1
      · exact hnod (.of_overdue h2)
  have hs0 : o.dad.sent.val = 0 := by
    have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  have hrpos : 0 < s.nd.retrans_ms.val := inv.retrans_bounds.1
  have htest_o := LinkLayerNdCore.own_test_some inv dad.val hlt o ho hst
  refine ⟨hm_f, ?_, live, hperm, ?_⟩
  · rintro ⟨hen, ⟨b, d, htb, hcas⟩ | h2 | h3 | h4 | h5⟩
    · by_cases hba : b = ip6Of o.address
      · subst hba
        have htb' : q.nd.test (ip6Of o.address) = some d := htb
        rw [htest_o] at htb'; cases htb'
        rcases hcas with ⟨-, hlt2, -⟩ | ⟨heq1, -⟩
        · rw [hRA] at hlt2
          have := max3_mid_add_lt hlt2
          omega
        · have h1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
          rw [inv.transmits_eq] at heq1; dsimp only at heq1; omega
      · apply hnod
        refine ⟨hen, Or.inl ⟨b, d, htb, ?_⟩⟩
        simpa only [q_u, _root_.Link.Calls.NdState.dadRetryAt, hba, ↓reduceIte, moved_iff] using hcas
    · exact hnod ⟨hen, Or.inr (Or.inl h2)⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inl h3))⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
    · exact hnod ⟨hen, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  · rw [hs']; exact hlive

/-- A refusal of the ready Duplicate Address Detection solicitation leaves
`linkBurst` as it was and lowers `dadRetryRank`. -/
theorem dad_refused_burst {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (idx : Usize)
    (hidx : idx.val < s.nd.own_len.val) (o : nd.Own)
    (ho : s.nd.own.val[idx.val]? = some o) (hst : o.state = .Tentative)
    (hsent : o.dad.sent.val < s.nd.dad_transmits.val)
    (hpass : LinkLayerNdWire.dadRefusedPassed s.nd.retrans_ms s.now o) {s' : ArrayLink}
    (hrun : discovery.Link.dad_refused Mem s s.now idx = ok s') :
    LinkLayerWakeProgress.linkBurst s' = LinkLayerWakeProgress.linkBurst s ∧
      LinkLayerWakeProgress.dadRetryRank s' < LinkLayerWakeProgress.dadRetryRank s := by
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  obtain ⟨s1, hrun1, -, -, hs1, dl, hown1⟩ :=
    LinkLayerNdWire.dad_refused_spec inv idx hidx o ho hst hsent hpass m hm
  rw [hrun1, ok.injEq] at hrun; subst hrun
  have hsent0 : o.dad.sent.val = 0 := by
    have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hle4 := inv.own_len_le
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have hlen1 : s1.nd.own_len = s.nd.own_len := by rw [hs1]
  let o' : nd.Own := { o with deadline := dl, refused := .At s.now }
  have htake : s1.nd.own.val.take s1.nd.own_len.val =
      (s.nd.own.val.take s.nd.own_len.val).set idx.val o' := by
    rw [hlen1, hown1, List.take_set]
  have hti : idx.val < (s.nd.own.val.take s.nd.own_len.val).length := by
    rw [List.length_take]; omega
  have hL : (s.nd.own.val.take s.nd.own_len.val)[idx.val]'hti = o :=
    Option.some.inj ((List.getElem?_eq_getElem hti).symm.trans
      (by rw [List.getElem?_take_of_lt hidx]; exact ho))
  have hcnt : ∀ p : nd.Own → Bool, p o' = p o →
      (s1.nd.own.val.take s1.nd.own_len.val).countP p =
        (s.nd.own.val.take s.nd.own_len.val).countP p := by
    intro p hp
    have h := LinkLayerNdCore.countP_set p (s.nd.own.val.take s.nd.own_len.val) idx.val o' hti
    rw [hL, hp] at h
    rw [htake]; omega
  refine ⟨?_, ?_⟩
  · have hT := hcnt LinkLayerWakeProgress.isTentative rfl
    have hdu : LinkLayerWakeProgress.dadUnsentCount s1 = LinkLayerWakeProgress.dadUnsentCount s := by
      unfold LinkLayerWakeProgress.dadUnsentCount; exact hcnt _ rfl
    have hcore : LinkLayerWakeProgress.coreWakeRank s1 = LinkLayerWakeProgress.coreWakeRank s := by
      unfold LinkLayerWakeProgress.coreWakeRank LinkLayerWakeProgress.knownNdCount
      rw [hT]; rw [hs1]
    have hrs : LinkLayerWakeProgress.rsBurst s1 = LinkLayerWakeProgress.rsBurst s := by
      unfold LinkLayerWakeProgress.rsBurst; rw [hs1]
    have harp : LinkLayerWakeProgress.arpBurst s1 = LinkLayerWakeProgress.arpBurst s := by
      unfold LinkLayerWakeProgress.arpBurst; rw [hs1]
    have hol : s1.owed_len = s.owed_len := by rw [hs1]
    unfold LinkLayerWakeProgress.linkBurst; rw [hcore, hdu, hrs, harp, hol]
  · unfold LinkLayerWakeProgress.dadRetryRank
    rw [htake]
    have hsum := LinkLayerWakeProgress.sum_map_set_add LinkLayerWakeProgress.dadRetryWeight
      (s.nd.own.val.take s.nd.own_len.val) idx.val o' hti
    rw [hL] at hsum
    have hs0 : o.dad.sent = 0#u32 := UScalar.eq_of_val_eq hsent0
    have hnow := s.now.hBounds
    have hw' : LinkLayerWakeProgress.dadRetryWeight o' = 2 ^ 64 - 1 - s.now.val := by
      simp [LinkLayerWakeProgress.dadRetryWeight, o', hst, hs0]
    have hrpos : 0 < s.nd.retrans_ms.val := inv.retrans_bounds.1
    have hw : 2 ^ 64 - 1 - s.now.val < LinkLayerWakeProgress.dadRetryWeight o := by
      unfold LinkLayerWakeProgress.dadRetryWeight
      simp only [hst, hs0, ↓reduceIte]
      cases hr : o.refused with
      | Never => simp only; omega
      | At t =>
        have := hpass t hr
        have ht := t.hBounds
        simp only; simp only [UScalarTy.numBits] at hnow ht; omega
    simp only [UScalarTy.numBits] at hnow
    omega

/-- What `unsent_run_of_emit_run` gives about `es'`. -/
structure UnsentRunOfEmitRunPost (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (q' : _root_.Link.Calls.State) (t : Nat) (f : fictionet_interface_datagrams.SendRefusal) (es' : List _root_.Link.Calls.Ev) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es' q'
  below_eq : es'.flatMap (_root_.Link.Calls.rfc c).below = [.deviceRefused (readSendRefusal f)]
  above_nil : es'.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es'.flatMap (_root_.Link.Calls.rfc c).up = []
  down_eq : es'.flatMap (_root_.Link.Calls.rfc c).down = [.deviceRequest]
  time_ok : (∀ e ∈ es', (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)

/-- What `finish_topRel` gives about `es_all`, `q_fin`. -/
structure FinishTopRelPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (s' : ArrayLink) (l : List _root_.Link.Calls.Ev) (q : _root_.Link.Calls.State) (now : U64) (h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    fictionet_interface_frames.Device
    fictionet_interface_frames.Device
    fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer
    fictionet_interface_datagrams.SendRefusal)) (xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    fictionet_interface_frames.Device
    fictionet_interface_frames.Device
    fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer
    fictionet_interface_datagrams.SendRefusal)) (q' : _root_.Link.Calls.State) (es_all : List _root_.Link.Calls.Ev) (q_fin : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_all q_fin
  rel : TopRel c s' (l ++ es_all) (h ++ xs)
  at_time : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_all
  on_time : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_all
      ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)
  inv : StateInv c s' q_fin
  late : NsLate s' q_fin
  solicit_at : SolicitAtInv s'
  table_fresh : (∀ ea ∈ q_fin.arp.table, q_fin.arp.clock < ea.2 + c.station.timeout)
  clean : (SettledAt c s q (max s.now.val (min now.val (U64.max - 1))) → SettledAt c s' q_fin (max s.now.val (min now.val (U64.max - 1))))
  clean_from : ∀ t, q'.arp.clock ≤ t → SettledAt c s' q' t → SettledAt c s' q_fin t

/-- Helper: given any timed step `(s, q) → (s', q')` via `es` with `q'.arp.clock = max s.now.val (min now.val (U64.max - 1))`,
append `flush_expired_clean` to produce `TopRel c s' (l ++ es_all) (h ++ xs)`, `At`, and `OnTime`. -/
theorem finish_topRel {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {l es : List _root_.Link.Calls.Ev}
    {q q' : _root_.Link.Calls.State} {now : U64}
    {h xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading l h)
    (inv : StateInv c s q)
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc c).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc c).down))
    (htime : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))))
    (inv' : StateInv c s' q') (hsol' : SolicitAtInv s')
    (hcap' : ResolutionCapacity s')
    (hclk_eq : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)))
    (hclean : SettledAt c s q (max s.now.val (min now.val (U64.max - 1))) → SettledAt c s' q' (max s.now.val (min now.val (U64.max - 1))))
    {t : Nat} (puts : LinkLayerProgress.PutsOff t q.nd es)
    (quiet : Quiet c s q) (late : NsLate s q) (qnext : QuietNext c s q)
    (hxs : ∀ t, Machines.Calls.Ev.deferred t ∉ xs := by
      intro t hmem
      simp [deferred_not_mem_pulled, deferred_not_mem_answer] at hmem) :
    ∃ es_all q_fin, FinishTopRelPost c s s' l q now h xs q' es_all q_fin := by
  have hN : s'.now.val = max s.now.val (min now.val (U64.max - 1)) := by
    rw [← inv'.clock_eq, hclk_eq]
  have quiet' : Quiet c s' q' :=
    Quiet.of_clean hrun_es inv quiet (by rw [hN]; exact le_max_left _ _)
      (no_deferred_of_below hb hxs) (by rw [hN]; exact hclean)
  obtain ⟨esf, qf, flush_expired_clean_post⟩ := flush_expired_clean inv' quiet'
  have hrunf := flush_expired_clean_post.runs
  have hsilf := flush_expired_clean_post.silent
  have hclkf := flush_expired_clean_post.clock_eq
  have invf := flush_expired_clean_post.inv
  have hfreshf := flush_expired_clean_post.fresh
  have hcleanf := flush_expired_clean_post.clean
  have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (es ++ esf) qf :=
    runs_append hrun_es hrunf
  have hkept_all : Machines.Calls.Kept (_root_.Link.Calls.rfc c) linkReading (l ++ (es ++ esf)) (h ++ xs) := by
    apply kept_extend hrun hrun_all hkept
    · rw [List.flatMap_append, hb, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).below_nil), List.append_nil]
    · rw [List.flatMap_append, ha, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).above_nil), List.append_nil]
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).up_nil), List.append_nil]
      exact hu
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).down_nil), List.append_nil]
      exact hd
  have hclk := clock_eq_max hrun inv now
  have hat_all : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) (es ++ esf) := by
    rw [hclk]
    apply at_of_time_eq
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact htime e h1
    · exact Or.inr (by rw [(hsilf e h2).time_eq, hclk_eq])
  have hclean_all : SettledAt c s q (max s.now.val (min now.val (U64.max - 1))) → SettledAt c s' qf (max s.now.val (min now.val (U64.max - 1))) :=
    fun hcl => hcleanf (max s.now.val (min now.val (U64.max - 1))) (le_of_eq hclk_eq) (hclean hcl)
  have hon_all : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (es ++ esf)
      ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
    rw [hclk]
    exact onTime_of_cleanAt hrun hrun_all inv invf quiet (le_max_left _ _)
      (by rw [hclkf, hclk_eq]) hclean_all
  have hnodef_all : ∀ e ∈ es ++ esf, ∀ t, e ≠ .deferred t := fun e he => by
    rcases List.mem_append.mp he with h1 | h1
    · exact no_deferred_of_below hb hxs e h1
    · exact LinkLayerProgress.no_deferred_of_below_nil
        (fun e he => (hsilf e he).below_nil) e h1
  have lateF : NsLate s' qf :=
    NsLate.of_runs hrun_all inv late (by rw [hN]; exact le_max_left _ _) hnodef_all (puts.append esf)
  have qnextF : QuietNext c s' qf :=
    QuietNext.of_runs hrun hrun_all inv invf qnext (by rw [hN]; exact le_max_left _ _) hnodef_all (puts.append esf)
  exact ⟨es ++ esf, qf, { runs := hrun_all,
                          rel := ⟨qf, runs_append hrun hrun_all, hkept_all, invf, hsol', ⟨hcap', hfreshf⟩,
                            flush_expired_clean_post.quiet,
                            lateF, qnextF⟩,
                          at_time := hat_all,
                          on_time := hon_all,
                          inv := invf,
                          late := lateF,
                          solicit_at := hsol',
                          table_fresh := hfreshf,
                          clean := hclean_all,
                          clean_from := hcleanf }⟩

end LinkLayerTop
