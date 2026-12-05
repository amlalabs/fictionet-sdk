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
import LinkLayer.Top.Deps.SilentAt
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Lemmas.Progress.StateAgree

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `silentAt_runs_preserves_not_overdue`, `send6_preserves_not_overdue`, `nd_ready_len_zero_of_lt_due`, `flush_expired_clean`, `write_request_preserves_nd`, `refused_spec`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerTop

local macro "memInst!" : term =>
  `(fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayOwed8)

local macro "arrayLink!" : term =>
  `(fictionet_layer_link.Link fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

local macro "arrayArenas!" : term =>
  `(fictionet_layer_link.memory.Arenas fictionet_layer_link.memory.Arrays
      (Std.Array Std.U32 4#usize) (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 4#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize))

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
    | .TooLarge => StackBoundary.SendRefusal.tooLarge
    | .LocalNetwork => StackBoundary.SendRefusal.localNetwork)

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
        flushes := ⟨by simp, by simp [fictionet_layer_link.KEEP_MS]⟩ }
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
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).owed.val ≤ 8)

/-- Multi-step lift of `silentAt_step_preserves_not_overdue`. -/
theorem silentAt_runs_preserves_not_overdue {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hsil : ∀ e ∈ es, LinkLayerNdCore.SilentAt c t e)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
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
    (hq1_nm : q1.nd.missedDeadline = false) (hq1_nod : ¬ q1.nd.Overdue c t)
    (hq1_own : (q1.nd.own.map (·.address)).Nodup) (hq1_match : OwedNsMatchesCache q1.nd) :
    let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
    let nd' := (q1.nd.setEntry t hop ns.1 false).act hop ns.2
    nd'.missedDeadline = false ∧ ¬ nd'.Overdue c t ∧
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
        · simp only [hxh, ↓reduceIte] at hlt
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
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ q.nd.Overdue c t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ q'.nd.Overdue c t ∧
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
      · exact hnod h2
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
    obtain ⟨-, -, hst_le, hsent0, -⟩ := inv.own_dad_inv dad.val hlt_d o ho htent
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
    obtain ⟨-, n, hn, hnz, hwn, hsp⟩ := hns_found hlt_n
    have hn_mem : n ∈ s.nd.cache.val := List.mem_of_getElem? hn
    have hdb := (inv.due_bound.2.2.1 n hn_mem hnz).2 hwn
    have hwr_le : whenReady n.ns_spaced_from s.nd.retrans_ms.val ≤ s.now.val := by
      cases hwm : n.ns_spaced_from with
      | Never => simp [whenReady]
      | At t0 =>
        rw [hwm] at hsp
        simp only [whenReady]; omega
    have hact : activeAt (whenReady n.ns_spaced_from s.nd.retrans_ms.val) ≤
        whenReady n.ns_spaced_from s.nd.retrans_ms.val := Nat.min_le_left _ _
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
      · rcases hcas with ⟨-, hle_d, -⟩ | ⟨hne0, -⟩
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
      (_root_.Link.Calls.rfc c).below e = [] ∧ (_root_.Link.Calls.rfc c).above e = [] ∧
      (_root_.Link.Calls.rfc c).up e = [] ∧ (_root_.Link.Calls.rfc c).down e = [] ∧
      (_root_.Link.Calls.rfc c).time e = some q.arp.clock)
  clock_eq : q'.arp.clock = q.arp.clock
  inv : StateInv c s q'
  fresh : (∀ ea ∈ q'.arp.table, q'.arp.clock < ea.2 + c.station.timeout)
  clean : (∀ t, q.arp.clock ≤ t → CleanAt c s q t → CleanAt c s q' t)

/-- `StateInv.flush_expired` preserves `CleanAt` and does not modify `s`. -/
theorem flush_expired_clean {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) :
    ∃ es q', FlushExpiredCleanPost c s q es q' := by
  obtain ⟨es, q', run, silent, clock, valid, fresh, sameNd⟩ := inv.flush_expired_with_nd
  refine ⟨es, q', { runs := run,
                    silent := silent,
                    clock_eq := clock,
                    inv := valid,
                    fresh := fresh,
                    clean := fun time bound clean => ?_ }⟩
  have notOverdue : ¬ q.nd.Overdue c q.arp.clock :=
    fun overdue => clean.2.1 (LinkLayerProgress.overdue_mono overdue bound)
  have nd := sameNd clean.1 notOverdue
  have current : s.now.val ≤ time := by rwa [← inv.clock_eq]
  exact cleanAt_of_not_overdue valid current (by rw [nd]; exact clean.1) (by rw [nd]; exact clean.2.1)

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
                                  clean := ?_,
                                  no_dad_frames := notDad }⟩
  intro clean
  have frame := sameNd clean.1 clean.2.1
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

private theorem ownRefused_of_step {c : _root_.Link.Calls.Config}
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
    | send _ _ | flush _ _ _ | taken | holdBack | forget _ _ =>
      simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps] at ha hd
  | na t s reply opts ip icmp r w0 =>
    exact ⟨.na t s reply opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | ns t target act opts ip icmp r w0 =>
    exact ⟨.ns t target act opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | dadNs t a opts ip icmp r w0 => exact absurd rfl (hnd t a opts ip icmp r w0)
  | rs t opts ip icmp r w0 =>
    exact ⟨.rs t opts ip icmp r w0, hstep, rfl, rfl, rfl, rfl, rfl⟩
  | arpResolutionFailed _ | ipv6DisabledDrop _ _ | tick _ | nd _ _ _ _ _ _ _ | dropUnresolvedNa _ _
  | expireUnresolvedAnycastNa _ _ | nsUnsendable _ _ _ | dadEnd _ _ | nud _ _ _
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
      obtain ⟨hdt, -⟩ := (inv.own_dad_inv i hi_len o ho_get hst).2.2.2.1 hs0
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
    (hready : discovery.Link.ready_owed_offset Mem s = ok s.owed_len)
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
    rw [hadv, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true rfl), hdad, Std.bind_ok,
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
    simp only [q_u, _root_.Link.Calls.NdState.dadRetryAt, eq_self_iff_true, ite_true]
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
      · exact hnod h2
  have hs0 : o.dad.sent.val = 0 := by
    have := inv.dad_one; rw [this] at hsent; simp at hsent; omega
  have hrt : q.nd.vars.retransTimer = s.nd.retrans_ms.val := by rw [inv.vars_eq]
  have hrpos : 0 < s.nd.retrans_ms.val := inv.retrans_bounds.1
  have htest_o := LinkLayerNdWire.test_of_own_at inv dad hlt o ho hst
  refine ⟨hm_f, ?_, live, hperm, ?_⟩
  · rintro ⟨hen, ⟨b, d, htb, hcas⟩ | h2 | h3 | h4 | h5⟩
    · by_cases hba : b = ip6Of o.address
      · subst hba
        have htb' : q.nd.test (ip6Of o.address) = some d := htb
        rw [htest_o] at htb'; cases htb'
        rcases hcas with ⟨-, hlt2⟩ | ⟨heq1, -⟩
        · rw [hRA] at hlt2
          have := max3_mid_add_lt hlt2
          omega
        · have h1 : s.nd.dad_transmits.val = 1 := by rw [inv.dad_one]; rfl
          rw [inv.transmits_eq] at heq1; dsimp only at heq1; omega
      · apply hnod
        refine ⟨hen, Or.inl ⟨b, d, htb, ?_⟩⟩
        simpa only [q_u, _root_.Link.Calls.NdState.dadRetryAt, hba, ↓reduceIte] using hcas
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
      unfold LinkLayerWakeProgress.coreWakeRank LinkLayerProgress.unresolvedNoCacheCount
        LinkLayerWakeProgress.knownNdCount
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
        simp only; simp only [UScalar.size, UScalarTy.numBits] at hnow ht; omega
    simp only [UScalar.size, UScalarTy.numBits] at hnow
    omega

/-- What `unsent_run_of_emit_run` gives about `es'`. -/
structure UnsentRunOfEmitRunPost (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) (q' : _root_.Link.Calls.State) (t : Nat) (f : fictionet_interface_datagrams.SendRefusal) (es' : List _root_.Link.Calls.Ev) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es' q'
  below_eq : es'.flatMap (_root_.Link.Calls.rfc c).below = [.deviceRefused (readSendRefusal f)]
  above_nil : es'.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es'.flatMap (_root_.Link.Calls.rfc c).up = []
  down_eq : es'.flatMap (_root_.Link.Calls.rfc c).down = [.deviceRequest]
  time_ok : (∀ e ∈ es', (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)

theorem unsent_run_of_emit_run {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev} {w : _root_.Link.Bytes}
    {t : Nat}
    (hrun : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = [])
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above = [])
    (hu : es.flatMap (_root_.Link.Calls.rfc c).up = [])
    (hd : es.flatMap (_root_.Link.Calls.rfc c).down = [.frame w])
    (ht : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t)
    (hnd : FramesNotDad c es)
    (f : fictionet_interface_datagrams.SendRefusal) :
    ∃ es', UnsentRunOfEmitRunPost c q q' t f es' := by
  induction hrun with
  | nil _ => simp at hd
  | snoc hpre hstep ih =>
    rename_i l0 q0 q1 e0
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_eq_nil_iff] at hb ha hu
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hd
    have ht_pre : ∀ e ∈ l0, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some t :=
      fun e he => ht e (List.mem_append_left _ he)
    have ht_e0 := ht e0 (List.mem_append_right _ (List.mem_singleton_self _))
    cases hd0 : (_root_.Link.Calls.rfc c).down e0 with
    | nil =>
      rw [hd0, List.append_nil] at hd
      obtain ⟨es0', hrun0', hb0', ha0', hu0', hd0', ht0'⟩ := ih hb.1 ha.1 hu.1 hd ht_pre
        (fun e he => hnd e (List.mem_append_left _ he))
      refine ⟨es0' ++ [e0], { runs := .snoc hrun0' hstep,
                              below_eq := ?_,
                              above_nil := ?_,
                              up_nil := ?_,
                              down_eq := ?_,
                              time_ok := ?_ }⟩
      · simp [List.flatMap_append, hb0', hb.2]
      · simp [List.flatMap_append, ha0', ha.2]
      · simp [List.flatMap_append, hu0', hu.2]
      · simp [List.flatMap_append, hd0', hd0]
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact ht0' e h1
        · rw [List.mem_singleton] at h2; subst h2; exact ht_e0
    | cons d0 ds0 =>
      rw [hd0] at hd
      have hlen := congrArg List.length hd
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      have hpre_d : l0.flatMap (_root_.Link.Calls.rfc c).down = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      have hds0 : ds0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hpre_d, hds0, List.nil_append, List.cons.injEq] at hd
      have hd0' : (_root_.Link.Calls.rfc c).down e0 = [.frame w] := by rw [hd0, hd.1, hds0]
      obtain ⟨d, hstep', hbe', hae', hue', hde', hte'⟩ :=
        ownRefused_of_step hstep
          (hnd e0 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hd0']; simp))
          hb.2 ha.2 hu.2 hd0' f
      refine ⟨l0 ++ [.deviceRefusedOwn (readSendRefusal f) d], { runs := .snoc hpre hstep',
                                                                 below_eq := ?_,
                                                                 above_nil := ?_,
                                                                 up_nil := ?_,
                                                                 down_eq := ?_,
                                                                 time_ok := ?_ }⟩
      · simp [List.flatMap_append, hb.1, hbe']
      · simp [List.flatMap_append, ha.1, hae']
      · simp [List.flatMap_append, hu.1, hue']
      · simp [List.flatMap_append, hpre_d, hde']
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact ht_pre e h1
        · rw [List.mem_singleton] at h2; subst h2; rw [hte']; exact ht_e0

theorem nd_ready_len_zero_of_nd (s next : ArrayLink) (now : U64)
    (same : next.nd = s.nd)
    (hown : s.nd.own_len.val ≤ 4)
    (hzero : discovery.Link.nd_ready_len Mem s now = ok 0#usize) :
    discovery.Link.nd_ready_len Mem next now = ok 0#usize := by
  have nextOwn : next.nd.own_len.val ≤ 4 := by rw [same]; exact hown
  obtain ⟨len1, dad1, ns1, src1, rs1, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s now hown
  have hdad1 := nd_ready_len_post.dad_run
  have hns1 := nd_ready_len_post.ns_run
  have hsrc1 := nd_ready_len_post.assigned
  have hrs1 := nd_ready_len_post.rs_run
  have hrl1 := nd_ready_len_post.len_run
  have hiff1 := nd_ready_len_post.len_zero_iff
  rw [hzero, ok.injEq] at hrl1; subst hrl1
  obtain ⟨hdad1_eq, hns1_eq, hrs1_f⟩ := hiff1.mp rfl
  obtain ⟨dad1', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s now hown
  have hdad1' := ready_dad_post.run
  have hdad1_all := ready_dad_post.before
  rw [hdad1, ok.injEq] at hdad1'; subst hdad1'
  obtain ⟨ns1', src1', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s now hown
  have hsrc1' := ready_ns_post.assigned
  have hns1' := ready_ns_post.run
  have hns1_all := ready_ns_post.none
  rw [hsrc1, ok.injEq] at hsrc1'; subst hsrc1'; rw [hns1, ok.injEq] at hns1'; subst hns1'
  obtain ⟨rs1', hrs1', hrs1_iff⟩ := LinkLayerNdWire.ready_rs_spec s now
  rw [hrs1, ok.injEq] at hrs1'; subst hrs1'
  obtain ⟨len2, dad2, ns2, src2, rs2, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec next now nextOwn
  have hdad2 := nd_ready_len_post.dad_run
  have hns2 := nd_ready_len_post.ns_run
  have hsrc2 := nd_ready_len_post.assigned
  have hrs2 := nd_ready_len_post.rs_run
  have hrl2 := nd_ready_len_post.len_run
  have hiff2 := nd_ready_len_post.len_zero_iff
  obtain ⟨dad2', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec next now nextOwn
  have hdad2' := ready_dad_post.run
  have hdad2_le := ready_dad_post.le
  have hdad2_lt := ready_dad_post.found
  rw [hdad2, ok.injEq] at hdad2'; subst hdad2'
  have hdad2_eq : dad2.val = next.nd.own_len.val := by
    by_contra hne
    have hlt : dad2.val < next.nd.own_len.val := by omega
    obtain ⟨o, ho, hst, hsent, hlast⟩ := hdad2_lt hlt
    have inside : dad2.val < dad1.val := by rw [hdad1_eq, ← same]; exact hlt
    apply hdad1_all dad2.val inside o (by rwa [same] at ho)
    exact ⟨hst, by rwa [same] at hsent, by rwa [same] at hlast⟩
  obtain ⟨ns2', src2', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec next now nextOwn
  have hsrc2' := ready_ns_post.assigned
  have hns2' := ready_ns_post.run
  have hns2_le := ready_ns_post.idx_le
  have hns2_lt := ready_ns_post.found
  rw [hsrc2, ok.injEq] at hsrc2'; subst hsrc2'; rw [hns2, ok.injEq] at hns2'; subst hns2'
  have hsrc_eq : src2 = src1 := by
    rw [same, hsrc1, ok.injEq] at hsrc2; exact hsrc2.symm
  have hns2_eq : ns2.val = 8 := by
    by_contra hne
    have hlt : ns2.val < 8 := by change ns2.val ≤ 8 at hns2_le; omega
    obtain ⟨hsnz, n, hn, hpred⟩ := hns2_lt hlt
    rcases hns1_all hns1_eq with hs0 | hnone
    · exact hsnz (hsrc_eq.trans hs0)
    · apply hnone ns2.val hlt n (by rwa [same] at hn)
      simpa only [LinkLayerNdWire.nsReadyPred, same] using hpred
  obtain ⟨rs2', hrs2', hrs2_iff⟩ := LinkLayerNdWire.ready_rs_spec next now
  rw [hrs2, ok.injEq] at hrs2'; subst hrs2'
  have hrs2_f : rs2 = false := by
    cases h : rs2 with
    | false => rfl
    | true =>
      have hp := hrs2_iff.mp h
      have ht := hrs1_iff.mpr (by simpa only [LinkLayerNdWire.rsReadyPred, same] using hp)
      rw [hrs1_f] at ht; cases ht
  have hlen2_0 : len2.val = 0 := hiff2.mpr ⟨hdad2_eq, hns2_eq, hrs2_f⟩
  rw [hrl2]; congr 1; exact UScalar.eq_of_val_eq hlen2_0

private theorem nd_ready_len_zero_with_due (s : ArrayLink) (d now : U64)
    (hown : s.nd.own_len.val ≤ 4)
    (hzero : discovery.Link.nd_ready_len Mem s now = ok 0#usize) :
    discovery.Link.nd_ready_len Mem { s with due := d } now = ok 0#usize :=
  nd_ready_len_zero_of_nd s { s with due := d } now rfl hown hzero

theorem nd_na_len_le_96 (out_nd : ndwire.NdOut) (n_len : Usize)
    (hhdr : ∃ r s o target, out_nd.header = .NeighborAdvertisement r s o target)
    (hn : fictionet_layer_link.Link.owed_len_of Mem (.Nd out_nd) = ok n_len) :
    n_len.val ≤ 96 := by
  obtain ⟨r, s, o, target, hhdr⟩ := hhdr
  unfold fictionet_layer_link.Link.owed_len_of at hn
  dsimp only at hn
  unfold ndwire.packet_len ndwire.fixed_len at hn
  rw [hhdr] at hn
  have h40 : ndwire.IPV6_HEADER.val = 40 := by simp [ndwire.IPV6_HEADER]
  have h14 : HEADER.val = 14 := by simp [HEADER]
  have h0 : (0#usize).val = 0 := rfl
  have h8 : (8#usize).val = 8 := rfl
  have h24 : (24#usize).val = 24 := rfl
  cases hopt : out_nd.option with
  | Nothing =>
    rw [hopt] at hn; dsimp only at hn; simp only [Std.bind_ok] at hn
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := 24#usize) (by scalar_tac))
    rw [hi1, Std.bind_ok] at hn
    obtain ⟨pl, hpl, hplv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 0#usize) (by scalar_tac))
    rw [hpl, Std.bind_ok] at hn
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by scalar_tac))
    rw [hn', ok.injEq] at hn; subst hn; omega
  | Source | Target =>
    rw [hopt] at hn; dsimp only at hn; simp only [Std.bind_ok] at hn
    obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := ndwire.IPV6_HEADER) (y := 24#usize) (by scalar_tac))
    rw [hi1, Std.bind_ok] at hn
    obtain ⟨pl, hpl, hplv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i1) (y := 8#usize) (by scalar_tac))
    rw [hpl, Std.bind_ok] at hn
    obtain ⟨n', hn', hn'v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := HEADER) (y := pl) (by scalar_tac))
    rw [hn', ok.injEq] at hn; subst hn; omega

theorem countP_set_local {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (i : Nat) (v : α) (hi : i < l.length),
      (l.set i v).countP p + (if p (l[i]'hi) then 1 else 0) = l.countP p + (if p v then 1 else 0)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, v, _ => by simp only [List.set_cons_zero, List.countP_cons, List.getElem_cons_zero]; omega
  | x :: xs, i + 1, v, hi => by
    have ih := countP_set_local p xs i v (Nat.lt_of_succ_lt_succ hi)
    simp only [List.set_cons_succ, List.countP_cons, List.getElem_cons_succ] at ih ⊢
    omega

theorem sum_map_set_local {α : Type*} (f : α → Nat) :
    ∀ (l : List α) (i : Nat) (v : α) (hi : i < l.length),
      ((l.set i v).map f).sum + f (l[i]'hi) = (l.map f).sum + f v
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, 0, v, _ => by simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]; omega
  | x :: xs, i + 1, v, hi => by
    have ih := sum_map_set_local f xs i v (Nat.lt_of_succ_lt_succ hi)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ] at ih ⊢
    omega

theorem bind_ok_elim {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | vis _ _ => simp [hm] at h
  | div => simp [hm] at h
  | ret x => exact ⟨x, rfl, by simpa [hm] using h⟩

end LinkLayerTop
