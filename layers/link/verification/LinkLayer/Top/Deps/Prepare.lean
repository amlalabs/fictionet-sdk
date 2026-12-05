import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Nd.Wire
import LinkLayer.Top.Deps.Emit
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Station

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `link_prepare_spec`. -/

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

/-- `MeetsRfc.prepare` for `ArrayLink` (including `emit`, `unsent`, `deferred`, unconditional `OnTime (t+1) t`,
`¬ Due`, and quiescence `Finished`). -/
theorem link_prepare_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (now : U64) (hrel : TopRel c s l h) :
    ∃ o s' es, linkLayer.prepare s now = ok (o, s') ∧
      TopRel c s' (l ++ es) h ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ 1514 ∧ hd.len.val ≤ 1514 ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            TopRel c s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
            TopRel c s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∧
        (∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
          TopRel c s'' (l ++ es ++ es') h ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now))) ∧
      (o = none →
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
        ((∃ s'', linkTakes.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, linkLayer.wake s' = ok w → (_root_.Link.Calls.rfc c).clock l now < w.val →
            ¬ (_root_.Link.Calls.rfc c).Due (l ++ es) ((_root_.Link.Calls.rfc c).clock l now)) ∧
          ∀ w : U64, linkLayer.wake s' = ok w → w.val = U64.max →
            (_root_.Link.Calls.rfc c).Recoverable (l ++ es) ((_root_.Link.Calls.rfc c).latest (l ++ es)) →
            (_root_.Link.Calls.rfc c).Finished (l ++ es))) := by
  obtain ⟨q, hrun, hkept, inv, hsol, hcap, hfresh⟩ := hrel
  have hclk := clock_eq_max hrun inv now
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
  have hnow_le_now1 : min now.val (U64.max - 1) ≤ now1.val := by rw [hnow1_val]; exact le_max_right _ _
  -- Step 1: tick to `now1`
  obtain ⟨m_tick, hm_tick⟩ := _root_.Link.Calls.exists_missedAt c q.nd now1.val
  let q1 : _root_.Link.Calls.State := { q.at now1.val with nd := { q.nd with missedDeadline := m_tick } }
  have hstep1 : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, m_tick, hm_tick, rfl⟩
  have hrun1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [.tick now1.val] q1 :=
    runs_single hstep1
  have inv1 : StateInv c s1 q1 :=
    (inv.tick now1 hle).with_missedDeadline m_tick (fun hm => hm_tick.mpr (Or.inl hm))
  have hsol1 : SolicitAtInv s1 := solicitAtInv_tick hsol now1
  have hclean1 : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s1 q1 now1.val := by
    intro hcl
    rw [← hnow1_val] at hcl
    have hcl_t := cleanAt_tick inv hle hcl
    have hm_f : m_tick = false := by
      cases hm : m_tick with
      | false => rfl
      | true =>
        exfalso; rcases hm_tick.mp hm with h1 | h2
        · rw [hcl.1] at h1; cases h1
        · exact hcl.2.1 h2
    exact cleanAt_of_nd_eq hcl_t (le_refl _)
      (by change { q.nd with missedDeadline := false } = q.nd; exact nd_with_missed_false hcl.1) hm_f rfl rfl
  -- Step 2: optional `timers`
  obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hsol2, hclean2, hs2_now⟩ :
      ∃ s2 es2 q2,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s2 ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es2 q2 ∧
        es2.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es2.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es2, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s2 q2 ∧ SolicitAtInv s2 ∧
        (CleanAt c s1 q1 now1.val → CleanAt c s2 q2 now1.val) ∧
        s2.now = now1 := by
    by_cases hge : s1.now >= s1.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2, hcl2, hs2n, -⟩ :=
        deps.timers_spec inv1 hge
      exact ⟨s2, es2, q2, htm, hrun2, hb2, ha2, hu2, hd2, ht2, inv2,
        (timers_now_solicit htm).2 hsol1, hcl2, hs2n⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, [], q1, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv1, hsol1, id, rfl⟩
  -- Step 3: optional `prune_owed`
  obtain ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, ht3, inv3, hsol3, hclean3, hs3_now, hpruned3, hnd_max_due3⟩ :
      ∃ s3 es3 q3,
        (if s2.owed_len > 0#usize then discovery.Link.prune_owed Mem s2 s1.now else ok s2) = ok s3 ∧
        Machines.Rfc.Runs (fun x => x = q2) (_root_.Link.Calls.Step c) es3 q3 ∧
        es3.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es3.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ es3, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c s3 q3 ∧ SolicitAtInv s3 ∧
        (CleanAt c s2 q2 now1.val → CleanAt c s3 q3 now1.val) ∧
        s3.now = now1 ∧
        (∀ out, Owed.Nd out ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 →
          (∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val ≤ t0.val + 1000) ∧
          (out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
            ∃ en, q3.nd.cache (ip6Of out.destination) = some en ∧
              en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) ∧
          (s3.due = core.num.U64.MAX → s3.owed_up_len = 0#usize → out.target_link = .Resolve →
            ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination)) ∧
        (s3.due.val ≤ s3.now.val → discovery.Link.next_due Mem s3 = ok core.num.U64.MAX →
          s3.owed_len.val = 0 ∨ s3.due = core.num.U64.MAX) := by
    by_cases hpos_o : s2.owed_len > 0#usize
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpos_o)]
      have hs2_n : s1.now = s2.now := hs2_now.symm
      rw [hs2_n]
      obtain ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, ht3, inv3, hcl3,
        hs3n, -, -, -, -, -, -, -, hpr_post⟩ := deps.prune_owed_spec inv2
      exact ⟨s3, es3, q3, hpr, hrun3, hb3, ha3, hu3, hd3, by simpa [hs2_now] using ht3,
        inv3, (prune_owed_now_solicit hpr).2 hsol2, by simpa [hs2_now] using hcl3, hs3n.trans hs2_now,
        hpr_post, fun hge_d hnd_max => Or.inr (prune_owed_due_max_of_next_due_max inv2 hpr hge_d hnd_max)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpos_o)]
      have hlen0 : s2.owed_len.val = 0 := by
        have : ¬ (0 < s2.owed_len.val) := fun h => hpos_o (by scalar_tac)
        omega
      refine ⟨s2, [], q2, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv2, hsol2, id, hs2_now, ?_, fun _ _ => Or.inl hlen0⟩
      intro out hm; rw [hlen0, ringElems_zero] at hm; cases hm
  -- Combine Steps 1..3
  let es13 := .tick now1.val :: (es2 ++ es3)
  have hrun13 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es13 q3 :=
    runs_append hrun1 (runs_append hrun2 hrun3)
  have hb13 : es13.flatMap (_root_.Link.Calls.rfc c).below = [] := by
    simp only [es13, List.flatMap_cons, List.flatMap_append, hb2, hb3, List.append_nil]; rfl
  have ha13 : es13.flatMap (_root_.Link.Calls.rfc c).above = [] := by
    simp only [es13, List.flatMap_cons, List.flatMap_append, ha2, ha3, List.append_nil]; rfl
  have hu13 : es13.flatMap (_root_.Link.Calls.rfc c).up = [] := by
    simp only [es13, List.flatMap_cons, List.flatMap_append, hu2, hu3, List.append_nil]; rfl
  have hd13 : es13.flatMap (_root_.Link.Calls.rfc c).down = [] := by
    simp only [es13, List.flatMap_cons, List.flatMap_append, hd2, hd3, List.append_nil]; rfl
  have ht13 : ∀ e ∈ es13, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))) := by
    intro e he
    simp only [es13, List.mem_cons, List.mem_append] at he
    rcases he with rfl | h2 | h3
    · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
    · simpa [hnow1_val] using ht2 e h2
    · simpa [hnow1_val] using ht3 e h3
  have hclean13 : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s3 q3 (max s.now.val (min now.val (U64.max - 1))) :=
    fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl))
  have hclk3 : q3.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by rw [inv3.clock_eq, hs3_now, hnow1_val]
  -- Shared `deferred` helper (no-op default)
  have hdef_of : ∀ {s' : ArrayLink} {es_all : List _root_.Link.Calls.Ev},
      TopRel c s' (l ++ es_all) h →
      ∃ s'' es', linkLayer.deferred s' now = ok s'' ∧
        TopRel c s'' (l ++ es_all ++ es') h ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) := by
    intro s' es_all hrel'
    exact ⟨s', [], rfl, by simpa using hrel', by simp [Machines.Rfc.At], fun hrec => by simpa using hrec⟩
  -- Shared `emit` + `unsent` builder from an emit run
  let hbuild_emit_unsent := @build_emit_unsent c l h now
  -- Shared `none` finishing helper
  have appendArp : ∀ {arpEvents : List _root_.Link.Calls.Ev},
      (∀ e ∈ arpEvents, (_root_.Link.Calls.rfc c).below e = [] ∧
        (_root_.Link.Calls.rfc c).above e = [] ∧ (_root_.Link.Calls.rfc c).up e = [] ∧
        (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))))) →
      ((es13 ++ arpEvents).flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        (es13 ++ arpEvents).flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        (es13 ++ arpEvents).flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        (es13 ++ arpEvents).flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        ∀ e ∈ es13 ++ arpEvents, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1)))) := by
    intro arpEvents quiet
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hb13, List.flatMap_eq_nil_iff.mpr (fun e found => (quiet e found).1), List.nil_append]
    · rw [List.flatMap_append, ha13, List.flatMap_eq_nil_iff.mpr (fun e found => (quiet e found).2.1), List.nil_append]
    · rw [List.flatMap_append, hu13, List.flatMap_eq_nil_iff.mpr (fun e found => (quiet e found).2.2.1), List.nil_append]
    · rw [List.flatMap_append, hd13, List.flatMap_eq_nil_iff.mpr (fun e found => (quiet e found).2.2.2.1), List.nil_append]
    · intro e member
      rcases List.mem_append.mp member with setup | arp
      · exact ht13 e setup
      · exact (quiet e arp).2.2.2.2
  have arpClean : ∀ {before after : ArrayLink} {qAfter : _root_.Link.Calls.State},
      before.now = now1 → after.now = now1 → ArpPreservesNdAt c before.now q3 qAfter →
      StateInv c after qAfter →
      CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c after qAfter (max s.now.val (min now.val (U64.max - 1))) := by
    intro before after qAfter beforeClock afterClock stable valid clean
    have input := hclean13 clean
    have beforeTime : before.now.val = max s.now.val (min now.val (U64.max - 1)) := by rw [beforeClock, hnow1_val]
    have frame := stable input.1 (by rw [beforeTime]; exact input.2.1)
    exact cleanAt_of_not_overdue valid (by rw [afterClock, hnow1_val])
      (by rw [frame]; exact input.1) (by rw [frame]; exact input.2.1)
  have hfinish_none : ∀ {s' : ArrayLink} {q' : _root_.Link.Calls.State}
      {arpEvents : List _root_.Link.Calls.Ev}
      (inv' : StateInv c s' q') (hsol' : SolicitAtInv s')
      (hclk' : q'.arp.clock = max s.now.val (min now.val (U64.max - 1)))
      (hs'_now : s'.now = now1)
      (hs'_owed : s'.owed = s3.owed ∧ s'.owed_start = s3.owed_start ∧ s'.owed_len = s3.owed_len ∧
        s'.nd = s3.nd ∧ s3.owed_up_len.val ≤ s'.owed_up_len.val ∧
        (s'.due = core.num.U64.MAX → s3.owed_len.val = 0 ∨ s3.due = core.num.U64.MAX))
      (hclean' : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s' q' (max s.now.val (min now.val (U64.max - 1))))
      (hprep_eq : linkLayer.prepare s now = ok (none, s'))
      (arpRun : Machines.Rfc.Runs (fun x => x = q3) (_root_.Link.Calls.Step c) arpEvents q')
      (quiet : ∀ e ∈ arpEvents, (_root_.Link.Calls.rfc c).below e = [] ∧
        (_root_.Link.Calls.rfc c).above e = [] ∧ (_root_.Link.Calls.rfc c).up e = [] ∧
        (_root_.Link.Calls.rfc c).down e = [] ∧
        ((_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))))),
      ∃ o s_out es_out, linkLayer.prepare s now = ok (o, s_out) ∧
        TopRel c s_out (l ++ es_out) h ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_out ∧
        (∀ hd, o = some hd → hd.len.val ≤ 1514 ∧ hd.len.val ≤ 1514 ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_out
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
          (∀ out : Slice U8, out.length = hd.len.val →
            ∃ s'' out' es', linkLayer.emit s_out now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
              TopRel c s'' (l ++ es_out ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_out) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)) ∧
          (∀ f : fictionet_interface_datagrams.SendRefusal,
            ∃ s'' es', linkLayer.unsent s_out now f = ok s'' ∧
              TopRel c s'' (l ++ es_out ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
              (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now) es' ∧
              Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_out) es'
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)
                ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)) ∧
          (∃ s'' es', linkLayer.deferred s_out now = ok s'' ∧
            TopRel c s'' (l ++ es_out ++ es') h ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now) es' ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_out) es'
              ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now)
              ((_root_.Link.Calls.rfc c).clock (l ++ es_out) now))) ∧
        (o = none →
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_out
            ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now) ∧
          ((∃ s'', linkTakes.pull s_out now = ok (.Nothing, s'')) →
            (∀ w : U64, linkLayer.wake s_out = ok w → (_root_.Link.Calls.rfc c).clock l now < w.val →
              ¬ (_root_.Link.Calls.rfc c).Due (l ++ es_out) ((_root_.Link.Calls.rfc c).clock l now)) ∧
            ∀ w : U64, linkLayer.wake s_out = ok w → w.val = U64.max →
              (_root_.Link.Calls.rfc c).Recoverable (l ++ es_out) ((_root_.Link.Calls.rfc c).latest (l ++ es_out)) →
              (_root_.Link.Calls.rfc c).Finished (l ++ es_out))) := by
    intro s' q' arpEvents inv' hsol' hclk' hs'_now hs'_owed hclean' hprep_eq arpRun quiet
    obtain ⟨below, above, up, down, times⟩ := appendArp quiet
    have hrun_p := runs_append hrun13 arpRun
    obtain ⟨es_all, qf, finish_topRel_post⟩ :=
      finish_topRel hrun hkept inv hrun_p (xs := [])
        (by simpa [Machines.Calls.tookBelow] using below)
        (by simpa [Machines.Calls.tookAbove] using above)
        (by simp [Machines.Calls.ups, up])
        (by simp [Machines.Calls.downs, down])
        times inv' hsol' (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_eq)
        hclk' hclean'
    have hrun_all := finish_topRel_post.runs
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    have invf := finish_topRel_post.inv
    have hfreshf := finish_topRel_post.table_fresh
    have hclean_all := finish_topRel_post.clean
    refine ⟨none, s', es_all, hprep_eq, by simpa using hrel', hat, (fun _ hc => by cases hc),
      fun _ => ⟨?_, fun _ => ⟨fun _ _ _ hd => hd, ?_⟩⟩⟩
    · rw [hclk]
      apply onTime_of_cleanAt hrun hrun_all inv invf (le_max_left _ _)
        (by rw [invf.clock_eq, hs'_now, hnow1_val]; omega)
      intro hcl
      have hcl_now := hclean_all hcl
      rw [← hnow1_val, ← hs'_now] at hcl_now ⊢
      exact deps.prepare_none_not_overdue now inv hcap invf hprep_eq hcl_now
    · intro w hw hw_max hrec
      have hs'_due_up : s'.due = core.num.U64.MAX ∧ s'.owed_up_len = 0#usize := by
        obtain ⟨off, w', wake_eval_post⟩ :=
          LinkLayerProgress.wake_eval s' invf.owed_start_lt invf.owed_len_le
        have hw' := wake_eval_post.wake_run
        have hw'_eq := wake_eval_post.wake_eq
        rw [hw, ok.injEq] at hw'; subst hw'
        have hnat := u64_max_nat; have hmax := u64_max_val
        rw [hw'_eq] at hw_max
        split at hw_max
        · change (0 : Nat) = U64.max at hw_max; omega
        · rename_i hnot_or
          have hup0 : s'.owed_up_len = 0#usize := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot_or
            apply UScalar.eq_of_val_eq
            have h0v : (0#usize).val = 0 := rfl
            have : ¬ (0 < s'.owed_up_len.val) := fun h => hnot_or.2 (by scalar_tac)
            omega
          refine ⟨?_, hup0⟩
          split at hw_max
          · rename_i hlt_a
            have hlt_v : s'.arp_due.val < s'.due.val := hlt_a
            have hbd : s'.due.val ≤ U64.max := by have := s'.due.hBounds; simp [UScalarTy.numBits] at *; omega
            omega
          · exact UScalar.eq_of_val_eq (by rw [hw_max, hmax])
      have hs3_up0 : s3.owed_up_len = 0#usize := by
        apply UScalar.eq_of_val_eq
        have hle := hs'_owed.2.2.2.2.1
        have h0 : s'.owed_up_len.val = 0 := by rw [hs'_due_up.2]; rfl
        have h0v : (0#usize).val = 0 := rfl
        omega
      apply LinkLayerProgress.quiescent_finished_of_pruned invf (runs_append hrun hrun_all) hw hw_max _ hfreshf hrec
      intro out hm hres
      rw [hs'_owed.1, hs'_owed.2.1, hs'_owed.2.2.1] at hm
      rw [hs'_owed.2.2.2.1]
      rcases hs'_owed.2.2.2.2.2 hs'_due_up.1 with how0 | hs3_max
      · rw [how0, ringElems_zero] at hm; cases hm
      · exact (hpruned3 out hm).2.2 hs3_max hs3_up0 hres
  let arpParts {emission : ArrayLink} {state : _root_.Link.Calls.State}
      {events : List _root_.Link.Calls.Ev}
      (rel : TopRel c emission (l ++ events) h)
      (valid : StateInv c emission state) (clock : emission.now = now1)
      (ready : discovery.Link.ready_owed_offset Mem emission = ok emission.owed_len)
      (noNd : discovery.Link.nd_ready_len Mem emission emission.now = ok 0#usize)
      (recheck : Link.request_header Mem emission = ok (some ⟨MIN_FRAME, (), 0#usize⟩, emission))
      (index : Usize) (wanted : Link.wanted Mem emission emission.now = ok index)
      (within : index.val < 8) := by
    have heldClock : min now.val (U64.max - 1) ≤ emission.now.val := by rw [clock]; exact hnow_le_now1
    have frameLength : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
    have output := arp_output_at valid now heldClock ready noNd recheck
    exact hbuild_emit_unsent ⟨MIN_FRAME, (), 0#usize⟩ rel (by dsimp only; omega)
      (fun refusal scratch back scratchRead final out emitted => by
        rw [output.2 refusal scratch back scratchRead, emitted, Std.bind_ok]
        rfl)
      (fun q_r hrun_r inv_r sol_r _ out length => by
        obtain ⟨final, data, log, post, write_request_preserves_nd_post⟩ :=
          write_request_preserves_nd inv_r index wanted within out (by rwa [← frameLength])
        have write := write_request_preserves_nd_post.run
        have dataLength := write_request_preserves_nd_post.out_len
        have run := write_request_preserves_nd_post.runs
        have below := write_request_preserves_nd_post.below_out
        have above := write_request_preserves_nd_post.above_out
        have up := write_request_preserves_nd_post.up_out
        have down := write_request_preserves_nd_post.down_frame
        have times := write_request_preserves_nd_post.time_ok
        have postValid := write_request_preserves_nd_post.inv
        have sameNd := write_request_preserves_nd_post.nd_eq
        have clean := write_request_preserves_nd_post.clean
        have noDadFrames := write_request_preserves_nd_post.no_dad_frames
        have sol : SolicitAtInv final := solicitAtInv_of_rsFields (congrArg rsFields sameNd) sol_r
        have emitted : linkLayer.emit emission now out = ok (final, data) :=
          (output.1 out).trans write
        have atNow : max emission.now.val (min now.val (U64.max - 1)) = emission.now.val := Nat.max_eq_left heldClock
        have clock' : post.arp.clock = max emission.now.val (min now.val (U64.max - 1)) := by
          rw [atNow]
          have endTime := runs_clock_eq_latest (runs_append hrun_r run)
          have logTime := Machines.Calls.latest_le_of_at (r := _root_.Link.Calls.rfc c)
            (at_of_time_eq times)
          rw [Machines.Calls.latest_append, ← runs_clock_eq_latest hrun_r, inv_r.clock_eq] at endTime
          rcases logTime with bounded | rfl
          · omega
          · simp [Machines.Rfc.latest] at endTime
            omega
        exact ⟨final, data, log, post, emitted, by rwa [frameLength], run, below, above, up, down,
          fun ev has => (times ev has).imp id (fun atEv => by rwa [atNow]),
          postValid, sol, clock', by rwa [atNow], noDadFrames⟩)
  -- Step 4: `ready_owed_offset`
  obtain ⟨ready, ready_owed_offset_post⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s3 inv3.owed_start_lt inv3.owed_len_le
  have hready := ready_owed_offset_post.off_run
  have hready_le := ready_owed_offset_post.le
  have hready_prev := ready_owed_offset_post.ready_all
  have hready_at := ready_owed_offset_post.at_off
  have hprep_prefix : linkLayer.prepare s now =
      (if ready = s3.owed_len then
        if s1.now >= s3.due then do
          let len ← discovery.Link.nd_ready_len Mem s3 s1.now
          if len > 0#usize then ok (some { len, requested := (), least := 0#usize }, s3)
          else do
            let d ← discovery.Link.next_due Mem s3
            if s1.now < s3.arp_due then ok (none, { s3 with due := d })
            else fictionet_layer_link.Link.request_header Mem { s3 with due := d }
        else if s1.now < s3.arp_due then ok (none, s3)
        else fictionet_layer_link.Link.request_header Mem s3
      else do
        let s_ow ← Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s3.owed
        let i := Slice.len s_ow
        let idx ← ring_at s3.owed_start ready i
        let o ← Slice.index_usize s_ow idx
        let i1 ← fictionet_layer_link.Link.owed_len_of Mem o
        ok (some { len := i1, requested := (), least := 0#usize }, s3)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
    rw [advance_spec, Std.bind_ok]
    dsimp only [s1] at htm hpr ⊢
    rw [htm, Std.bind_ok, hpr, Std.bind_ok, hready, Std.bind_ok]
  have hadv3 : fictionet_layer_link.Link.advance Mem s3 now = ok s3 := by
    rw [advance_spec]
    have hnot : ¬ (callNow now > s3.now) := by
      intro h
      have hlt : s3.now.val < (callNow now).val := h
      rw [hs3_now, callNow_val] at hlt; omega
    simp only [hnot, ↓reduceIte]
  by_cases hreq_eq : ready = s3.owed_len
  · -- Branch A: no owed frame ready; check `nd_ready_len` then `request_header`
    rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq)] at hprep_prefix
    by_cases hge_due : s1.now >= s3.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge_due)] at hprep_prefix
      obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ :=
        LinkLayerNdWire.nd_ready_len_spec s3 s1.now inv3.own_len_le
      have hlen_ok := nd_ready_len_post.len_run
      have hlen_le86 := nd_ready_len_post.len_le
      rw [hlen_ok, Std.bind_ok] at hprep_prefix
      by_cases hlen_pos : len > 0#usize
      · -- Branch A1: ND ready frame (`dadNs` / `ns` / `rs`)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlen_pos)] at hprep_prefix
        let hd_nd : fictionet_core.layer.Header fictionet_interface_frames.Device :=
          { len, requested := (), least := 0#usize }
        obtain ⟨es_all, qf, finish_topRel_post⟩ :=
          finish_topRel hrun hkept inv hrun13 (xs := [])
            (by simpa [Machines.Calls.tookBelow] using hb13)
            (by simpa [Machines.Calls.tookAbove] using ha13)
            (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, hu13])
            (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, hd13])
            ht13 inv3 hsol3
            (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_prefix)
            hclk3 hclean13
        have hrel' := finish_topRel_post.rel
        have hat := finish_topRel_post.at_time
        have hon := finish_topRel_post.on_time
        have invf := finish_topRel_post.inv
        have hfreshf := finish_topRel_post.table_fresh
        have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
        refine ⟨some hd_nd, s3, es_all, hprep_prefix, hrel_h, hat, ?_, fun hc => by cases hc⟩
        intro hd' hhd; cases hhd
        have hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len := by
          rw [hs3_now]; exact hlen_ok
        have hnow_le3 : min now.val (U64.max - 1) ≤ s3.now.val := by rw [hs3_now]; exact hnow_le_now1
        by_cases hdr : ∃ dad, discovery.Link.ready_dad Mem s3 s3.now = ok dad ∧ dad.val < s3.nd.own_len.val
        · obtain ⟨dad, hdad, hdlt⟩ := hdr
          obtain ⟨hemit_part, hunsent_part⟩ :=
            a1_dad_parts hrel_h hadv3 hready hreq_eq hlen_s3 hlen_pos hnow_le3 hdad hdlt
          exact ⟨by dsimp only [hd_nd]; omega, by dsimp only [hd_nd]; omega, hon, hemit_part, hunsent_part,
            hdef_of hrel_h⟩
        obtain ⟨hemit_part, hunsent_part⟩ := hbuild_emit_unsent hd_nd hrel_h (by dsimp only [hd_nd]; omega)
          (fun f s_scr back hscr s'' out' hemit => by
            obtain ⟨dad, ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s3 s3.now inv3.own_len_le
            have hdad := ready_dad_post.run
            have hnlt : ¬ (dad < s3.nd.own_len) := by
              intro h; exact hdr ⟨dad, hdad, h⟩
            change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
            rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
              hdad, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
            unfold fictionet_layer_link.Link.drop_unsent
            rw [ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
              hlen_s3, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hlen_pos)]
            have hle_scr : len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
              have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
                simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
              scalar_tac
            simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)]
            rw [hscr, Std.bind_ok]
            simp only [uncurry_apply_pair]
            have hemit_now : linkLayer.emit s3 s3.now s_scr = ok (s'', out') := by
              rw [emit_eq_at_now s3 now hnow_le3]; exact hemit
            change (do let (self2, _) ← linkLayer.emit s3 s3.now s_scr; ok self2) = ok s''
            rw [hemit_now, Std.bind_ok]; rfl)
          (fun q_r _ inv_r hsol_r _ out hout_len => by
            obtain ⟨s'', out', es_w, q'', a1_emit_core_post⟩ :=
              a1_emit_core inv_r hsol_r hadv3 hready hreq_eq hlen_s3 hlen_pos
                (Nat.max_eq_left hnow_le3) out hout_len
            have h1 := a1_emit_core_post.run
            have h2 := a1_emit_core_post.out_len
            have h3 := a1_emit_core_post.runs
            have h4 := a1_emit_core_post.below_nil
            have h5 := a1_emit_core_post.above_nil
            have h6 := a1_emit_core_post.up_nil
            have h7 := a1_emit_core_post.down_eq
            have h8 := a1_emit_core_post.time_ok
            have h9 := a1_emit_core_post.inv
            have h10 := a1_emit_core_post.solicit_inv
            have h11 := a1_emit_core_post.clock_eq
            have h12 := a1_emit_core_post.clean
            have h13 := a1_emit_core_post.frames_not_dad
            exact ⟨s'', out', es_w, q'', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13 hdr⟩)
        exact ⟨by dsimp only [hd_nd]; omega, by dsimp only [hd_nd]; omega, hon, hemit_part, hunsent_part, hdef_of hrel_h⟩
      · -- Branch A2: `len = 0`, refresh `due := next_due`, then check `arp_due` / `request_header`
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlen_pos)] at hprep_prefix
        obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
        rw [hd_ok, Std.bind_ok] at hprep_prefix
        let s3d : ArrayLink := { s3 with due := d }
        have inv3d : StateInv c s3d q3 := inv3.with_due hd_bound
        have hsol3d : SolicitAtInv s3d := hsol3
        have hdue_max_s3d : s3d.due = core.num.U64.MAX → s3.owed_len.val = 0 ∨ s3.due = core.num.U64.MAX := by
          intro hdm
          have hge_s3 : s3.due.val ≤ s3.now.val := by rw [hs3_now]; exact hge_due
          exact hnd_max_due3 hge_s3 (by change d = core.num.U64.MAX at hdm; rw [← hdm]; exact hd_ok)
        by_cases hlt_arp : s1.now < s3.arp_due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp)] at hprep_prefix
          exact hfinish_none inv3d hsol3d hclk3 hs3_now ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, hdue_max_s3d⟩ hclean13 hprep_prefix (.nil rfl) (by simp)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep_prefix
          obtain ⟨o_r, s4, arpEvents, q4, request_header_spec_with_nd_post⟩ :=
            request_header_spec_with_nd inv3d
          have hreq := request_header_spec_with_nd_post.run
          have fields := request_header_spec_with_nd_post.frame
          have arpRun := request_header_spec_with_nd_post.runs
          have silent := request_header_spec_with_nd_post.silent
          have inv4 := request_header_spec_with_nd_post.inv
          have available := request_header_spec_with_nd_post.some_header
          have stable := request_header_spec_with_nd_post.nd_stable
          rw [hreq] at hprep_prefix
          have seedClock : s3d.now = now1 := hs3_now
          have stateClock : s4.now = now1 := by rw [fields, seedClock]
          have invClock : q4.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by rw [inv4.clock_eq, stateClock, hnow1_val]
          have hsol4 : SolicitAtInv s4 := by rw [fields]; exact hsol3d
          have quiet : ∀ e ∈ arpEvents, (_root_.Link.Calls.rfc c).below e = [] ∧
              (_root_.Link.Calls.rfc c).above e = [] ∧ (_root_.Link.Calls.rfc c).up e = [] ∧
              (_root_.Link.Calls.rfc c).down e = [] ∧
              ((_root_.Link.Calls.rfc c).time e = none ∨
                (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1)))) := by
            intro e found
            simpa only [seedClock, hnow1_val] using silent e found
          have clean := arpClean seedClock stateClock stable inv4
          cases o_r with
          | none =>
            exact hfinish_none inv4 hsol4 invClock stateClock
              ⟨by rw [fields], by rw [fields], by rw [fields], by rw [fields],
                by simpa [s3d] using request_header_upward_length_le inv3d hreq,
                by rw [fields]; exact hdue_max_s3d⟩
              clean hprep_prefix arpRun quiet
          | some hd =>
            obtain ⟨rfl, index, wanted, within⟩ := available hd rfl
            have repeated := (request_header_some_post inv3d hreq).1
            obtain ⟨below, above, up, down, times⟩ := appendArp quiet
            obtain ⟨es_all, _, finish_topRel_post⟩ :=
              finish_topRel hrun hkept inv (runs_append hrun13 arpRun) (xs := [])
                (by simpa [Machines.Calls.tookBelow] using below)
                (by simpa [Machines.Calls.tookAbove] using above)
                (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, up])
                (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, down])
                times inv4 hsol4
                (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_prefix)
                invClock clean
            have read := finish_topRel_post.rel
            have atTime := finish_topRel_post.at_time
            have onTime := finish_topRel_post.on_time
            have link : TopRel c s4 (l ++ es_all) h := by simpa using read
            refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s4, es_all, hprep_prefix, link, atTime, ?_,
              fun impossible => by cases impossible⟩
            intro hd' hhd
            cases hhd
            have noNd : discovery.Link.nd_ready_len Mem s4 s4.now = ok 0#usize := by
              have original : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
                rw [hs3_now, hlen_ok]
                congr 1
                apply UScalar.eq_of_val_eq
                have nonpositive : ¬ (0#usize).val < len.val := hlen_pos
                change ¬ 0 < len.val at nonpositive
                change len.val = 0
                omega
              rw [stateClock, ← hs3_now]
              exact nd_ready_len_zero_of_nd s3 s4 s3.now (by rw [fields]) inv3.own_len_le original
            have owedRead : discovery.Link.ready_owed_offset Mem s4 = ok s4.owed_len := by
              unfold discovery.Link.ready_owed_offset at hready ⊢
              rw [fields]
              simpa only [hreq_eq] using hready
            obtain ⟨emit, unsent⟩ := arpParts link inv4 stateClock owedRead noNd repeated index wanted within
            have fits : MIN_FRAME.val ≤ 1514 := by simp [MIN_FRAME]
            exact ⟨fits, fits, onTime, emit, unsent, hdef_of link⟩
    · -- Branch A3: `s1.now < s3.due`, check `arp_due` / `request_header`
      rw [ite_eq_right_of_eq_false _ _ (eq_false hge_due)] at hprep_prefix
      by_cases hlt_arp : s1.now < s3.arp_due
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt_arp)] at hprep_prefix
        exact hfinish_none inv3 hsol3 hclk3 hs3_now ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun h => Or.inr h⟩ hclean13 hprep_prefix (.nil rfl) (by simp)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt_arp)] at hprep_prefix
        obtain ⟨o_r, s4, arpEvents, q4, request_header_spec_with_nd_post⟩ :=
          request_header_spec_with_nd inv3
        have hreq := request_header_spec_with_nd_post.run
        have fields := request_header_spec_with_nd_post.frame
        have arpRun := request_header_spec_with_nd_post.runs
        have silent := request_header_spec_with_nd_post.silent
        have inv4 := request_header_spec_with_nd_post.inv
        have available := request_header_spec_with_nd_post.some_header
        have stable := request_header_spec_with_nd_post.nd_stable
        rw [hreq] at hprep_prefix
        have seedClock : s3.now = now1 := hs3_now
        have stateClock : s4.now = now1 := by rw [fields, seedClock]
        have invClock : q4.arp.clock = max s.now.val (min now.val (U64.max - 1)) := by rw [inv4.clock_eq, stateClock, hnow1_val]
        have hsol4 : SolicitAtInv s4 := by rw [fields]; exact hsol3
        have quiet : ∀ e ∈ arpEvents, (_root_.Link.Calls.rfc c).below e = [] ∧
            (_root_.Link.Calls.rfc c).above e = [] ∧ (_root_.Link.Calls.rfc c).up e = [] ∧
            (_root_.Link.Calls.rfc c).down e = [] ∧
            ((_root_.Link.Calls.rfc c).time e = none ∨
              (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1)))) := by
          intro e found
          simpa only [seedClock, hnow1_val] using silent e found
        have clean := arpClean seedClock stateClock stable inv4
        cases o_r with
        | none =>
          exact hfinish_none inv4 hsol4 invClock stateClock
            ⟨by rw [fields], by rw [fields], by rw [fields], by rw [fields],
              request_header_upward_length_le inv3 hreq, by rw [fields]; exact fun h => Or.inr h⟩
            clean hprep_prefix arpRun quiet
        | some hd =>
          obtain ⟨rfl, index, wanted, within⟩ := available hd rfl
          have repeated := (request_header_some_post inv3 hreq).1
          obtain ⟨below, above, up, down, times⟩ := appendArp quiet
          obtain ⟨es_all, _, finish_topRel_post⟩ :=
            finish_topRel hrun hkept inv (runs_append hrun13 arpRun) (xs := [])
              (by simpa [Machines.Calls.tookBelow] using below)
              (by simpa [Machines.Calls.tookAbove] using above)
              (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, up])
              (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, down])
              times inv4 hsol4
              (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_prefix)
              invClock clean
          have read := finish_topRel_post.rel
          have atTime := finish_topRel_post.at_time
          have onTime := finish_topRel_post.on_time
          have link : TopRel c s4 (l ++ es_all) h := by simpa using read
          refine ⟨some ⟨MIN_FRAME, (), 0#usize⟩, s4, es_all, hprep_prefix, link, atTime, ?_,
            fun impossible => by cases impossible⟩
          intro hd' hhd
          cases hhd
          have noNd : discovery.Link.nd_ready_len Mem s4 s4.now = ok 0#usize := by
            have original : discovery.Link.nd_ready_len Mem s3 s3.now = ok 0#usize := by
              have future : s3.now.val < s3.due.val := by
                rw [hs3_now]
                exact Nat.lt_of_not_ge hge_due
              obtain ⟨length, _, _, _, _, nd_ready_len_post⟩ :=
                LinkLayerNdWire.nd_ready_len_spec s3 s3.now inv3.own_len_le
              have output := nd_ready_len_post.len_run
              rw [output]
              congr 1
              apply UScalar.eq_of_val_eq
              exact nd_ready_len_zero_of_lt_due inv3 hsol3 future length output
            rw [stateClock, ← hs3_now]
            exact nd_ready_len_zero_of_nd s3 s4 s3.now (by rw [fields]) inv3.own_len_le original
          have owedRead : discovery.Link.ready_owed_offset Mem s4 = ok s4.owed_len := by
            unfold discovery.Link.ready_owed_offset at hready ⊢
            rw [fields]
            simpa only [hreq_eq] using hready
          obtain ⟨emit, unsent⟩ := arpParts link inv4 stateClock owedRead noNd repeated index wanted within
          have fits : MIN_FRAME.val ≤ 1514 := by simp [MIN_FRAME]
          exact ⟨fits, fits, onTime, emit, unsent, hdef_of link⟩
  · -- Branch B: `ready < s3.owed_len`, emit queued ARP reply or queued ND NA!
    rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)] at hprep_prefix
    have hready_lt : ready.val < s3.owed_len.val := by
      have : ready.val ≠ s3.owed_len.val := fun e => hreq_eq (UScalar.eq_of_val_eq e); omega
    have h8 : s3.owed.to_slice.len = 8#usize :=
      UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s3.owed.property])
    have hidx_spec : ∃ idx : Usize, ring_at s3.owed_start ready 8#usize = ok idx ∧
        idx.val = (s3.owed_start.val + ready.val) % 8 ∧ idx.val < 8 := by
      have h8v : (8#usize).val = 8 := rfl
      obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s3.owed_start ready 8#usize
        (by rw [h8v]; exact inv3.owed_start_lt)
        (by rw [h8v]; have := inv3.owed_len_le; omega) (by decide)
      rw [h8v] at hidxv
      exact ⟨idx, hidx, hidxv, by rw [hidxv]; exact Nat.mod_lt _ (show 0 < 8 by decide)⟩
    obtain ⟨idx, hidx, hidx_mod, hidx_lt⟩ := hidx_spec
    have hidx_len : idx.val < s3.owed.to_slice.length := by
      rw [Slice.length, Array.val_to_slice, s3.owed.property]; exact hidx_lt
    obtain ⟨item, hitem_ok, hitem_v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s3.owed.to_slice idx hidx_len)
    obtain ⟨n_len, owed_len_of_post⟩ := LinkLayerNdWire.owed_len_of_spec item
    have hn_ok := owed_len_of_post.run
    have hn_le1514 := owed_len_of_post.len_le
    have hn_arp := owed_len_of_post.arp_len
    have hn_nd := owed_len_of_post.nd_len
    have hprep_ow : linkLayer.prepare s now =
        ok (some { len := n_len, requested := (), least := 0#usize }, s3) := by
      rw [hprep_prefix, mem_owed_ref, Std.bind_ok, h8]
      dsimp only
      rw [hidx, Std.bind_ok, hitem_ok, Std.bind_ok, hn_ok, Std.bind_ok]
    have hring_get : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready.val]? = some item := by
      unfold ringElems
      rw [List.getElem?_map, List.getElem?_range hready_lt, Option.map_some]
      congr 1
      rw [← hidx_mod, LinkStationSend.getD_eq _ _ _ (by rw [s3.owed.property]; exact hidx_lt)]
      simpa [Array.val_to_slice] using hitem_v.symm
    obtain ⟨es_all, qf, finish_topRel_post⟩ :=
      finish_topRel hrun hkept inv hrun13 (now := now) (xs := [])
        (by simpa [Machines.Calls.tookBelow] using hb13)
        (by simpa [Machines.Calls.tookAbove] using ha13)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, hu13])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, hd13])
        ht13 inv3 hsol3
        (LinkLayerWakeProgress.prepare_preserves_resolution_capacity inv hcap hprep_ow)
        hclk3 hclean13
    have hrel' := finish_topRel_post.rel
    have hat := finish_topRel_post.at_time
    have hon := finish_topRel_post.on_time
    have hrel_h : TopRel c s3 (l ++ es_all) h := by simpa using hrel'
    refine ⟨some { len := n_len, requested := (), least := 0#usize }, s3, es_all, hprep_ow, hrel_h, hat, ?_, fun hc => by cases hc⟩
    intro hd' hhd; cases hhd
    have hn_le96 : n_len.val ≤ 96 := by
      cases hitem_case : item with
      | Arp arp =>
        have hn60 : n_len = MIN_FRAME := hn_arp arp hitem_case
        rw [hn60]; simp [MIN_FRAME]
      | Nd out_nd =>
        have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
          List.mem_of_getElem? (by rwa [hitem_case] at hring_get)
        obtain ⟨_, live, -, -, hlive⟩ := inv3.owed_nd_rel
        have hout_mem : out_nd ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) :=
          List.mem_filterMap.mpr ⟨.Nd out_nd, hmem_nd, rfl⟩
        obtain ⟨sol, -, hrel_nd⟩ := LinkLayerNdCore.list_forall2_mem_left hlive hout_mem
        obtain ⟨target, -, hhdr, -⟩ := hrel_nd.header_source
        exact nd_na_len_le_96 out_nd n_len ⟨_, _, _, target, hhdr⟩ (by rwa [hitem_case] at hn_ok)
    obtain ⟨hemit_part, hunsent_part⟩ := hbuild_emit_unsent { len := n_len, requested := (), least := 0#usize } hrel_h hn_le96
      (fun f s_scr back hscr s'' out' hemit => by
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = _
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
        rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq)]
        unfold fictionet_layer_link.Link.drop_unsent
        rw [ite_eq_right_of_eq_false _ _ (eq_false hreq_eq), mem_owed_ref, Std.bind_ok]
        dsimp only
        rw [h8, hidx, Std.bind_ok, hitem_ok, Std.bind_ok, hn_ok, Std.bind_ok]
        have hle_scr : n_len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
          have : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
            simp [Slice.len, Slice.length, Array.val_to_slice, Array.repeat_val]
          scalar_tac
        simp only [lift, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hle_scr)]
        rw [hscr, Std.bind_ok]
        simp only [uncurry_apply_pair]
        have hemit_now : linkLayer.emit s3 s3.now s_scr = ok (s'', out') := by
          rw [emit_eq_at_now s3 now (by rw [hs3_now]; exact hnow_le_now1)]; exact hemit
        change (do let (self2, _) ← linkLayer.emit s3 s3.now s_scr; ok self2) = ok s''
        rw [hemit_now, Std.bind_ok]; rfl)
      (fun q_r hrun_r inv_r hsol_r hfresh_r out hout_len => by
        have hmax_s3 : max s3.now.val (min now.val (U64.max - 1)) = s3.now.val :=
          Nat.max_eq_left (by rw [hs3_now]; exact hnow_le_now1)
        cases hitem_case : item with
        | Arp arp =>
          have hn60 : n_len = MIN_FRAME := hn_arp arp hitem_case
          have h60 : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
          have hout60 : out.val.length = 60 := by rw [← h60, ← hn60]; exact hout_len
          obtain ⟨item', s'', pop_owed_post⟩ :=
            pop_owed_spec s3 ready inv_r.owed_start_lt inv_r.owed_len_le hready_lt
          have hpop := pop_owed_post.run
          have hs''_st := pop_owed_post.owed_start_lt
          have hs''_len := pop_owed_post.owed_len_dec
          have hs''_eq := pop_owed_post.frame
          have hsplit := pop_owed_post.split
          have hring'' := pop_owed_post.ring
          have hitem'_eq : item' = .Arp arp := by
            have hrl : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).length = s3.owed_len.val := by
              simp [ringElems]
            have h1 := congrArg (fun l => l[ready.val]?) hsplit
            rw [List.getElem?_append_right (by rw [List.length_take]; omega),
              List.length_take, Nat.min_eq_left (by omega), Nat.sub_self] at h1
            simp only [List.cons_append, List.getElem?_cons_zero] at h1
            rw [hring_get, hitem_case] at h1; exact Option.some.inj h1.symm
          subst hitem'_eq
          have htake_no_arp : owedArps ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).take ready.val) = [] := by
            unfold owedArps
            rw [List.filterMap_eq_nil_iff]
            intro x hx
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            have hj_lt : j < ready.val := by rw [List.length_take] at hj; omega
            obtain ⟨out_j, hj_get, -⟩ := hready_prev j hj_lt
            have hget_take : ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).take ready.val)[j]? = some (.Nd out_j) := by
              rw [List.getElem?_take_of_lt hj_lt]; exact hj_get
            rw [List.getElem?_eq_getElem hj] at hget_take
            have heq_j : ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).take ready.val)[j] = .Nd out_j :=
              Option.some.inj hget_take
            rw [heq_j]
          have howed_arps_split : owedArps (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) =
              arp :: owedArps ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).drop (ready.val + 1)) := by
            conv_lhs => rw [hsplit]
            unfold owedArps at htake_no_arp ⊢
            rw [List.filterMap_append, htake_no_arp, List.nil_append, List.filterMap_cons]
          have howed_arps'' : owedArps (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8) =
              owedArps ((ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8).drop (ready.val + 1)) := by
            rw [hring'']
            unfold owedArps at htake_no_arp ⊢
            rw [List.filterMap_append, htake_no_arp, List.nil_append]
          have howed_nds'' : owedNds (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8) =
              owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8) := by
            rw [hring'']; conv_rhs => rw [hsplit]
            simp [owedNds, List.filterMap_append]
          have hrel_arp := inv_r.owed_arp_rel
          rw [howed_arps_split] at hrel_arp
          cases hq_ow : q_r.arp.owed with
          | nil => rw [hq_ow] at hrel_arp; cases hrel_arp
          | cons o rest_o =>
            rw [hq_ow] at hrel_arp
            cases hrel_arp with
            | cons hrel_o hrel_rest =>
              obtain ⟨out', r, arp_reply_step_post⟩ := arp_reply_step inv_r arp o hrel_o out hout60
              have hwa := arp_reply_step_post.run
              have hout'_len := arp_reply_step_post.out_len
              have henc := arp_reply_step_post.encodes
              let q'' : _root_.Link.Calls.State := { q_r with arp := { q_r.arp with owed := rest_o } }
              have hstep_r : _root_.Link.Calls.Step c q_r (.station (.reply r (out'.val.map _root_.Link.ofWire))) q'' := by
                refine LinkStep.station_iff.mpr ⟨{ q_r.arp with owed := rest_o }, q_r.nd.missedDeadline, { station := ?_, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ hc => by cases hc), medium := Or.inr inv_r.bareIp_false }⟩
                exact LinkStationStep.reply_iff.mpr ⟨o, rest_o, { owed_eq := hq_ow, encodes := henc, next := rfl }⟩
              have hs''_addr : s''.address = s3.address := by rw [hs''_eq]
              have hs''_len_le : s''.owed_len.val ≤ 8 := by have := inv_r.owed_len_le; omega
              have inv'' : StateInv c s'' q'' := by
                rw [hs''_eq]
                exact
                  (LinkStateFrame.inv_frame inv_r [.owed, .owedStart, .owedLen] [.arpOwed]
                    (by frame_same)
                    (by frame_same)
                    (by
                      state_frame_rest
                      case owedStartLt =>
                        exact hs''_st
                      case owedLenLe =>
                        exact hs''_len_le
                      case owedArpRel =>
                        change List.Forall₂ (ArpOwedRel (s3.address.val.map _root_.Link.ofWire))
                          (owedArps (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8)) rest_o
                        rw [howed_arps'']; exact hrel_rest
                      case owedNdRel =>
                        change ∃ dropped live, q_r.nd.owedNa.Perm (dropped ++ live) ∧
                          (∀ x ∈ dropped, q_r.nd.missedDeadline = true ∨
                            (q_r.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
                            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                              Option.any (fun x => x.reach != _root_.Link.Nd.Host.Reach.incomplete) (q_r.nd.cache x.ip.src) = true) ∧
                            x.received + 1000 < s3.now.val) ∧
                          List.Forall₂ (NdNaRel c q_r s3.address) (owedNds (ringElems s''.owed.val s''.owed_start.val s''.owed_len.val 8)) live
                        rw [howed_nds'']; exact inv_r.owed_nd_rel))
              have hsol'' : SolicitAtInv s'' := by rw [hs''_eq]; exact hsol_r
              have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
                change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
                unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
                rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq),
                  hpop, Std.bind_ok]
                change (do let out1 ← Link.write_arp Mem s'' arp out; ok (s'', out1)) = ok (s'', out')
                have hwa'' : Link.write_arp Mem s'' arp out = ok out' := by
                  unfold Link.write_arp at hwa ⊢; rw [hs''_addr]; exact hwa
                rw [hwa'', Std.bind_ok]
              let ev := _root_.Link.Calls.Ev.station (.reply r (out'.val.map _root_.Link.ofWire))
              exact ⟨s'', out', [ev], q'', hemit, by rw [hn60, h60]; exact hout'_len, runs_single hstep_r,
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                by simp [ev, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
                inv'', hsol'', by change q_r.arp.clock = _; rw [inv_r.clock_eq, hmax_s3],
                fun hcl => by
                  rw [hmax_s3] at hcl ⊢
                  exact cleanAt_of_nd_eq hcl (le_refl _)
                    (by change { q_r.nd with missedDeadline := false } = q_r.nd; exact nd_with_missed_false hcl.1) hcl.1
                    (by rw [hs''_eq]) howed_nds'',
                fun e he _ t a opts ip icmp r w heq => by
                  simp only [List.mem_singleton] at he; subst he; simp [ev] at heq⟩
        | Nd out_nd =>
          have hring_nd : (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8)[ready.val]? = some (.Nd out_nd) := by
            rwa [hitem_case] at hring_get
          have hknown : out_nd.target_link = .Known := by
            have h := hready_at hready_lt
            rw [hring_nd] at h; exact h
          have hmem_nd : Owed.Nd out_nd ∈ ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8 :=
            List.mem_of_getElem? hring_nd
          obtain ⟨hany, hunic, -⟩ := hpruned3 out_nd hmem_nd
          have hcache_eq : ∀ a, q_r.nd.cache a = q3.nd.cache a := fun a => by
            rw [inv_r.cache_eq, inv3.cache_eq]
          have hunic_r : _root_.Link.Nd.isMulticast (ip6Of out_nd.destination) = false →
              ∃ en, q_r.nd.cache (ip6Of out_nd.destination) = some en ∧
                en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out_nd.to) := by
            intro hnmc; rw [hcache_eq]; exact hunic hknown hnmc
          obtain ⟨pl, hpl, hn_val⟩ := hn_nd out_nd hitem_case
          obtain ⟨s'', out', sol, reply, opts, ip, icmp, r, q'', owed_na_emit_post⟩ :=
            LinkLayerNdWire.owed_na_emit_spec inv_r ready out hready_lt out_nd hring_nd hknown hany hunic_r
              ⟨pl, hpl, by rw [← hn_val]; exact hout_len⟩
          have hpop := owed_na_emit_post.pop
          have hwrite := owed_na_emit_post.write
          have hout'_len := owed_na_emit_post.out_len
          have hstep_na := owed_na_emit_post.step
          have inv'' := owed_na_emit_post.inv
          obtain ⟨_, s''_p, pop_owed_post⟩ :=
            pop_owed_spec s3 ready inv_r.owed_start_lt inv_r.owed_len_le hready_lt
          have hpop_p := pop_owed_post.run
          have hs''_eq := pop_owed_post.frame
          rw [hpop, ok.injEq, Prod.mk.injEq] at hpop_p
          obtain ⟨-, rfl⟩ := hpop_p
          have hsol'' : SolicitAtInv s'' := by rw [hs''_eq]; exact hsol_r
          have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
            change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
            unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
            rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hreq_eq),
              hpop, Std.bind_ok]
            have haddr_eq : s''.address = s3.address := by rw [hs''_eq]
            change (do let out1 ← write_header out out_nd.to s''.address IPV6; let (s_sl, index_mut_back) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER }; let s1 ← ndwire.write out_nd s''.address s_sl; ok (s'', index_mut_back s1)) = ok (s'', out')
            rw [haddr_eq]
            cases hw1 : write_header out out_nd.to s3.address IPV6 with
            | vis _ _ => simp [hw1] at hwrite
            | div => simp [hw1] at hwrite
            | ret out1 =>
              simp only [hw1, bind_tc_ok, Std.bind_ok] at hwrite ⊢
              cases hi1 : core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out1 { start := HEADER } with
              | vis _ _ => simp [hi1] at hwrite
              | div => simp [hi1] at hwrite
              | ret p =>
                rcases p with ⟨sl, back⟩
                simp only [hi1, bind_tc_ok, Std.bind_ok] at hwrite ⊢
                change (do let sl1 ← ndwire.write out_nd s3.address sl; ok (back sl1)) = ok out' at hwrite
                change (do let sl1 ← ndwire.write out_nd s3.address sl; ok (s'', back sl1)) = ok (s'', out')
                cases hw2 : ndwire.write out_nd s3.address sl with
                | vis _ _ => simp [hw2] at hwrite
                | div => simp [hw2] at hwrite
                | ret sl1 =>
                  have hw2' : ndwire.write out_nd s3.address sl = ok sl1 := hw2
                  rw [hw2', Std.bind_ok, ok.injEq] at hwrite
                  rw [Std.bind_ok, hwrite]
          let ev := _root_.Link.Calls.Ev.na s3.now.val sol reply opts ip icmp r (out'.val.map _root_.Link.ofWire)
          have hclean_na : CleanAt c s3 q_r s3.now.val → CleanAt c s'' q'' s3.now.val :=
            emit_frame_step_preserves_cleanAt hstep_na rfl rfl rfl rfl rfl inv''
          exact ⟨s'', out', [ev], q'', hemit, by change out'.val.length = n_len.val; rw [hout'_len]; exact hout_len,
            runs_single hstep_na,
            by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
            by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
            by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
            by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl,
            fun e he => by
              simp only [List.mem_singleton] at he; subst he
              exact Or.inr (by rw [hmax_s3]; rfl),
            inv'', hsol'', by rw [(step_clock hstep_na).2, hmax_s3],
            by rw [hmax_s3]; exact hclean_na,
            fun e he _ t a opts ip icmp r w heq => by
              simp only [List.mem_singleton] at he; subst he; simp [ev] at heq⟩)
    exact ⟨hn_le1514, hn_le1514, hon, hemit_part, hunsent_part, hdef_of hrel_h⟩

end LinkLayerTop
