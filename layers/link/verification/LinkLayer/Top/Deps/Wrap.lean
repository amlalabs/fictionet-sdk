import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Effect.Discovery.Timers
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Progress.OverdueStays
import LinkLayer.Lemmas.StationSend
import LinkLayer.Step.Nd.Core
import LinkLayer.Step.Nd.Wire
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `wrap_v6_full`. -/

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

/-- The clock after `prepare`'s timers and prune: the clock `advance` set. -/
private theorem settle_now {s₀ s1 s2 s3 : ArrayLink} {now : U64}
    (settle : LinkEffect.PrepareSettle Mem s₀ now s1 s2 s3) :
    s3.now.val = max s₀.now.val (min now.val (U64.max - 1)) := by
  have hadv := settle.advance
  have hnow1 : s1.now.val = max s₀.now.val (min now.val (U64.max - 1)) := by
    rw [advance_spec, ok.injEq] at hadv; rw [← hadv]
    exact advance_now_val s₀ now
  have h2 : s2.now = s1.now := by
    have timers := settle.timers
    cases timers with
    | due _ run => exact (timers_now_solicit run).1
    | early _ => rfl
  have h3 : s3.now = s2.now := by
    have prune := settle.prune
    cases prune with
    | owed _ run => exact (prune_owed_now_solicit run).1
    | empty _ => rfl
  rw [h3, h2]; exact hnow1

private theorem prepare_now_eq {s₀ s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : linkLayer.prepare s₀ now = ok (o, s)) : s.now.val = max s₀.now.val (min now.val (U64.max - 1)) := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ now = ok (o, s) at h
  cases (LinkEffect.prepare_effect Mem s₀ now o s).mp h with
  | owed settle => exact settle_now settle
  | nd settle => exact settle_now settle
  | held settle _ held => cases held <;> (have h := settle_now settle; exact h)
  | due settle _ _ _ _ _ _ tail =>
    have clock := settle_now settle
    cases tail with
    | quiet _ => exact clock
    | request _ header => rw [request_header_now_eq header]; exact clock
  | idle settle _ _ _ tail =>
    have clock := settle_now settle
    cases tail with
    | quiet _ => exact clock
    | request _ header => rw [request_header_now_eq header]; exact clock

/-- Preparing advances time, may prune owed frames and scan failed ARP requests.
It can neither replace a live resolved row nor invent a remembered request. -/
theorem prepare_keeps_arp_rows {before after : ArrayLink} {now : U64}
    {offer : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    {q : _root_.Link.Calls.State} (ran : linkLayer.prepare before now = ok (offer, after)) :
    (∀ entry, ArpEntryHasRow { before with now := after.now } entry → ArpEntryHasRow after entry) ∧
      (ArpRequestsRecorded before q → ArpRequestsRecorded after q) := by
  have rowsOfSettle {s1 s2 s3 : ArrayLink} (settle : LinkEffect.PrepareSettle Mem before now s1 s2 s3) :
      s3.neighbours = before.neighbours := by
    have first := (advance_step_kept settle.advance).unchanged.1
    have second : s2.neighbours = s1.neighbours := by
      cases settle.timers with
      | early _ => rfl
      | due _ turn => exact (timers_step_kept turn).unchanged.1
    have third : s3.neighbours = s2.neighbours := by
      cases settle.prune with
      | empty _ => rfl
      | owed _ run => exact (prune_owed_step_kept run).unchanged.1
    exact third.trans (second.trans first)
  have sameRows {out : ArrayLink} (rows : out.neighbours = before.neighbours) :
      (∀ entry, ArpEntryHasRow { before with now := out.now } entry → ArpEntryHasRow out entry) ∧
      (ArpRequestsRecorded before q → ArpRequestsRecorded out q) :=
    ⟨fun entry held => by simpa only [ArpEntryHasRow, rows] using held,
      fun requests => requests.same (congrArg (·.val) rows)⟩
  have tailRows {a b : ArrayLink} {tick : U64} {o}
      (tail : LinkEffect.PrepareArp Mem tick a o b) (rows : a.neighbours = before.neighbours) :
      (∀ entry, ArpEntryHasRow { before with now := b.now } entry → ArpEntryHasRow b entry) ∧
      (ArpRequestsRecorded before q → ArpRequestsRecorded b q) := by
    cases tail with
    | quiet _ => exact sameRows rows
    | request _ request =>
      have clock := request_header_now_eq request
      obtain ⟨live, stamps⟩ := sameRows rows
      cases (LinkEffect.request_header_effect Mem _ _ _).mp request with
      | early _ => exact ⟨live, stamps⟩
      | scanned _ fail scan =>
        have saved := fail_due_arp_keeps_record (q := q) fail
        constructor
        · intro entry held
          have liveNow := live entry (by rwa [clock] at held)
          rw [scan.frame]
          exact saved.1 entry liveNow
        · intro requests
          rw [scan.frame]
          exact saved.2 (stamps requests)
  cases (LinkEffect.prepare_effect Mem before now offer after).mp ran with
  | owed settle => exact sameRows (rowsOfSettle settle)
  | nd settle => exact sameRows (rowsOfSettle settle)
  | held settle _ held =>
    have rows := rowsOfSettle settle
    cases held <;> exact sameRows rows
  | due settle _ _ _ _ _ _ tail =>
    have rows := rowsOfSettle settle
    exact tailRows tail rows
  | idle settle _ _ _ tail => exact tailRows tail (rowsOfSettle settle)

theorem prepare_now_ge {s₀ s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : linkLayer.prepare s₀ now = ok (o, s)) : min now.val (U64.max - 1) ≤ s.now.val := by
  rw [prepare_now_eq h]; exact le_max_right _ _

theorem prepare_at_output_now {s₀ s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : linkLayer.prepare s₀ now = ok (o, s)) : linkLayer.prepare s₀ s.now = ok (o, s) := by
  have heq_now : s.now.val = max s₀.now.val (min now.val (U64.max - 1)) := prepare_now_eq h
  have hadv_eq : Link.advance Mem s₀ s.now = Link.advance Mem s₀ now := by
    rw [advance_spec, advance_spec]
    congr 1; congr 1
    apply UScalar.eq_of_val_eq
    rw [advance_now_val, advance_now_val, heq_now]
    omega
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ s.now = ok (o, s)
  rw [LinkEffect.prepare_advance_congr Mem s₀ now s.now hadv_eq]
  exact h

private def v6DummyState (q : _root_.Link.Calls.State) (t : Nat) (hop dst : _root_.Link.Nd.Ip6) (m0 : Bool) :
    _root_.Link.Calls.State :=
  let qt0 := { q.at t with nd := { q.nd with missedDeadline := m0 } }
  let q_pre0 := if _root_.Link.Nd.isMulticast hop || _root_.Link.Nd.isMulticast dst ||
      _root_.Link.Nd.isUnspecified dst then qt0
    else { qt0 with nd := { qt0.nd with dest := qt0.nd.dest.sent dst hop } }
  if _root_.Link.Nd.isMulticast hop then q_pre0
  else match q.nd.cache hop with
    | some en =>
        let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
        { q_pre0 with nd := (q_pre0.nd.setEntry t hop ns.1 false).act hop ns.2 }
    | none => q_pre0

private theorem v6DummyState_spec (q : _root_.Link.Calls.State) (t : Nat) (hop dst : _root_.Link.Nd.Ip6) (m0 : Bool) :
    let qt0 := { q.at t with nd := { q.nd with missedDeadline := m0 } }
    let q_pre0 := if _root_.Link.Nd.isMulticast hop || _root_.Link.Nd.isMulticast dst ||
        _root_.Link.Nd.isUnspecified dst then qt0
      else { qt0 with nd := { qt0.nd with dest := qt0.nd.dest.sent dst hop } }
    if _root_.Link.Nd.isMulticast hop then v6DummyState q t hop dst m0 = q_pre0
    else ∀ en, q.nd.cache hop = some en →
      let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
      v6DummyState q t hop dst m0 = { q_pre0 with nd := (q_pre0.nd.setEntry t hop ns.1 false).act hop ns.2 } := by
  dsimp only [v6DummyState]
  cases hmc : _root_.Link.Nd.isMulticast hop with
  | true => simp only [↓reduceIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro en hc; rw [hc]

private structure Send6StepFacts (c : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State)
    (f : StackBoundary.Frame) (hop : _root_.Link.Nd.Ip6)
    (r : _root_.Link.Eth.Request) (w : _root_.Link.Bytes) : Prop where
  hop_eq : hop.toList = f.nextHop
  src_eq : r.src = c.station.recog.station
  tag_none : r.tag = none
  ipv6_encodes : _root_.Link.Nd.Ipv6EncodesUpTo c.deviceMtu q.nd.vars.linkMtu hop f.bytes r w
  unicast_cache : _root_.Link.Nd.isMulticast hop = false →
    ∃ en m', q.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m'

private theorem send6_step_extract {c : _root_.Link.Calls.Config}
    {q q_out : _root_.Link.Calls.State} {t : Nat}
    {f : StackBoundary.Frame} {hop : _root_.Link.Nd.Ip6}
    {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    (hstep : _root_.Link.Calls.Step c q (.send6 t f hop r w) q_out) :
    Send6StepFacts c q f hop r w := by
  replace hstep := LinkStep.send6_iff.mp hstep
  obtain ⟨_, hstep⟩ := hstep
  have hhop_list := hstep.hop_eq
  have hr_src := hstep.src_eq
  have hr_tag := hstep.untagged
  have hipv6_enc := hstep.encodes
  have hrest := hstep.next
  refine ⟨hhop_list, hr_src, hr_tag, hipv6_enc, fun hmc => ?_⟩
  simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
  obtain ⟨en, m', hcache_q, hne_inc, hlink, hrdst, -⟩ := hrest
  exact ⟨en, m', hcache_q, hne_inc, hlink, hrdst⟩

private theorem wrap_v6_extract_eth {c : _root_.Link.Calls.Config}
    {s s1 : ArrayLink} {q q1 : _root_.Link.Calls.State} {m : Bool}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hhdr : LinkEffect.headerAnswer Mem s rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (hout_ge : hd.len.val ≤ out.length) (hout_eq : out.length - hd.len.val = rq.bytes.val)
    (hwrap6 : Link.wrapping6 Mem s now (core.num.U128.from_be_bytes a) out = ok s1)
    (hs1_addr : s1.address = s.address)
    (hq1_clk : q1.arp.clock = max s.now.val (min now.val (U64.max - 1))) (hq1_en : q1.nd.ipv6Disabled = false)
    (hq1_pre : LinkLayerState.Sending6Pre q q1 (ip6Of (core.num.U128.from_be_bytes a)) (max s.now.val (min now.val (U64.max - 1))))
    (hm_at : _root_.Link.Calls.missedAt c q1.nd (max s.now.val (min now.val (U64.max - 1))) m) :
    ∃ out' r,
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s1, out') ∧
      out'.length = out.length ∧
      out'.val.drop 14 = out.val.drop 14 ∧
      (ip6Of (core.num.U128.from_be_bytes a)).toList = a.val.map _root_.Link.ofWire ∧
      r.src = c.station.recog.station ∧
      r.tag = none ∧
      _root_.Link.Nd.Ipv6EncodesUpTo c.deviceMtu q1.nd.vars.linkMtu (ip6Of (core.num.U128.from_be_bytes a))
        ((out.val.drop 14).map _root_.Link.ofWire) r
        ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0) ∧
      (_root_.Link.Nd.isMulticast (ip6Of (core.num.U128.from_be_bytes a)) = false →
        ∃ en m', q1.nd.cache (ip6Of (core.num.U128.from_be_bytes a)) = some en ∧
          en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m') := by
  obtain ⟨out', r, wrap_v6_eth_post⟩ :=
    LinkLayerNdWire.wrap_v6_eth_spec inv rq a hhop hd hhdr now out hout_ge hout_eq
      s1 q1 (v6DummyState q1 (max s.now.val (min now.val (U64.max - 1))) (ip6Of (core.num.U128.from_be_bytes a))
        (_root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24) m)
      m hwrap6 hs1_addr hq1_clk.le hq1_en hq1_pre hm_at
      (by
        generalize (ip6Of (core.num.U128.from_be_bytes a)) = hop
        exact v6DummyState_spec q1 (max s.now.val (min now.val (U64.max - 1))) hop
          (_root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24) m)
  have hwrap_ok := wrap_v6_eth_post.run
  have hout'_len := wrap_v6_eth_post.len_eq
  have hdrop14 := wrap_v6_eth_post.drop_eq
  have hstep_dummy := wrap_v6_eth_post.step
  obtain ⟨hhop_list, hr_src, hr_tag, hipv6_enc, hunic⟩ := send6_step_extract hstep_dummy
  exact ⟨out', r, hwrap_ok, hout'_len, hdrop14, hhop_list, hr_src, hr_tag, hipv6_enc, hunic⟩

private theorem wrap_v6_step_join {c : _root_.Link.Calls.Config}
    {q1 q' : _root_.Link.Calls.State} {t : Nat}
    {f : StackBoundary.Frame} {hop : _root_.Link.Nd.Ip6}
    {r : _root_.Link.Eth.Request} {w : _root_.Link.Bytes}
    {m : Bool} {es_post : List _root_.Link.Calls.Ev}
    (hq1_clk : q1.arp.clock = t)
    (hq1_en : q1.nd.ipv6Disabled = false) (hbare : c.bareIp = false)
    (hfresh : ∀ en, q1.nd.cache hop = some en → en.reach = .reachable →
      t < q1.nd.since hop + q1.nd.vars.reachableTime)
    (hhop_list : hop.toList = f.nextHop)
    (hr_src : r.src = c.station.recog.station)
    (hr_tag : r.tag = none)
    (hipv6_enc : _root_.Link.Nd.Ipv6EncodesUpTo c.deviceMtu q1.nd.vars.linkMtu hop f.bytes r w)
    (hm_at : _root_.Link.Calls.missedAt c q1.nd t m)
    (hunic : _root_.Link.Nd.isMulticast hop = false →
      ∃ en m', q1.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧ r.dst = m')
    (hrun_post :
      let dst := _root_.Link.Nd.ip6At f.bytes 24
      let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
      let q_d := if _root_.Link.Nd.isMulticast hop || _root_.Link.Nd.isMulticast dst ||
          _root_.Link.Nd.isUnspecified dst then qt
        else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst hop } }
      let q_send :=
        if _root_.Link.Nd.isMulticast hop then q_d
        else match q1.nd.cache hop with
          | some en =>
              if en.reach ≠ .incomplete then
                let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
                { q_d with nd := (q_d.nd.setEntry t hop ns.1 false).act hop ns.2 }
              else q_d
          | none => q_d
      Machines.Rfc.Runs (fun x => x = q_send) (_root_.Link.Calls.Step c) es_post q') :
    ∃ q_mid,
      _root_.Link.Calls.Step c q1 (.send6 t f hop r w) q_mid ∧
      Machines.Rfc.Runs (fun x => x = q_mid) (_root_.Link.Calls.Step c) es_post q' := by
  have hq1_at : q1.at t = q1 := by
    unfold _root_.Link.Calls.State.at
    cases q1 with
    | mk arp addrs4 dups nd =>
      cases arp; simp only at hq1_clk; subst hq1_clk; rfl
  let qt := { q1 with nd := { q1.nd with missedDeadline := m } }
  cases hmc : _root_.Link.Nd.isMulticast hop with
  | true =>
    have hrun_post' : Machines.Rfc.Runs (fun x => x = qt) (_root_.Link.Calls.Step c) es_post q' := by
      simpa only [hmc, Bool.true_or, ↓reduceIte] using hrun_post
    refine ⟨qt, (LinkStep.send6_iff.mpr ⟨m, { clock_le := by rw [hq1_clk], ethernet := hbare, ipv6_on := hq1_en, hop_eq := hhop_list, reach_fresh := hfresh, src_eq := hr_src, untagged := hr_tag, encodes := hipv6_enc, missed := hm_at, next := ?_ }⟩), hrun_post'⟩
    simp only [hmc, Bool.true_or, ↓reduceIte, hq1_at]; rfl
  | false =>
    obtain ⟨en, m', hcache_q1, hne_inc, hlink, hrdst⟩ := hunic hmc
    cases hdu : (_root_.Link.Nd.isMulticast (_root_.Link.Nd.ip6At f.bytes 24) ||
        _root_.Link.Nd.isUnspecified (_root_.Link.Nd.ip6At f.bytes 24)) with
    | true =>
      let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
      let qm : _root_.Link.Calls.State := { qt with nd := (qt.nd.setEntry t hop ns.1 false).act hop ns.2 }
      have hrun_post' : Machines.Rfc.Runs (fun x => x = qm) (_root_.Link.Calls.Step c) es_post q' := by
        simpa only [hmc, Bool.false_or, hdu, Bool.false_eq_true, ↓reduceIte, hcache_q1, eq_true hne_inc] using hrun_post
      refine ⟨qm, (LinkStep.send6_iff.mpr ⟨m, { clock_le := by rw [hq1_clk], ethernet := hbare, ipv6_on := hq1_en, hop_eq := hhop_list, reach_fresh := hfresh, src_eq := hr_src, untagged := hr_tag, encodes := hipv6_enc, missed := hm_at, next := ?_ }⟩), hrun_post'⟩
      simp only [hmc, Bool.false_or, hdu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨en, m', hcache_q1, hne_inc, hlink, hrdst, ?_⟩
      dsimp only [qm, qt, ns]; rw [hq1_at]
    | false =>
      let qt2 : _root_.Link.Calls.State :=
        { qt with nd := { qt.nd with dest := qt.nd.dest.sent (_root_.Link.Nd.ip6At f.bytes 24) hop } }
      let ns := _root_.Link.Nd.Host.nudStep (some en) (.send en.isRouter)
      let qm : _root_.Link.Calls.State := { qt2 with nd := (qt2.nd.setEntry t hop ns.1 false).act hop ns.2 }
      have hrun_post' : Machines.Rfc.Runs (fun x => x = qm) (_root_.Link.Calls.Step c) es_post q' := by
        simpa only [hmc, Bool.false_or, hdu, Bool.false_eq_true, ↓reduceIte, hcache_q1, eq_true hne_inc] using hrun_post
      refine ⟨qm, (LinkStep.send6_iff.mpr ⟨m, { clock_le := by rw [hq1_clk], ethernet := hbare, ipv6_on := hq1_en, hop_eq := hhop_list, reach_fresh := hfresh, src_eq := hr_src, untagged := hr_tag, encodes := hipv6_enc, missed := hm_at, next := ?_ }⟩), hrun_post'⟩
      simp only [hmc, Bool.false_or, hdu, Bool.false_eq_true, ↓reduceIte]
      refine ⟨en, m', hcache_q1, hne_inc, hlink, hrdst, ?_⟩
      dsimp only [qm, qt2, qt, ns]; rw [hq1_at]

/-- When `header` lets a packet to an IPv6 hop go, the hop is an address, and a STALE or REACHABLE row it has may
become active. -/
theorem header_v6_room {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {rq : fictionet_interface_packets.Frame U32} {a : Std.Array U8 16#usize}
    (hhop : rq.next_hop = .V6 a) {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (hhdr : LinkEffect.headerAnswer Mem s rq = ok (.Now hd)) :
    core.num.U128.from_be_bytes a ≠ 0#u128 ∧
      ∀ nb ∈ s.nd.cache.val, nb.address = core.num.U128.from_be_bytes a →
        (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) →
        activeCount s.nd.cache.val + 1 < 8 ∧ core.num.U128.from_be_bytes a ≠ 1#u128 := by
  obtain ⟨o, header_v6_post⟩ := LinkLayerNdWire.header_v6_spec inv rq a hhop
  have ho := header_v6_post.run
  have hnow := header_v6_post.now
  change LinkEffect.headerAnswer Mem s rq = ok o at ho
  rw [hhdr, ok.injEq] at ho; subst ho
  obtain ⟨-, -, haddr_nz, hne1, -, hnot_stale_fill⟩ := hnow _ rfl
  let addr := core.num.U128.from_be_bytes a
  have ha16 : a.val.length = 16 := a.property
  refine ⟨haddr_nz, ?_⟩
  intro nb hnb_mem hnb_addr hnb_stale
  refine ⟨?_, hne1⟩
  by_cases hff : a.val[0]'(by omega) = 255#u8
  · exfalso
    have hm := (LinkLayerNdWire.isMulticast_from_be_bytes a).mpr hff
    rw [isMulticast_ip6Of, decide_eq_true_eq] at hm
    have hnm := inv.cache_nonmcast nb hnb_mem (hnb_addr ▸ haddr_nz)
    rw [hnb_addr] at hnm; exact hnm hm
  · obtain ⟨b, hb, hb_iff⟩ := LinkLayerNdWire.stale_would_fill_active_spec s a
    rw [hnot_stale_fill, ok.injEq] at hb; subst hb
    by_contra hge
    have hnot_failed : nb.failed = false := by
      cases hfl : nb.failed with
      | false => rfl
      | true =>
        have hinc := (inv.cache_failed nb hnb_mem (hnb_addr ▸ haddr_nz) hfl).1
        rcases hnb_stale with hs | hs <;> rw [hinc] at hs <;> cases hs
    have hge8 : LinkLayerNdWire.liveActiveCount s.nd.cache.val + 1 ≥ 8 := by
      have hlive_eq : LinkLayerNdWire.liveActiveCount s.nd.cache.val = activeCount s.nd.cache.val := by
        unfold LinkLayerNdWire.liveActiveCount activeCount LinkLayerNdWire.isActiveNb
        apply List.countP_congr
        intro x _; cases x.failed <;> rfl
      omega
    have hen : nd.Nd.entry Mem s.nd addr = ok (some nb.entry) := by
      obtain ⟨oe, hoe, -, hnone_e⟩ := LinkLayerNdWire.nd_entry_spec s.nd addr
      cases oe with
      | none =>
        exfalso
        have hall := (hnone_e rfl).resolve_left haddr_nz
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
        have h8 : s.nd.cache.val.length = 8 := s.nd.cache.property
        rcases hall with hall_none | ⟨i, hi, nb', hnb'_get, hnb'_addr, hnb'_fl⟩
        · exact hall_none j (by omega) _ (List.getElem?_eq_getElem hj) hnb_addr
        · by_cases hij : i = j
          · subst hij
            rw [List.getElem?_eq_getElem hj] at hnb'_get; cases hnb'_get
            rw [hnot_failed] at hnb'_fl; cases hnb'_fl
          · exact inv.cache_nodup i j hi (by omega) hij nb' _ hnb'_get (List.getElem?_eq_getElem hj)
              (hnb'_addr ▸ haddr_nz) (hnb_addr ▸ haddr_nz) (hnb'_addr.trans hnb_addr.symm)
      | some en =>
        obtain ⟨oe', hoe', hsome_e, -⟩ := LinkLayerNdWire.nd_entry_spec s.nd addr
        rw [hoe, ok.injEq] at hoe'; subst hoe'
        obtain ⟨-, i, hi, nb', hnb'_get, hnb'_addr, hnb'_en, -⟩ := hsome_e en rfl
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb_mem
        have h8 : s.nd.cache.val.length = 8 := s.nd.cache.property
        by_cases hij : i = j
        · subst hij
          rw [List.getElem?_eq_getElem hj] at hnb'_get; cases hnb'_get
          rw [hnb'_en]; exact hoe
        · exfalso
          exact inv.cache_nodup i j hi (by omega) hij nb' _ hnb'_get (List.getElem?_eq_getElem hj)
            (hnb'_addr ▸ haddr_nz) (hnb_addr ▸ haddr_nz) (hnb'_addr.trans hnb_addr.symm)
    have htrue := hb_iff.mpr ⟨hff, ⟨nb.entry, hen, hnb_stale⟩, hge8⟩
    cases htrue

/-- What `wrap_v6_full` gives about `s1`, `out'`, `es`, `q1`. -/
structure WrapV6FullPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize) (now : U64) (out : Slice U8) (s1 : ArrayLink) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (es : List _root_.Link.Calls.Ev) (q1 : _root_.Link.Calls.State) : Prop where
  run : linkLayer.wrap s now rq out = ok (s1, out')
  len_eq : out'.length = out.length
  drop_eq : out'.val.drop 14 = out.val.drop 14
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q1
  below_nil : es.flatMap (_root_.Link.Calls.rfc c).below = []
  above_eq : es.flatMap (_root_.Link.Calls.rfc c).above =
      [.send ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩]
  up_nil : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down_eq : es.flatMap (_root_.Link.Calls.rfc c).down =
      [.frame ((Machines.Calls.pad 60 out'.val).map _root_.Link.ofWire)]
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))))
  clock_eq : q1.arp.clock = max s.now.val (min now.val (U64.max - 1))
  inv : StateInv c s1 q1
  quiet : now.val ≤ s.now.val → LinkLayerNdCore.RowsQuiet s → LinkLayerNdCore.RowsQuiet s1
  clean : (CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s1 q1 (max s.now.val (min now.val (U64.max - 1))))
  clean_next : Quiet c s q → CleanAt c s q (max s.now.val (min now.val (U64.max - 1)) + 1) →
    CleanAt c s1 q1 (max s.now.val (min now.val (U64.max - 1)) + 1)

/-- Complete IPv6 `wrap` bridge wiring `LinkLayerNdWire.header_v6_spec` +
`LinkLayerNdCore.wrapping6_spec` + `LinkLayerNdWire.wrap_v6_eth_spec` + `CleanAt` preservation. -/
theorem wrap_v6_full {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hhdr : LinkEffect.headerAnswer Mem s rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (hout_ge : hd.len.val ≤ out.length) (hout_eq : out.length - hd.len.val = rq.bytes.val) :
    ∃ s1 out' es q1, WrapV6FullPost c s q rq a now out s1 out' es q1 := by
  obtain ⟨o, header_v6_post⟩ := LinkLayerNdWire.header_v6_spec inv rq a hhop
  have ho := header_v6_post.run
  have hnow := header_v6_post.now
  change LinkEffect.headerAnswer Mem s rq = ok o at ho
  rw [hhdr, ok.injEq] at ho; subst ho
  obtain ⟨rfl, -, -, -, ⟨toMac, hdst⟩, -⟩ := hnow _ rfl
  let addr := core.num.U128.from_be_bytes a
  obtain ⟨haddr_nz, hstale_active⟩ := header_v6_room inv hhop hhdr
  obtain ⟨s1, es_pre, q1, m, es_post, q', hwrap6, hrun_pre, hsil_pre, hq1_clk, hq1_en, hq1_pre,
      hm_at, quietAfter, hrun_post, hsil_post, inv'⟩ :=
    LinkLayerNdCore.wrapping6_spec inv now addr out haddr_nz hstale_active
  have hs1_addr : s1.address = s.address := by
    have h1 : macOf s1.address = macOf s.address := inv'.station_mac.symm.trans inv.station_mac
    have hval : s1.address.val = s.address.val := by
      apply List.ext_getElem (by rw [s1.address.property, s.address.property])
      intro i hi1 hi2
      have hi6 : i < 6 := by rw [s1.address.property] at hi1; exact hi1
      have hv := congrArg (fun v : _root_.Link.Eth.Mac => v[i]'hi6) h1
      simp only [macOf, Vector.getElem_ofFn, List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hv
      apply UScalar.eq_of_val_eq
      have hnat := congrArg UInt8.toNat hv
      simp only [_root_.Link.ofWire] at hnat
      exact hnat
    exact (Std.Array.eq_iff s1.address s.address).mpr hval
  have hhdr_raw : LinkEffect.headerAnswer Mem s rq = ok (.Now _) := hhdr
  obtain ⟨out', r, hwrap_ok, hout'_len, hdrop14, hhop_list, hr_src, hr_tag, hipv6_enc, hunic_eth⟩ :=
    wrap_v6_extract_eth inv rq a hhop _ hhdr_raw now out hout_ge hout_eq hwrap6 hs1_addr hq1_clk hq1_en
      hq1_pre hm_at
  let t := max s.now.val (min now.val (U64.max - 1))
  let hop := ip6Of addr
  have hpad_eq : (Machines.Calls.pad 60 out'.val).map _root_.Link.ofWire =
      (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
    rw [pad_map_ofWire, show out'.val.length = out.length from hout'_len]
  let ev_send := _root_.Link.Calls.Ev.send6 t
    ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
    hop r ((Machines.Calls.pad 60 out'.val).map _root_.Link.ofWire)
  have hbuild : ∃ q_mid,
      _root_.Link.Calls.Step c q1 ev_send q_mid ∧
      Machines.Rfc.Runs (fun x => x = q_mid) (_root_.Link.Calls.Step c) es_post q' :=
    wrap_v6_step_join hq1_clk hq1_en inv.bareIp_false hq1_pre.2.2.2 hhop_list hr_src hr_tag
      (by rw [hpad_eq]; exact hipv6_enc) hm_at hunic_eth hrun_post
  obtain ⟨q_mid, hstep_send, hrun_post'⟩ := hbuild
  let es := es_pre ++ [ev_send] ++ es_post
  have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' :=
    runs_append (runs_append hrun_pre (runs_single hstep_send)) hrun_post'
  have hsil_flat : ∀ (xs : List _root_.Link.Calls.Ev), (∀ e ∈ xs, LinkLayerNdCore.SilentAt c t e) →
      xs.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      xs.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      xs.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      xs.flatMap (_root_.Link.Calls.rfc c).down = [] := fun xs hxs =>
    ⟨List.flatMap_eq_nil_iff.mpr (fun e he => (hxs e he).below_nil),
     List.flatMap_eq_nil_iff.mpr (fun e he => (hxs e he).above_nil),
     List.flatMap_eq_nil_iff.mpr (fun e he => (hxs e he).up_nil),
     List.flatMap_eq_nil_iff.mpr (fun e he => (hxs e he).down_nil)⟩
  obtain ⟨hb_pre, ha_pre, hu_pre, hd_pre⟩ := hsil_flat es_pre hsil_pre
  obtain ⟨hb_post, ha_post, hu_post, hd_post⟩ := hsil_flat es_post hsil_post
  have hs1_now : s1.now.val = t := by
    have hclk_post : ∀ (qa qb : _root_.Link.Calls.State) (xs : List _root_.Link.Calls.Ev),
        Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) xs qb →
        (∀ e ∈ xs, LinkLayerNdCore.SilentAt c t e) → qa.arp.clock = t → qb.arp.clock = t := by
      intro qa qb xs hr hxs hca
      induction hr with
      | nil h => subst h; exact hca
      | snoc _ hst ih =>
        have hprev := ih (fun e he => hxs e (List.mem_append_left _ he))
        have hc := step_clock hst
        rcases (hxs _ (List.mem_append_right _ (List.mem_singleton_self _))).time_eq with hnone | hsome
        · rw [hnone] at hc; exact hc.trans hprev
        · rw [hsome] at hc; exact hc.2
    have hq'_clk := hclk_post q_mid q' es_post hrun_post' hsil_post (step_clock hstep_send).2
    rw [← inv'.clock_eq, hq'_clk]
  have clean : CleanAt c s q t → CleanAt c s1 q' t := by
    intro hcl
    obtain ⟨hnm1, hnod1, hnd1, hm1⟩ := silentAt_runs_preserves_not_overdue hrun_pre hsil_pre
      hcl.1 hcl.2.1 (own_nodup_of_stateInv inv) (owedNsMatchesCache_of_stateInv inv)
    obtain ⟨hnm2, hnod2, hnd2, hm2⟩ := send6_preserves_not_overdue hstep_send hnm1 hnod1 hnd1 hm1
    obtain ⟨hnm3, hnod3, -, -⟩ := silentAt_runs_preserves_not_overdue hrun_post' hsil_post hnm2 hnod2 hnd2 hm2
    exact cleanAt_of_not_overdue inv' (le_of_eq hs1_now) hnm3 hnod3
  have clean_next : Quiet c s q → CleanAt c s q (t + 1) → CleanAt c s1 q' (t + 1) := by
    rintro quiet ⟨onTime, notLate, live, owed, agree⟩
    have notLateNow : ¬ q.nd.Overdue c t := fun late =>
      notLate (LinkLayerProgress.overdue_mono late (Nat.le_succ t)
        (no_deferral_of_quiet inv quiet onTime (le_max_left _ _) late))
    refine cleanAt_of_not_overdue inv' (hs1_now.le.trans (Nat.le_succ t))
      (clean ⟨onTime, notLateNow, live, owed, agree⟩).1 (fun late => notLate ?_)
    have slack : 1 ≤ c.timerSlack := by rw [inv.timerSlack_eq]; decide
    have kind : LinkLayerProgress.NsKind q.nd := fun a act member => by
      obtain ⟨en, held, ⟨rfl, reach⟩ | ⟨rfl, reach⟩⟩ := owedNsMatchesCache_of_stateInv inv a act member
      · exact Or.inl ⟨rfl, by simp [held, reach]⟩
      · exact Or.inr ⟨rfl, by simp [held, reach]⟩
    have distinct : LinkLayerProgress.OwnNodup q.nd := own_nodup_of_stateInv inv
    have kind1 := LinkLayerProgress.runs_keep_nsKind hrun_pre kind
    have distinct1 := LinkLayerProgress.runs_keep_ownNodup hrun_pre distinct
    have sent := LinkLayerProgress.silent_runs_next hrun_post' hsil_post slack
      (LinkLayerProgress.step_nsKind hstep_send kind1)
      (LinkLayerProgress.step_ownNodup hstep_send distinct1) late
    obtain ⟨back, stays⟩ := LinkLayerProgress.send6_step_next hstep_send kind1 distinct1
    exact LinkLayerProgress.silent_runs_next hrun_pre hsil_pre slack kind distinct
      (LinkLayerProgress.overdue_next_back back stays slack sent)
  refine ⟨s1, out', es, q', { run := hwrap_ok,
                              len_eq := hout'_len,
                              drop_eq := hdrop14,
                              runs := hrun_all,
                              below_nil := ?_,
                              above_eq := ?_,
                              up_nil := ?_,
                              down_eq := ?_,
                              time_ok := ?_,
                              clock_eq := by rw [inv'.clock_eq, hs1_now],
                              inv := inv',
                              quiet := quietAfter,
                              clean := clean,
                              clean_next := clean_next }⟩
  · dsimp only [es]; rw [List.flatMap_append, List.flatMap_append, hb_pre, hb_post]
    simp [ev_send, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  · dsimp only [es]; rw [List.flatMap_append, List.flatMap_append, ha_pre, ha_post]
    simp [ev_send, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  · dsimp only [es]; rw [List.flatMap_append, List.flatMap_append, hu_pre, hu_post]
    simp [ev_send, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  · dsimp only [es]; rw [List.flatMap_append, List.flatMap_append, hd_pre, hd_post]
    simp [ev_send, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  · intro e he
    simp only [es, List.mem_append, List.mem_singleton] at he
    rcases he with (h1 | rfl) | h2
    · exact (hsil_pre e h1).time_eq
    · exact Or.inr rfl
    · exact (hsil_post e h2).time_eq

private theorem timers_due_max_of_next_due_max {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q' : _root_.Link.Calls.State} {now : U64}
    (inv' : StateInv c s' q')
    (ht : discovery.Link.timers Mem s now = ok s')
    (hd : discovery.Link.next_due Mem s' = ok core.num.U64.MAX) :
    s'.due = core.num.U64.MAX := by
  obtain ⟨hsol_max, hno_tent, hall_stale, hno_rtr⟩ :=
    (LinkLayerNdCore.next_due_eq_max_iff inv' hd).mp rfl
  obtain ⟨_, _, r2, d, -, -, -, next, hs'⟩ := LinkEffect.timers_steps Mem ht
  have hnd_eq : (LinkEffect.linkOfRow r2).nd = s'.nd := by rw [hs']
  have hdue_eq : s'.due = d := by rw [hs']
  have hown_le : (LinkEffect.linkOfRow r2).nd.own_len.val ≤ 4 := by rw [hnd_eq]; exact inv'.own_len_le
  obtain ⟨d', hd', -, hwit⟩ := LinkLayerNdCore.next_due_spec _ hown_le
  rw [next, ok.injEq] at hd'; subst hd'
  rw [hdue_eq]
  rcases hwit with h1 | ⟨i, hi, o, ho, htent, -⟩ | ⟨n, hn, hnz, hdl | ⟨hwn, -⟩⟩ | ⟨r, hr, hnz, -⟩
  · rw [h1, hnd_eq]; exact hsol_max
  · rw [hnd_eq] at hi ho; exact absurd htent (hno_tent i hi o ho)
  · rw [hnd_eq] at hn
    obtain ⟨hrc, -⟩ := hall_stale n hn hnz
    have hcf := inv'.cache_fields n hn hnz
    have hnf : n.failed = false := by
      cases hfl : n.failed with
      | false => rfl
      | true =>
        have hinc := (inv'.cache_failed n hn hnz hfl).1
        rw [hinc] at hrc; cases hrc
    have hdl_val : n.deadline.val = U64.max := by
      rw [hcf.deadline_eq hnf]; simp [cacheDeadline, hrc]
    rw [hdl]; exact UScalar.eq_of_val_eq (by rw [hdl_val, u64_max_val])
  · rw [hnd_eq] at hn
    exact absurd (hall_stale n hn hnz).2 hwn
  · rw [hnd_eq] at hr; exact absurd (hno_rtr r hr) hnz

theorem prune_owed_due_max_of_next_due_max {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s')
    (hge : s'.due.val ≤ s'.now.val)
    (hd : discovery.Link.next_due Mem s' = ok core.num.U64.MAX) :
    s'.due = core.num.U64.MAX := by
  rw [LinkEffect.prune_owed_eq] at hpr
  obtain ⟨s1, q1, hs1_exec, hnow1, inv1, htm_or_lt⟩ : ∃ s1 q1,
      (if s.now >= s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧ StateInv c s1 q1 ∧
      (discovery.Link.timers Mem s s.now = ok s1 ∨ s1.now.val < s1.due.val) := by
    by_cases hgd : s.now >= s.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hgd)]
      obtain ⟨s1, _, q1, timers_post⟩ := LinkLayerNdCore.timers_spec inv hgd
      have htm := timers_post.run
      have hnow1 := timers_post.now_eq
      have inv1 := timers_post.inv
      exact ⟨s1, q1, htm, hnow1, inv1, Or.inl htm⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hgd)]
      have hlt : s.now.val < s.due.val := by have : ¬ (s.due.val ≤ s.now.val) := fun h => hgd h; omega
      exact ⟨s, q, rfl, rfl, inv, Or.inr hlt⟩
  rw [hs1_exec, Std.bind_ok] at hpr
  obtain ⟨s2, _, q2, expire_anycast_owed_post⟩ := LinkLayerNdCore.expire_anycast_owed_spec inv1
  have hexp := expire_anycast_owed_post.run
  have hs2_eq := expire_anycast_owed_post.frame
  have inv2 := expire_anycast_owed_post.inv
  rw [← hnow1, hexp] at hpr
  rw [ok.injEq] at hpr
  subst hpr
  obtain ⟨hsol_max, hno_tent, hall_stale, hno_rtr⟩ :=
    (LinkLayerNdCore.next_due_eq_max_iff inv2 hd).mp rfl
  have hs'_nd1 : s2.nd = s1.nd := by rw [hs2_eq]
  have hs'_due1 : s2.due = s1.due := by rw [hs2_eq]
  have hs'_now1 : s2.now = s1.now := by rw [hs2_eq]
  rcases htm_or_lt with htm | hlt
  · obtain ⟨d1, hd1, -, -⟩ := LinkLayerNdCore.next_due_spec s1 inv1.own_len_le
    have hd1_max : d1 = core.num.U64.MAX :=
      (LinkLayerNdCore.next_due_eq_max_iff inv1 hd1).mpr
        ⟨hs'_nd1 ▸ hsol_max, hs'_nd1 ▸ hno_tent, hs'_nd1 ▸ hall_stale, hs'_nd1 ▸ hno_rtr⟩
    rw [hs'_due1]
    exact timers_due_max_of_next_due_max inv1 htm (hd1_max ▸ hd1)
  · rw [hs'_due1, hs'_now1] at hge; omega

end LinkLayerTop
