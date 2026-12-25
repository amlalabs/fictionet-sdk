import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.NoHangs.SilentArp
import RfcFormLinkCalls.Routers
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Results
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Query.Routers
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Top.Deps.Macros
import LinkLayer.Lemmas.WakeProgress.HeldQuiet
import LinkLayer.Top.Deps.SilentAtRuns
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `TopDeps`, `finish_topRel`, `prepare_eq_at_now`, `pull_ne_taken`, `pull_owed_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore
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

/-! ## Section 3: Modular `TopDeps` bundle (remaining bridge & wake-progress interfaces) -/

/-- Remaining sibling-module theorems (`LinkLayerWakeProgress` and `LinkLayerNdBridge`) required
to instantiate `MeetsRfc` on `ArrayLink`. All 13 already-built fields from `LinkLayerProgress`,
`LinkLayerNdWire`, and `LinkLayerNdCore` (including IPv6 `wrap` via `wrap_v6_full`) are
discharged directly in this module, and all `SolicitAtInv` preservation for the 6 ND bridge
operations is proved directly in this module. -/
structure TopDeps (c : _root_.Link.Calls.Config) : Type where
  -- 1. From `LinkLayerWakeProgress` (rank + wake progress + quiet non-overdue)
  rank : ArrayLink → Nat
  rank_advance_le : ∀ (s : ArrayLink) (now' : U64),
    s.now.val ≤ now'.val → rank { s with now := now' } ≤ rank s
  rank_next_due_le : ∀ {s : ArrayLink} {d : U64},
    s.nd.own_len.val ≤ 4 → discovery.Link.next_due Mem s = ok d → rank { s with due := d } ≤ rank s
  rank_request_header_none_le : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State} {s' : ArrayLink},
    StateInv c s q → fictionet_layer_link.Link.request_header Mem s = ok (none, s') →
    rank s' ≤ rank s
  prepare_none_not_overdue : ∀ {s s' : ArrayLink} {q q' : _root_.Link.Calls.State} (now : U64),
    StateInv c s q →
    ResolutionCapacity s →
    StateInv c s' q' →
    linkLayer.prepare s now = ok (none, s') →
    NsLate s' q' →
    CleanAt c s' q' s'.now.val →
    CleanAt c s' q' (s'.now.val + 1)
  /-- After `prepare`'s settle, the timers with no frame are quiet. -/
  prepare_settled : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State} {now : U64}
    {s1 s2 s3 : ArrayLink},
    StateInv c s q → ResolutionCapacity s → LinkEffect.PrepareSettle Mem s now s1 s2 s3 →
    LinkLayerWakeProgress.SettledQuiet s3
  /-- After `prepare`'s settle, a wanted solicitation has an address to go
  from or is not ready yet. -/
  prepare_ns_ready : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State} {now : U64}
    {s1 s2 s3 : ArrayLink},
    StateInv c s q → ResolutionCapacity s → LinkEffect.PrepareSettle Mem s now s1 s2 s3 →
    ∀ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 → n.want_ns ≠ .Nothing →
      (∃ asrc, nd.Nd.assigned_source Mem s3.nd = ok asrc ∧ asrc ≠ 0#u128) ∨
      s3.now.val < whenReady n.ns_spaced_from s3.nd.retrans_ms.val
  wake_step_progress : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State} (now : U64)
    (s' s'' : ArrayLink) (w : U64),
    StateInv c s q → SolicitAtInv s →
    linkLayer.prepare s now = ok (none, s') →
    linkTakes.pull s' now = ok (.Nothing, s'') →
    linkLayer.wake s' = ok w → w.val ≠ U64.max → max s.now.val (min now.val (U64.max - 1)) < U64.max / 2 →
    max s.now.val (min now.val (U64.max - 1)) < w.val ∧
      ∃ o'' s3, linkLayer.prepare s' w = ok (o'', s3) ∧
        (o''.isSome = true ∨ (∃ x s4, linkTakes.pull s3 w = ok (.Up x, s4)) ∨
          (∃ w'' s4, linkLayer.wake s3 = ok w'' ∧ w''.val = U64.max ∧
            linkTakes.pull s3 w = ok (.Nothing, s4)) ∨
          rank s3 < rank s')
  -- 2. From `LinkLayerNdBridge` (6 pure `StateInv` + `CleanAt` specs)
  request_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∀ (rq : fictionet_interface_packets.AddressRequest),
    ∃ s' es q', LinkLayerNdBridge.RequestTopSpecPost c s q rq s' es q'
  confirm6_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∀ (cf : fictionet_interface_packets.Confirm),
    ∃ s' es q', LinkLayerNdBridge.Confirm6TopSpecPost c s q cf s' es q'
  timers_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    s.due.val ≤ s.now.val →
    ∃ s' es q',
      discovery.Link.timers Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      rank s' ≤ rank s
  prune_owed_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∃ s' es q',
      discovery.Link.prune_owed Mem s s.now = ok s' ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      es.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
      es.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
      (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
        (_root_.Link.Calls.rfc c).time e = some s.now.val) ∧
      StateInv c s' q' ∧
      (CleanAt c s q s.now.val → CleanAt c s' q' s.now.val) ∧
      s'.now = s.now ∧ s'.addresses_len = s.addresses_len ∧
      s'.neighbours = s.neighbours ∧ s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      rank s' ≤ rank s ∧
      -- Post-prune invariants on surviving `owed` entries:
      (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        (∀ t0 : U64, out.anycast_at = .At t0 →
          s'.now.val ≤ t0.val + 1000 ∨ LinkEffect.deferredBefore s' s'.now = true) ∧
        (_root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
          ∀ en mac, q'.nd.cache (ip6Of out.destination) = some en →
            en.reach ≠ .incomplete → en.linkAddr = some mac → macOf out.to = mac))
  resolve6_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → ∀ (addr : U128),
    ∃ s' es q', LinkLayerNdBridge.Resolve6TopSpecPost c s q addr s' es q'
  arrive_dispatch_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∀ (now : U64) (below : fictionet_interface_frames.Wire (Slice U8)),
    below.bytes.length ≤ s.receive_limit.val →
    ∃ a s' es q', LinkLayerNdBridge.ArriveDispatchTopSpecPost c s q now below a s' es q'

/-! ## Section 4: Proofs of all 8 `MeetsRfc` fields from `TopDeps` -/

/-- `prepare s now` equals `prepare s s.now` whenever `now ≤ s.now`. -/
theorem prepare_eq_at_now (s : ArrayLink) (now : U64) (hle : min now.val (U64.max - 1) ≤ s.now.val) :
    linkLayer.prepare s now = linkLayer.prepare s s.now := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s s.now
  apply LinkEffect.prepare_advance_congr
  rw [advance_spec, advance_spec]
  have h1 : ¬ (callNow now > s.now) := not_callNow_gt hle
  have h2 : ¬ (callNow s.now > s.now) := not_callNow_gt (Nat.min_le_left _ _)
  simp only [h1, h2, ↓reduceIte]

/-- `linkTakes.pull` never returns `Pulled.Taken`. -/
theorem pull_ne_taken (s : ArrayLink) (now : U64) (s' : ArrayLink) :
    linkTakes.pull s now ≠ ok (.Taken, s') := by
  intro run
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at run
  by_cases quiet : LinkEffect.Quiet s now
  · rw [LinkEffect.pull_quiet Mem quiet, ok.injEq, Prod.mk.injEq] at run
    cases run.1
  · rw [LinkEffect.pull_busy Mem quiet] at run
    cases (LinkEffect.pull_owed_effect Mem _ _ _ _).mp run

private theorem pull_scan_arp {c : _root_.Link.Calls.Config}
    {swept : ArrayLink} {sweptState : _root_.Link.Calls.State} {now1 : U64}
    (sweptInv : StateInv c swept sweptState) (sweptSolicit : SolicitAtInv swept)
    (sweptClock : swept.now = now1) :
  ∃ s2 arpEvents q2,
    (if now1 ≥ swept.arp_due then Link.fail_due_arp Mem swept now1 else ok swept) = ok s2 ∧
    Machines.Rfc.Runs (fun x => x = sweptState) (_root_.Link.Calls.Step c) arpEvents q2 ∧
    (∀ e ∈ arpEvents, LinkSilentAt c now1.val e) ∧
    StateInv c s2 q2 ∧ SolicitAtInv s2 ∧ s2.now = now1 ∧
    (CleanAt c swept sweptState now1.val → CleanAt c s2 q2 now1.val) ∧
    (s2.owed_up_len = 0#usize → s2 = swept) := by
  by_cases due : now1 ≥ swept.arp_due
  · obtain ⟨scanned, _, read, trace⟩ := fail_due_arp_read swept now1
      sweptInv.owed_up_start_lt sweptInv.owed_up_len_le
    obtain ⟨events, next, arp_failure_scan_runs_post⟩ :=
      arp_failure_scan_runs trace sweptInv sweptClock
    have run := arp_failure_scan_runs_post.runs
    have silent := arp_failure_scan_runs_post.silent
    have valid := arp_failure_scan_runs_post.inv
    have frame := arp_failure_scan_runs_post.frame
    have stable := arp_failure_scan_runs_post.nd_stable
    have clock : scanned.now = now1 := by rw [frame]; exact sweptClock
    have solicit : SolicitAtInv scanned := by rw [frame]; exact sweptSolicit
    refine ⟨scanned, events, next, by rw [ite_eq_left due]; exact read,
      run, silent, valid, solicit, clock, ?_, ?_⟩
    · intro clean
      have nd := stable clean.1 clean.2.1
      exact cleanAt_of_not_overdue valid (le_of_eq (congrArg UScalar.val clock))
        (by rw [nd]; exact clean.1) (by rw [nd]; exact clean.2.1)
    · intro empty
      apply (LinkLayerWakeProgress.arp_scan_keeps_upper_queue trace).2.2
      rw [empty]
      rfl
  · exact ⟨swept, [], sweptState, by rw [ite_eq_right due], .nil rfl, by simp, sweptInv,
      sweptSolicit, sweptClock, id, fun _ => rfl⟩

/-- What `pull_owed_spec` gives about `p`, `s'`, `es`, `q'`. -/
structure PullOwedSpecPost (c : _root_.Link.Calls.Config) (deps : TopDeps c) (s : ArrayLink) (q : _root_.Link.Calls.State) (now : U64) (p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Aeneas.Std.Slice Aeneas.Std.U8))) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.pull_owed Mem s now = ok (p, s')
  cases : (p = .Nothing ∨ ∃ x, p = .Up x)
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_nil : es.flatMap (_root_.Link.Calls.rfc c).below = []
  above_nil : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up_out : es.flatMap (_root_.Link.Calls.rfc c).up = (match p with | .Up x => [readToIp x] | _ => [])
  down_nil : es.flatMap (_root_.Link.Calls.rfc c).down = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some (max s.now.val (min now.val (U64.max - 1))))
  inv : StateInv c s' q'
  solicit_at : SolicitAtInv s'
  now_eq : s'.now.val = max s.now.val (min now.val (U64.max - 1))
  clean : (CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s' q' (max s.now.val (min now.val (U64.max - 1))))
  rank_le : (p = .Nothing → deps.rank s' ≤ deps.rank s)

  arp_table_sublist : q'.arp.table.Sublist q.arp.table
  arp_pairs : ∀ entry, ArpEntryHasRow { s with now := s'.now } entry → ArpEntryHasRow s' entry
  arp_requests : ArpRequestsRecorded s q → ArpRequestsRecorded s' q'

/-- `pull_owed` executes cleanly, pops `owed_up` when non-empty (emitting `Step.up`), and preserves
`StateInv`, `SolicitAtInv`, and `CleanAt`. -/
theorem pull_owed_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (hsol : SolicitAtInv s) (now : U64) :
    ∃ p s' es q', PullOwedSpecPost c deps s q now p s' es q' := by
  let now1 : U64 := if callNow now > s.now then callNow now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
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
  obtain ⟨swept, tickEvents, sweptState, htm, tickRun, tickBelow, tickAbove, tickUp, tickDown, tickTime, sweptInv, sweptSolicit, sweptClean, sweptClock, sweptRank⟩ :
      ∃ swept tickEvents sweptState,
        (if s1.now >= s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok swept ∧
        Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) tickEvents sweptState ∧
        tickEvents.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        tickEvents.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        tickEvents.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        tickEvents.flatMap (_root_.Link.Calls.rfc c).down = [] ∧
        (∀ e ∈ tickEvents, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some now1.val) ∧
        StateInv c swept sweptState ∧ SolicitAtInv swept ∧
        (CleanAt c s1 q1 now1.val → CleanAt c swept sweptState now1.val) ∧
        swept.now = now1 ∧
        deps.rank swept ≤ deps.rank s1 := by
    by_cases hge : s1.now >= s1.due
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hge)]
      obtain ⟨swept, tickEvents, sweptState, htm, tickRun, tickBelow, tickAbove, tickUp, tickDown, tickTime, sweptInv, hcl2,
        hs2n, -, -, -, -, -, hrk2⟩ := deps.timers_spec inv1 hge
      exact ⟨swept, tickEvents, sweptState, htm, tickRun, tickBelow, tickAbove, tickUp, tickDown, tickTime, sweptInv,
        (timers_now_solicit htm).2 hsol1, hcl2, hs2n, hrk2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, [], q1, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv1, hsol1, id, rfl, le_refl _⟩
  obtain ⟨s2, arpEvents, q2, scanRead, scanRun, quiet, inv2, hsol2, hs2_now, scanClean, unchanged⟩ :=
    pull_scan_arp sweptInv sweptSolicit sweptClock
  let es2 := tickEvents ++ arpEvents
  have hrun2 := runs_append tickRun scanRun
  have hb2 : es2.flatMap (_root_.Link.Calls.rfc c).below = [] := by
    rw [List.flatMap_append, tickBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).below_nil), List.nil_append]
  have ha2 : es2.flatMap (_root_.Link.Calls.rfc c).above = [] := by
    rw [List.flatMap_append, tickAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).above_nil), List.nil_append]
  have hu2 : es2.flatMap (_root_.Link.Calls.rfc c).up = [] := by
    rw [List.flatMap_append, tickUp, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).up_nil), List.nil_append]
  have hd2 : es2.flatMap (_root_.Link.Calls.rfc c).down = [] := by
    rw [List.flatMap_append, tickDown, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).down_nil), List.nil_append]
  have ht2 : ∀ e ∈ es2, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some now1.val := by
    intro e member
    rcases List.mem_append.mp member with ticked | scanned
    · exact tickTime e ticked
    · exact (quiet e scanned).time_eq
  have timersRows : swept.neighbours = s.neighbours := by
    split at htm
    · exact (timers_step_kept htm).unchanged.1
    · obtain rfl := Result.ok_injective htm
      rfl
  have keptNative :
      (∀ entry, ArpEntryHasRow swept entry → ArpEntryHasRow s2 entry) ∧
        (ArpRequestsRecorded swept q → ArpRequestsRecorded s2 q) := by
    split at scanRead
    · exact fail_due_arp_keeps_record scanRead
    · obtain rfl := Result.ok_injective scanRead
      exact ⟨fun _ => id, id⟩
  have keptRfc : q2.arp.table.Sublist q.arp.table ∧ q2.arp.asked = q.arp.asked := by
    have silent : ∀ event ∈ es2, LinkSilentAt c now1.val event := fun event member =>
      ⟨List.flatMap_eq_nil_iff.mp hb2 event member, List.flatMap_eq_nil_iff.mp ha2 event member,
        List.flatMap_eq_nil_iff.mp hu2 event member, List.flatMap_eq_nil_iff.mp hd2 event member,
        ht2 event member⟩
    obtain ⟨_, asked, table⟩ := LinkNoHangs.runs_arp_record hrun2 silent
    exact ⟨table, asked⟩
  have livePairs (entry : _root_.Link.Arp.Entry × Nat)
      (held : ArpEntryHasRow { s with now := s2.now } entry) : ArpEntryHasRow s2 entry :=
    keptNative.1 entry (by simpa only [ArpEntryHasRow, timersRows, sweptClock, hs2_now] using held)
  have requests (prior : ArpRequestsRecorded s q) : ArpRequestsRecorded s2 q2 := by
    have saved := keptNative.2 (prior.same (congrArg (·.val) timersRows))
    intro row member at_ asked
    rw [keptRfc.2]
    exact saved row member at_ asked
  have hclean2 := scanClean ∘ sweptClean
  have hrank_le (empty : s2.owed_up_len = 0#usize) : deps.rank s2 ≤ deps.rank s := by
    rw [unchanged empty]
    exact sweptRank.trans (deps.rank_advance_le s now1 hle)
  have passes : LinkEffect.Swept Mem s now swept s2 := ⟨htm, scanRead⟩
  by_cases h0 : s2.owed_up_len = 0#usize
  · refine ⟨.Nothing, s2, .tick now1.val :: es2, q2, { run := ?_,
                                                       cases := Or.inl rfl,
                                                       runs := runs_append hrun1 (show Machines.Rfc.Runs (fun x => x = q1) (_root_.Link.Calls.Step c) es2 q2 from hrun2),
                                                       below_nil := by simp only [List.flatMap_cons, hb2]; rfl,
                                                       above_nil := by simp only [List.flatMap_cons, ha2]; rfl,
                                                       up_out := by simp only [List.flatMap_cons, hu2]; rfl,
                                                       down_nil := by simp only [List.flatMap_cons, hd2]; rfl,
                                                       time_ok := ?_,
                                                       inv := inv2,
                                                       solicit_at := hsol2,
                                                       now_eq := by rw [hs2_now, hnow1_val],
                                                       clean := fun hcl => by rw [← hnow1_val]; exact hclean2 (hclean1 hcl),
                                                       rank_le := fun _ => hrank_le h0
                                                       arp_table_sublist := keptRfc.1
                                                       arp_pairs := livePairs
                                                       arp_requests := requests }⟩
    · exact LinkEffect.pull_owed_none Mem passes h0
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [hnow1_val] using ht2 e he'
  · have hpos : 0 < s2.owed_up_len.val := by
      have : s2.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
    have hst_lt : s2.owed_up_start.val < 32 := inv2.owed_up_start_lt
    have hcap_32 : (32#usize).val = 32 := rfl
    obtain ⟨item, hitem, hitem_v⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s2.owed_up.to_slice s2.owed_up_start
        (by simp [Slice.length, Array.val_to_slice, s2.owed_up.property]; scalar_tac))
    simp only [Array.val_to_slice] at hitem_v
    obtain ⟨nxt, hnxt, hnxt_v⟩ := after_spec s2.owed_up_start 32#usize
      (by omega) (by scalar_tac)
    obtain ⟨len1, hlen1, hlen1_v⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := s2.owed_up_len) (y := 1#usize) (by scalar_tac))
    have popLen : len1.val + 1 = s2.owed_up_len.val := by scalar_tac
    let s3 : ArrayLink := { s2 with owed_up_start := nxt, owed_up_len := len1 }
    have hring_pop :
        ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 32 =
          item :: ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32 := by
      have hl_eq : s2.owed_up_len.val = len1.val + 1 := by scalar_tac
      have hst_mod : s2.owed_up_start.val % 32 = s2.owed_up_start.val := Nat.mod_eq_of_lt hst_lt
      have hnxt_eq : nxt.val = (s2.owed_up_start.val + 1) % 32 := by rw [hnxt_v, hcap_32]
      rw [hl_eq, ringElems_pop s2.owed_up.val s2.owed_up_start.val len1.val 32 (by omega)]
      simp only [s3, hnxt_eq, hst_mod]
      congr 1
      rw [LinkStationSend.getD_eq _ _ _ (by rw [s2.owed_up.property]; exact hst_lt)]
      exact hitem_v.symm
    have hq2_up : q2.nd.owedUp = readOwedUp item ::
        (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp := by
      rw [inv2.owed_up_eq, hring_pop, List.map_cons]
    let q3 : _root_.Link.Calls.State :=
      { q2 with nd := { q2.nd with owedUp :=
          (ringElems s3.owed_up.val s3.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp } }
    have inv3 : StateInv c s3 q3 :=
      (LinkStateFrame.inv_frame inv2 [.owedUpStart, .owedUpLen] [.ndOwedUp]
        (by frame_same)
        (by frame_same)
        (by
          state_frame_rest
          case owedUpStartLt =>
            simp [s3, hnxt_v, hcap_32]; exact Nat.mod_lt _ (by decide)
          case owedUpLenLe =>
            have := inv2.owed_up_len_le; simp [s3]; scalar_tac))
    have queueLength : q2.nd.owedUp.length = s2.owed_up_len.val := by
      rw [inv2.owed_up_eq]
      simp [ringElems]
    have full_iff : c.maxOwedUp = some q2.nd.owedUp.length ↔
        s2.owed_up_len = s2.upward_notices := by
      rw [inv2.maxOwedUp_eq, queueLength, Option.some.injEq]
      exact ⟨fun same => UScalar.eq_of_val_eq same.symm, fun same => by rw [same]⟩
    obtain ⟨s4, q4, selected, retry, step, inv4, frame⟩ :
        ∃ s4 q4 selected,
          LinkEffect.retryAfterPop Mem s2 s3 = ok s4 ∧
          _root_.Link.Calls.Step c q2 (.up (readOwedUp item) selected) q4 ∧
          StateInv c s4 q4 ∧
          s4 = { s3 with
            nd := { s3.nd with router_told := s4.nd.router_told },
            owed_up := s4.owed_up, owed_up_len := s4.owed_up_len } := by
      by_cases full : s2.owed_up_len = s2.upward_notices
      · have room : s3.owed_up_len.val < s3.upward_notices.val := by
          change len1.val < s2.upward_notices.val
          rw [← full]
          scalar_tac
        obtain ⟨out, retry, same, related⟩ := retry_router_report_spec inv3 room
        dsimp only at retry same related
        have told : out.nd.router_told = selectedRouter s3.nd := by rw [same]
        let router := routerOf (selectedRouter s2.nd)
        let next := { q3 with nd := toldOf c.maxOwedUp q3.nd router }
        refine ⟨out, next, router, ?_, ?_, related, ?_⟩
        · rw [LinkEffect.retryAfterPop_ethernet Mem (popped := s3) inv2.medium rfl,
            ite_eq_left full, default_router_eq _ inv2.router_next.2, Std.bind_ok]
          exact retry
        · refine ⟨[], _, hq2_up, ?_⟩
          rw [ite_eq_left ⟨inv2.bareIp_false, full_iff.mpr full⟩]
          exact ⟨selectedRouter_default inv2, rfl⟩
        · rwa [told]
      · refine ⟨s3, q3, none, by rw [LinkEffect.retryAfterPop, ite_eq_right full], ⟨[], _, hq2_up, ?_⟩, inv3, rfl⟩
        rw [ite_eq_right (fun h => full (full_iff.mp h.2))]
        rfl
    let event := _root_.Link.Calls.Ev.up (readOwedUp item) selected
    have hrun_all := runs_append (runs_append hrun1 hrun2) (runs_single step)
    have now4 : s4.now = s2.now := by rw [frame]
    have hsol4 : SolicitAtInv s4 := by rw [frame]; exact hsol2
    have hclean4 : CleanAt c s2 q2 now1.val → CleanAt c s4 q4 now1.val := by
      intro hcl
      obtain ⟨owed, router, qframe⟩ := _root_.Link.Calls.step_up_frame step
      obtain ⟨hnm, hnod, lv, hp, hl⟩ := hcl
      rw [frame, qframe]
      exact ⟨hnm, hnod, lv, hp, hl.imp fun _ _ h => h⟩
    refine ⟨.Up (queuedNotice item), s4, (.tick now1.val :: es2) ++ [event], q4, {
      run := ?_
      cases := Or.inr ⟨_, rfl⟩
      runs := hrun_all
      below_nil := ?_
      above_nil := ?_
      up_out := ?_
      down_nil := ?_
      time_ok := ?_
      inv := inv4
      solicit_at := hsol4
      now_eq := by rw [now4, hs2_now, hnow1_val]
      clean := fun hcl => by rw [← hnow1_val]; exact hclean4 (hclean2 (hclean1 hcl))
      rank_le := fun h => by cases h
      arp_table_sublist := by
        obtain ⟨_, _, same⟩ := _root_.Link.Calls.step_up_frame step
        rw [same]
        exact keptRfc.1
      arp_pairs := fun entry held => by
        rw [now4] at held
        rw [frame]
        exact livePairs entry held
      arp_requests := fun prior => by
        obtain ⟨_, _, same⟩ := _root_.Link.Calls.step_up_frame step
        rw [frame, same]
        exact requests prior }⟩
    · rw [LinkEffect.pull_owed_first Mem passes (mem_owed_up_ref _) hitem (up_capacity_spec _) hnxt
        popLen, retry, Std.bind_ok]
    · simp only [List.flatMap_append, List.flatMap_cons, hb2, List.append_nil]; rfl
    · simp only [List.flatMap_append, List.flatMap_cons, ha2, List.append_nil]; rfl
    · simp only [List.flatMap_append, List.flatMap_cons, hu2, List.append_nil, read_queuedNotice]; rfl
    · simp only [List.flatMap_append, List.flatMap_cons, hd2, List.append_nil]; rfl
    · intro e he
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (h1 | he') | h3
      · rw [h1]; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [hnow1_val] using ht2 e he'
      · rw [h3]; exact Or.inl rfl

end LinkLayerTop
