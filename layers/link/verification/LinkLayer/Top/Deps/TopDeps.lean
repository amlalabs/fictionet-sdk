import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Bridge.Results
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `TopDeps`, `finish_topRel`, `prepare_eq_at_now`, `pull_ne_taken`, `pull_owed_spec`. -/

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
    CleanAt c s' q' s'.now.val →
    CleanAt c s' q' (s'.now.val + 1)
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
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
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
      s'.neighbours = s.neighbours ∧ s'.unheld_since = s.unheld_since ∧
      s'.keep_ms = s.keep_ms ∧ s'.arp_due = s.arp_due ∧
      s.owed_up_len.val ≤ s'.owed_up_len.val ∧
      ((∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        out.target_link = .Resolve) → rank s' ≤ rank s) ∧
      -- Post-prune invariants on surviving `owed` entries:
      (∀ out, Owed.Nd out ∈ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8 →
        (∀ t0 : U64, out.anycast_at = .At t0 → s'.now.val ≤ t0.val + 1000) ∧
        (out.target_link = .Known → _root_.Link.Nd.isMulticast (ip6Of out.destination) = false →
          ∃ en, q'.nd.cache (ip6Of out.destination) = some en ∧
            en.reach ≠ .incomplete ∧ en.linkAddr = some (macOf out.to)) ∧
        (s'.due = core.num.U64.MAX → s'.owed_up_len = 0#usize → out.target_link = .Resolve →
          ∃ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination))
  resolve6_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q → ∀ (addr : U128),
    ∃ s' es q', LinkLayerNdBridge.Resolve6TopSpecPost c s q addr s' es q'
  arrive_dispatch_spec : ∀ {s : ArrayLink} {q : _root_.Link.Calls.State},
    StateInv c s q →
    ∀ (now : U64) (below : fictionet_interface_frames.Wire (Slice U8)),
    ∃ a s' es q', LinkLayerNdBridge.ArriveDispatchTopSpecPost c s q now below a s' es q'

/-! ## Section 4: Proofs of all 8 `MeetsRfc` fields from `TopDeps` -/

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
    fictionet_interface_datagrams.SendRefusal)) (es_all : List _root_.Link.Calls.Ev) (q_fin : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_all q_fin
  rel : TopRel c s' (l ++ es_all) (h ++ xs)
  at_time : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es_all
  on_time : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_all
      ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)
  inv : StateInv c s' q_fin
  solicit_at : SolicitAtInv s'
  table_fresh : (∀ ea ∈ q_fin.arp.table, q_fin.arp.clock < ea.2 + c.station.timeout)
  clean : (CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s' q_fin (max s.now.val (min now.val (U64.max - 1))))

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
    (hclean : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s' q' (max s.now.val (min now.val (U64.max - 1)))) :
    ∃ es_all q_fin, FinishTopRelPost c s s' l q now h xs es_all q_fin := by
  obtain ⟨esf, qf, flush_expired_clean_post⟩ := flush_expired_clean inv'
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
    · rw [List.flatMap_append, hb, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).1), List.append_nil]
    · rw [List.flatMap_append, ha, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).2.1), List.append_nil]
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).2.2.1), List.append_nil]
      exact hu
    · rw [List.flatMap_append, List.flatMap_eq_nil_iff.mpr (fun e he => (hsilf e he).2.2.2.1), List.append_nil]
      exact hd
  have hclk := clock_eq_max hrun inv now
  have hat_all : (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) (es ++ esf) := by
    rw [hclk]
    apply at_of_time_eq
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact htime e h1
    · exact Or.inr (by rw [(hsilf e h2).2.2.2.2, hclk_eq])
  have hclean_all : CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s' qf (max s.now.val (min now.val (U64.max - 1))) :=
    fun hcl => hcleanf (max s.now.val (min now.val (U64.max - 1))) (le_of_eq hclk_eq) (hclean hcl)
  have hon_all : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (es ++ esf)
      ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
    rw [hclk]
    exact onTime_of_cleanAt hrun hrun_all inv invf (le_max_left _ _)
      (by rw [hclkf, hclk_eq]) hclean_all
  exact ⟨es ++ esf, qf, { runs := hrun_all,
                          rel := ⟨qf, runs_append hrun hrun_all, hkept_all, invf, hsol', hcap', hfreshf⟩,
                          at_time := hat_all,
                          on_time := hon_all,
                          inv := invf,
                          solicit_at := hsol',
                          table_fresh := hfreshf,
                          clean := hclean_all }⟩

/-- `prepare s now` equals `prepare s s.now` whenever `now ≤ s.now`. -/
theorem prepare_eq_at_now (s : ArrayLink) (now : U64) (hle : min now.val (U64.max - 1) ≤ s.now.val) :
    linkLayer.prepare s now = linkLayer.prepare s s.now := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s s.now
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [advance_spec, advance_spec]
  have h1 : ¬ (callNow now > s.now) := not_callNow_gt hle
  have h2 : ¬ (callNow s.now > s.now) := not_callNow_gt (Nat.min_le_left _ _)
  simp only [h1, h2, ↓reduceIte]

/-- `linkTakes.pull` never returns `Pulled.Taken`. -/
theorem pull_ne_taken (s : ArrayLink) (now : U64) (s' : ArrayLink) :
    linkTakes.pull s now ≠ ok (.Taken, s') := by
  intro run
  change Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at run
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at run
  split at run
  · rw [ok.injEq, Prod.mk.injEq] at run
    cases run.1
  · unfold Link.pull_owed at run
    obtain ⟨_, _, run⟩ := bind_ok_elim run
    obtain ⟨_, _, run⟩ := bind_ok_elim run
    obtain ⟨_, _, run⟩ := bind_ok_elim run
    split at run
    · rw [ok.injEq, Prod.mk.injEq] at run
      cases run.1
    · obtain ⟨item, _, run⟩ := bind_ok_elim run
      obtain ⟨_, _, run⟩ := bind_ok_elim run
      obtain ⟨_, _, run⟩ := bind_ok_elim run
      obtain ⟨_, _, run⟩ := bind_ok_elim run
      cases item with
      | Address _ | Parameters _ =>
        rw [ok.injEq, Prod.mk.injEq] at run
        cases run.1
      | Unreachable _ | Unreachable4 _ =>
        obtain ⟨_, _, run⟩ := bind_ok_elim run
        obtain ⟨_, _, run⟩ := bind_ok_elim run
        rw [ok.injEq, Prod.mk.injEq] at run
        cases run.1

private theorem pull_scan_arp {c : _root_.Link.Calls.Config}
    {swept : ArrayLink} {sweptState : _root_.Link.Calls.State} {now1 : U64}
    (sweptInv : StateInv c swept sweptState) (sweptSolicit : SolicitAtInv swept)
    (sweptClock : swept.now = now1) :
  ∃ s2 arpEvents q2,
    (if now1 ≥ swept.arp_due then Link.fail_due_arp Mem swept now1 else ok swept) = ok s2 ∧
    Machines.Rfc.Runs (fun x => x = sweptState) (_root_.Link.Calls.Step c) arpEvents q2 ∧
    (∀ e ∈ arpEvents, (_root_.Link.Calls.rfc c).below e = [] ∧
      (_root_.Link.Calls.rfc c).above e = [] ∧ (_root_.Link.Calls.rfc c).up e = [] ∧
      (_root_.Link.Calls.rfc c).down e = [] ∧
      ((_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some now1.val)) ∧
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
        hs2n, -, -, -, -, -, -, hrk2⟩ := deps.timers_spec inv1 hge
      exact ⟨swept, tickEvents, sweptState, htm, tickRun, tickBelow, tickAbove, tickUp, tickDown, tickTime, sweptInv,
        (timers_now_solicit htm).2 hsol1, hcl2, hs2n, hrk2⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)]
      exact ⟨s1, [], q1, rfl, .nil rfl, rfl, rfl, rfl, rfl, by simp, inv1, hsol1, id, rfl, le_refl _⟩
  obtain ⟨s2, arpEvents, q2, scanRead, scanRun, quiet, inv2, hsol2, hs2_now, scanClean, unchanged⟩ :=
    pull_scan_arp sweptInv sweptSolicit sweptClock
  let es2 := tickEvents ++ arpEvents
  have hrun2 := runs_append tickRun scanRun
  have hb2 : es2.flatMap (_root_.Link.Calls.rfc c).below = [] := by
    rw [List.flatMap_append, tickBelow, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).1), List.nil_append]
  have ha2 : es2.flatMap (_root_.Link.Calls.rfc c).above = [] := by
    rw [List.flatMap_append, tickAbove, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).2.1), List.nil_append]
  have hu2 : es2.flatMap (_root_.Link.Calls.rfc c).up = [] := by
    rw [List.flatMap_append, tickUp, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).2.2.1), List.nil_append]
  have hd2 : es2.flatMap (_root_.Link.Calls.rfc c).down = [] := by
    rw [List.flatMap_append, tickDown, List.flatMap_eq_nil_iff.mpr (fun e he => (quiet e he).2.2.2.1), List.nil_append]
  have ht2 : ∀ e ∈ es2, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some now1.val := by
    intro e member
    rcases List.mem_append.mp member with ticked | scanned
    · exact tickTime e ticked
    · exact (quiet e scanned).2.2.2.2
  have hclean2 := scanClean ∘ sweptClean
  have hrank_le (empty : s2.owed_up_len = 0#usize) : deps.rank s2 ≤ deps.rank s := by
    rw [unchanged empty]
    exact sweptRank.trans (deps.rank_advance_le s now1 hle)
  have hpo_step : fictionet_layer_link.Link.pull_owed Mem s now =
      (if s2.owed_up_len = 0#usize then ok (fictionet_core.layer.Pulled.Nothing, s2)
       else do
         let item ← Array.index_usize s2.owed_up s2.owed_up_start
         let cap ← UP_CAPACITY
         let i ← after s2.owed_up_start cap
         let i1 ← s2.owed_up_len - 1#usize
         match item with
         | OwedUp.Address report => ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Address report), { s2 with owed_up_start := i, owed_up_len := i1 })
         | OwedUp.Parameters params => ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Parameters params), { s2 with owed_up_start := i, owed_up_len := i1 })
         | OwedUp.Unreachable hop => do
           let a ← lift (core.num.U128.to_be_bytes hop)
           let sl ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
           ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Unreachable { next_hop := .V6 a, packet := sl }), { s2 with owed_up_start := i, owed_up_len := i1 })
         | OwedUp.Unreachable4 hop => do
           let a ← lift (core.num.U32.to_be_bytes hop)
           let sl ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
           ok (fictionet_core.layer.Pulled.Up (fictionet_interface_packets.ToIp.Unreachable { next_hop := .V4 a, packet := sl }), { s2 with owed_up_start := i, owed_up_len := i1 })) := by
    unfold fictionet_layer_link.Link.pull_owed
    rw [advance_spec, Std.bind_ok]
    dsimp only [s1] at htm
    rw [htm, Std.bind_ok]
    change (do
      let self3 ← (if now1 ≥ swept.arp_due then Link.fail_due_arp Mem swept now1 else ok swept)
      _) = _
    rw [scanRead]
    simp only [Std.bind_ok, bind_tc_ok]
    rfl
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
                                                       rank_le := fun _ => hrank_le h0 }⟩
    · rw [hpo_step, ite_eq_left_of_eq_true _ _ (eq_true h0)]
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
      · simpa [hnow1_val] using ht2 e he'
  · have hpos : 0 < s2.owed_up_len.val := by
      have : s2.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
    have hst_lt : s2.owed_up_start.val < 32 := inv2.owed_up_start_lt
    have hcap_32 : (32#usize).val = 32 := rfl
    obtain ⟨item, hitem, hitem_v⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec s2.owed_up s2.owed_up_start (by scalar_tac))
    obtain ⟨nxt, hnxt, hnxt_v⟩ := after_spec s2.owed_up_start 32#usize
      (by omega) (by scalar_tac)
    obtain ⟨len1, hlen1, hlen1_v⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := s2.owed_up_len) (y := 1#usize) (by scalar_tac))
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
    have hstep3 : _root_.Link.Calls.Step c q2 (.up (readOwedUp item)) q3 :=
      ⟨[], _, hq2_up, rfl⟩
    have inv3 : StateInv c s3 q3 :=
      { inv2 with
        owed_up_start_lt := by simp [s3, hnxt_v, hcap_32]; exact Nat.mod_lt _ (by decide)
        owed_up_len_le := by have := inv2.owed_up_len_le; simp [s3]; scalar_tac
        owed_up_eq := rfl
        owed_nd_rel := by
          obtain ⟨dr, lv, hp, hd, hl⟩ := inv2.owed_nd_rel
          exact ⟨dr, lv, hp, hd, hl.imp fun _ _ h =>
            by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q3] using h⟩ }
    have hsol3 : SolicitAtInv s3 := hsol2
    have hclean3 : CleanAt c s2 q2 now1.val → CleanAt c s3 q3 now1.val := by
      intro hcl
      obtain ⟨hnm, hnod, lv, hp, hl⟩ := hcl
      exact ⟨hnm, hnod, lv, hp, hl.imp fun _ _ h =>
        by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q3] using h⟩
    have hrun_all : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c)
        ((.tick now1.val :: es2) ++ [.up (readOwedUp item)]) q3 :=
      runs_append (runs_append hrun1 hrun2) (runs_single hstep3)
    cases hitem_case : item with
    | Address rep =>
      refine ⟨.Up (.Address rep), s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3, { run := ?_,
                                                                                                cases := Or.inr ⟨.Address rep, rfl⟩,
                                                                                                runs := hrun_all,
                                                                                                below_nil := ?_,
                                                                                                above_nil := ?_,
                                                                                                up_out := ?_,
                                                                                                down_nil := ?_,
                                                                                                time_ok := ?_,
                                                                                                inv := inv3,
                                                                                                solicit_at := hsol3,
                                                                                                now_eq := by change s2.now.val = _; rw [hs2_now, hnow1_val],
                                                                                                clean := fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl)),
                                                                                                rank_le := fun h => by cases h }⟩
      · rw [hpo_step, ite_eq_right_of_eq_false _ _ (eq_false h0)]
        simp only [hitem, up_capacity_spec, hnxt, hlen1, hitem_case, bind_tc_ok, Std.bind_ok]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hb2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, ha2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hu2, List.append_nil, hitem_case, readOwedUp, readToIp]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hd2, List.append_nil]; rfl
      · intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (h1 | he') | h3
        · rw [h1]; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · simpa [hnow1_val] using ht2 e he'
        · rw [h3]; exact Or.inl rfl
    | Parameters par =>
      refine ⟨.Up (.Parameters par), s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3, { run := ?_,
                                                                                                   cases := Or.inr ⟨.Parameters par, rfl⟩,
                                                                                                   runs := hrun_all,
                                                                                                   below_nil := ?_,
                                                                                                   above_nil := ?_,
                                                                                                   up_out := ?_,
                                                                                                   down_nil := ?_,
                                                                                                   time_ok := ?_,
                                                                                                   inv := inv3,
                                                                                                   solicit_at := hsol3,
                                                                                                   now_eq := by change s2.now.val = _; rw [hs2_now, hnow1_val],
                                                                                                   clean := fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl)),
                                                                                                   rank_le := fun h => by cases h }⟩
      · rw [hpo_step, ite_eq_right_of_eq_false _ _ (eq_false h0)]
        simp only [hitem, up_capacity_spec, hnxt, hlen1, hitem_case, bind_tc_ok, Std.bind_ok]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hb2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, ha2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hu2, List.append_nil, hitem_case, readOwedUp, readToIp]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hd2, List.append_nil]; rfl
      · intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (h1 | he') | h3
        · rw [h1]; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · simpa [hnow1_val] using ht2 e he'
        · rw [h3]; exact Or.inl rfl
    | Unreachable hop =>
      obtain ⟨sl, hsl⟩ : ∃ sl : Slice U8,
          core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
            EMPTY_PACKET () = ok sl :=
        ⟨EMPTY_PACKET.to_slice, rfl⟩
      let x : fictionet_interface_packets.ToIp (Slice U8) :=
        .Unreachable { next_hop := .V6 (core.num.U128.to_be_bytes hop), packet := sl }
      have hread_x : readToIp x = readOwedUp item := by
        simp only [x, hitem_case, readToIp, readOwedUp, readAddress, bytes16]
        congr 1
        rw [CodecMeaning.u128_to_be_bytes]
      refine ⟨.Up x, s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3, { run := ?_,
                                                                                   cases := Or.inr ⟨x, rfl⟩,
                                                                                   runs := hrun_all,
                                                                                   below_nil := ?_,
                                                                                   above_nil := ?_,
                                                                                   up_out := ?_,
                                                                                   down_nil := ?_,
                                                                                   time_ok := ?_,
                                                                                   inv := inv3,
                                                                                   solicit_at := hsol3,
                                                                                   now_eq := by change s2.now.val = _; rw [hs2_now, hnow1_val],
                                                                                   clean := fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl)),
                                                                                   rank_le := fun h => by cases h }⟩
      · rw [hpo_step, ite_eq_right_of_eq_false _ _ (eq_false h0)]
        simp only [hitem, up_capacity_spec, hnxt, hlen1, hitem_case, lift, hsl, x, bind_tc_ok, Std.bind_ok]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hb2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, ha2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hu2, List.append_nil, hread_x]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hd2, List.append_nil]; rfl
      · intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (h1 | he') | h3
        · rw [h1]; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · simpa [hnow1_val] using ht2 e he'
        · rw [h3]; exact Or.inl rfl

    | Unreachable4 hop =>
      obtain ⟨sl, hsl⟩ : ∃ sl : Slice U8,
          core.array.Array.index
            (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
            EMPTY_PACKET () = ok sl :=
        ⟨EMPTY_PACKET.to_slice, rfl⟩
      let x : fictionet_interface_packets.ToIp (Slice U8) :=
        .Unreachable { next_hop := .V4 (core.num.U32.to_be_bytes hop), packet := sl }
      have hread_x : readToIp x = readOwedUp item := by
        simp only [x, hitem_case, readToIp, readOwedUp, readAddress]
        congr 1
        exact to_be_bytes4_eq hop
      refine ⟨.Up x, s3, (.tick now1.val :: es2) ++ [.up (readOwedUp item)], q3, { run := ?_,
                                                                                   cases := Or.inr ⟨x, rfl⟩,
                                                                                   runs := hrun_all,
                                                                                   below_nil := ?_,
                                                                                   above_nil := ?_,
                                                                                   up_out := ?_,
                                                                                   down_nil := ?_,
                                                                                   time_ok := ?_,
                                                                                   inv := inv3,
                                                                                   solicit_at := hsol3,
                                                                                   now_eq := by change s2.now.val = _; rw [hs2_now, hnow1_val],
                                                                                   clean := fun hcl => by rw [← hnow1_val]; exact hclean3 (hclean2 (hclean1 hcl)),
                                                                                   rank_le := fun h => by cases h }⟩
      · rw [hpo_step, ite_eq_right_of_eq_false _ _ (eq_false h0)]
        simp only [hitem, up_capacity_spec, hnxt, hlen1, hitem_case, lift, hsl, x, bind_tc_ok, Std.bind_ok]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hb2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, ha2, List.append_nil]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hu2, List.append_nil, hread_x]; rfl
      · simp only [List.flatMap_append, List.flatMap_cons, hd2, List.append_nil]; rfl
      · intro e he
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (h1 | he') | h3
        · rw [h1]; exact Or.inr (by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1_val])
        · simpa [hnow1_val] using ht2 e he'
        · rw [h3]; exact Or.inl rfl

end LinkLayerTop
