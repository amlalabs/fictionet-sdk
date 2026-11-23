import LinkLayerTop
import LinkLayerWakeProgress
import LinkLayerNdBridgeOps
import LinkLayerNdBridgeArrive

/-! # The link layer's top theorem, unconditional

`LinkLayerTop` proves `MeetsRfc` for `Link<Arrays>` from a `TopDeps` bundle.
This module builds that bundle for every configuration from the proved
modules (`LinkLayerWakeProgress` for the wake rank and progress,
`LinkLayerNdBridgeOps` for request, confirm6, timers, prune_owed and
resolve6, `LinkLayerNdBridgeArrive` for `arrive`), and states the top theorem
with no `TopDeps` hypothesis: `link_meets_rfc` and `link_refines_rfc`.

`LinkLayerNdBridge.CleanAt` (in `LinkLayerNdBridgeBase`) has the same body as
`LinkLayerTop.CleanAt`; the two unfold to the same term. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdBridge

/-! The `#rfc_acceptance`-clean macros of `LinkLayerTop` (local there), so the
statements below name only translation and spec constants. -/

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
        | .refusal _ => False))

local macro "linkApi!" : term =>
  `(Machines.Calls.Api.mk
      (S := arrayLink!)
      (Q := fictionet_interface_packets.LinkCall)
      (A := fictionet_interface_packets.LinkAnswer)
      (fun s now q => fictionet_layer_link.Link.call memInst! s now q)
      (fun s q => match q with
        | .Address4 (.Install a) =>
            (∃ i < s.addresses_len.val, s.addresses.val[i]? = some a) ∨ s.addresses_len.val < 4
        | .Address4 (.Withdraw _) => True
        | .Address (.Install address anycast preferred valid) =>
            address ≠ 0#u128 ∧
            address ≠ 1#u128 ∧
            address.val / 2 ^ 120 ≠ 0xff ∧
            preferred = none ∧ valid = none ∧
            ((∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map fictionet_layer_link.nd.Own.address = some address) ∨
              s.nd.own_len.val < 4) ∧
            ((s.nd.dad_transmits = 0#u8 ∨ anycast = true) → s.owed_up_len.val < 16)
        | .Address (.Withdraw _) => True
        | .Confirm _ => True
        | .Report _ => True
        | .Parameters => True))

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
      1000)

local macro "validCfg!" config:term:max : term =>
  `(($config).addresses.val ≤ 4 ∧ ($config).neighbours.val ≤ 8 ∧ ($config).addresses6.val ≤ 4 ∧
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).owed.val ≤ 8)



/-- Every `TopDeps` field, from the proved modules. -/
def topDeps (c : _root_.Link.Calls.Config) : LinkLayerTop.TopDeps c where
  rank := LinkLayerWakeProgress.wakeRank
  rank_advance_le := LinkLayerWakeProgress.wakeRank_advance_le
  rank_next_due_le := fun hown hd => LinkLayerWakeProgress.wakeRank_next_due_le hown hd
  rank_request_header_none_le := fun inv hreq =>
    LinkLayerWakeProgress.wakeRank_request_header_none_le inv hreq
  prepare_none_not_overdue := fun now inv inv' hprep hpull hclean =>
    ⟨hclean.1,
      LinkLayerWakeProgress.prepare_none_not_overdue inv inv' hprep hclean.1 hclean.2.1 hpull,
      hclean.2.2⟩
  wake_step_progress := fun now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf =>
    LinkLayerWakeProgress.wake_step_progress now s' s'' w inv hsol hprep hpull hwake hw_ne hhalf
  request_spec := fun inv rq hadmit => request_top_spec inv rq hadmit
  confirm6_spec := fun inv cf => confirm6_top_spec inv cf
  timers_spec := fun {s q} inv hdue => by
    obtain ⟨s', es, q', htm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
      timers_top_spec inv hdue
    exact ⟨s', es, q', htm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      LinkLayerWakeProgress.timers_rank_le inv hdue htm⟩
  prune_owed_spec := fun {s q} inv => by
    obtain ⟨s', es, q', hpr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      hpost⟩ := prune_owed_top_spec inv
    exact ⟨s', es, q', hpr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      fun _ => LinkLayerWakeProgress.prune_owed_rank_le inv hpr, hpost⟩
  resolve6_spec := fun inv addr => resolve6_top_spec inv addr
  arrive_dispatch_spec := fun inv now below => arrive_dispatch_top_spec inv now below

/-- The link layer meets its RFC specification (`Link.Calls.rfc`) from
`Link.new`, for every configuration: every valid configuration constructs a
`Link<Arrays>` satisfying `MeetsRfc` with an RFC 4861 reachable time, and
every oversized configuration returns `none`. -/
theorem link_meets_rfc
    (config : fictionet_layer_link.memory.Config)
    (arenas : arrayArenas!)
    (address : Std.Array Std.U8 6#usize)
    (individual : _root_.Link.Eth.isGroup (macOf! address) = false)
    (seed : Std.U64) :
    ∃ result,
      fictionet_layer_link.Link.new memInst! config arenas .Ethernet address seed = ok result ∧
      match result with
      | some s₀ =>
          ∃ reachable : Nat,
            _root_.Link.Nd.Host.ReachableTimeOk 30000 reachable ∧
            ∃ Rel,
              Machines.Calls.MeetsRfc linkTakes! linkApi!
                (_root_.Link.Calls.rfc (linkCfg! address individual reachable))
                linkReading! 1514
                (fun _ _ => True) (fun _ _ => True) Rel
                (fun rq n => n = rq.bytes.val) (fun _ n => n ≤ 1514) ∧
              Rel s₀ [] []
      | none => ¬ validCfg! config :=
  LinkLayerTop.link_meets_rfc_of_deps config arenas address individual seed
    (fun reachable _ => topDeps _)

/-- `Machines.Calls.RefinesRfc` for `Link.new` over every configuration. -/
theorem link_refines_rfc :
    Machines.Calls.RefinesRfc
      (Cfg := fictionet_layer_link.memory.Config × arrayArenas! ×
        { address : Std.Array Std.U8 6#usize // _root_.Link.Eth.isGroup (macOf! address) = false } ×
        Std.U64)
      (fun cfg => fictionet_layer_link.Link.new memInst! cfg.1 cfg.2.1 .Ethernet cfg.2.2.1.1 cfg.2.2.2)
      linkTakes!
      linkApi!
      (fun cfg => _root_.Link.Calls.rfc (linkCfg! cfg.2.2.1.1 cfg.2.2.1.2
        (match (fictionet_layer_link.nd.sample_from (cfg.2.2.2 ||| 1#u64) fictionet_layer_link.nd.REACHABLE_TIME_MS).match with
         | .ok (rm, _) => rm.val
         | _ => 30000)))
      linkReading!
      1514
      (fun _ _ => True)
      (fun _ _ => True)
      (fun cfg => validCfg! cfg.1)
      (fun rq n => n = rq.bytes.val)
      (fun _ n => n ≤ 1514) :=
  LinkLayerTop.link_refines_rfc_of_deps (fun _ _ _ _ => topDeps _)

end LinkLayerNdBridge
