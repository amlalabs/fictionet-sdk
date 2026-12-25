import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Effect.Header
import LinkLayer.Effect.Discovery.Resolving
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Builders
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Nd.Bridge.Base.CleanAt
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Wire.Header
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Lemmas.StationSend
import LinkLayer.Step.Arp.Free
import LinkLayer.Step.Arp.Resolve4
import LinkLayer.Top.Deps.Calls
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Top.Deps.Wrap
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `link_header_spec`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open LinkLayerNdBridge (HasActiveOrTentative)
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

/-- `MeetsRfc.header` for `ArrayLink` (both IPv4 and IPv6, `Now`, `Later`, and `Never`). -/
private theorem link_header_answer_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (rq : fictionet_interface_packets.Frame U32) (hrel : TopRel c s l h) :
    ∃ o, LinkEffect.headerAnswer Mem s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            TopRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now + 1)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer s hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, TopRel c s (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want s now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ LinkEffect.headerAnswer Mem s' rq = ok .Later) →
        Machines.Calls.Busy linkTakes s' now ∧
        ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        TopRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩ := hrel
  have h14 : HEADER.val = 14 := by simp [LinkEffect.header_eq]
  have h60 : MIN_FRAME.val = 60 := by simp [LinkEffect.min_frame_eq]
  have hnow_devref : ∀ (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
      (now : U64) (f : fictionet_interface_datagrams.SendRefusal),
      ∃ es, TopRel c s (l ++ es)
          (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
    intro hd now f
    obtain ⟨hst, hbe, hae, hue, hde, hte, -⟩ := header_now_device_refused_spec inv rq f
    let ev := _root_.Link.Calls.Ev.deviceRefusedSend (readAddress rq.next_hop) rq.bytes.val (readSendRefusal f)
    have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
      runs_single hst
    have hkept' := kept_extend hrun hrun_es hkept
      (xs := [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)])
      (by simp [Machines.Calls.tookBelow, ev, hbe, linkReading])
      (by simp [Machines.Calls.tookAbove, ev, hae, linkReading])
      (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, hue, linkReading])
      (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, hde, linkReading])
    have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev]
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
      rw [clock_eq_max hrun inv now]
      exact onTime_of_cleanAt hrun hrun_es inv inv hquiet (le_max_left _ _)
        (by rw [inv.clock_eq]; exact le_max_left _ _) id
    exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩,
      at_of_time_eq (by simp [ev, hte]), hon⟩
  cases hhop : rq.next_hop with
  | V4 a =>
    obtain ⟨o, header_v4_post⟩ := header_v4_spec inv rq a hhop
    have ho := header_v4_post.run
    have hnow := header_v4_post.now_case
    have hlater := header_v4_post.later_case
    have hnever := header_v4_post.never_case
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hwrap⟩ := hnow _ rfl
      have hle_mtu := header_v4_now_le_mtu inv rq a hhop ho
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, fun f selected => ⟨f, by cases selected <;> rfl, fun now => hnow_devref _ now f⟩⟩
      intro now out hout_ge hout_eq
      obtain ⟨s', out', q_step, hwr, hs'_f, inv', hlen', hdrop, hstep, hq_eq⟩ := hwrap now out hout_ge hout_eq
      rw [hq_eq] at hstep inv'
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) := by
        rw [Machines.Calls.pad_length, h60, inv.station_device_mtu_eq]
        change max 60 out'.length ≤ max 60 (14 + s.device_mtu.val)
        have := inv.mtu_bounds.2
        rw [hlen']; rw [h14] at hout_ge hout_eq; omega
      let ev := _root_.Link.Calls.Ev.station (.send
        ⟨a.val.map _root_.Link.ofWire, (out.val.drop 14).map _root_.Link.ofWire, rq.tos.val⟩
        ((out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0))
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
        runs_single hstep
      have hpad_eq : (Machines.Calls.pad MIN_FRAME.val out'.val).map _root_.Link.ofWire =
          (out'.val.map _root_.Link.ofWire) ++ List.replicate (60 - out.length) 0 := by
        rw [pad_map_ofWire, h60]
        have : out'.val.length = out.length := hlen'
        rw [this]
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.unit rq (out.val.drop HEADER.val)),
                .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop, h14])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, hpad_eq])
      have hon : ∀ t, (_root_.Link.Calls.rfc c).clock l now ≤ t →
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev] t t := by
        intro t ht
        rw [clock_eq_max hrun inv now] at ht
        exact onTime_of_cleanAt hrun hrun_es inv inv' hquiet ((le_max_left _ _).trans ht)
          (by rw [inv.clock_eq]; exact (le_max_left _ _).trans ht)
          (fun hcl => cleanAt_of_nd_eq hcl (le_refl _) (nd_with_missed_false hcl.1) hcl.1
            (by rw [hs'_f]) (by rw [hs'_f]))
      have hsol' : SolicitAtInv s' := by
        exact solicitAtInv_of_rsFields (by rw [hs'_f]) hsol
      have hcap' : ResolutionCapacity s' := by
        have h1 : s'.neighbours = s.neighbours := by rw [hs'_f]
        have h2 : s'.nd = s.nd := by rw [hs'_f]
        have h3 : s'.owed_up_len = s.owed_up_len := by rw [hs'_f]
        exact hcap.frame h1 (congrArg nd.Nd.cache h2) (by rw [h3])
      exact ⟨s', out', [ev], hwr, hlen', by rw [h14]; exact hdrop, hpad_len,
        ⟨q, runs_append hrun hrun_es, hkept', inv', hsol', ⟨hcap', hfresh⟩,
          (by unfold Quiet; rw [show s'.now = s.now by rw [hs'_f]]; exact hquiet),
          (by unfold NsLate; rw [show s'.now = s.now by rw [hs'_f]]; exact hlate),
          (by unfold QuietNext; rw [show s'.now = s.now by rw [hs'_f]]; exact hqn)⟩,
        at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]),
        hon _ le_rfl, hon _ (Nat.le_succ _)⟩
    · intro hlat now s' hwant hguard
      subst hlat
      have nativeLater : LinkEffect.headerAnswer Mem s rq = ok .Later := ho
      obtain ⟨sourceGroup, sourceFailure⟩ := later_v4_guards inv rq a hhop nativeLater
      obtain ⟨hcond, hne_max, hne_14, hnot⟩ := hlater rfl
      let now1 : U64 := if callNow now > s.now then callNow now else s.now
      let s1 : ArrayLink := { s with now := now1 }
      have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
      have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
      have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
        have hm := inv.medium; cases s; simp only at hm; subst hm; rfl
      have hres4 : fictionet_layer_link.Link.resolve4 Mem s1 s1.now (core.num.U32.from_be_bytes a) = ok s' := by
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
        rw [inv.medium] at hwant
        simp only [Std.bind_ok, advance_spec, hhop, lift] at hwant
        have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
          have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
        change (if false = true then _ else Link.resolve4 Mem { s with medium := Medium.Ethernet, now := now1 } now1 (core.num.U32.from_be_bytes a)) = ok s' at hwant
        simp only [Bool.false_eq_true, ↓reduceIte, hs_m] at hwant
        exact hwant
      have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
      let target := core.num.U32.from_be_bytes a
      have unicast : Link.arp_group4 Mem s1 target = ok false := by
        have first := arp_group4_matches_station s c.station inv.station_broadcasts target
        have second := arp_group4_matches_station s1 c.station inv1.station_broadcasts target
        exact second.trans (first.symm.trans sourceGroup)
      have fresh : Link.failed4 Mem s1 s1.now target = ok false := by
        obtain ⟨before, original, reflected⟩ := failed4_read_at s s.now target
        rw [sourceFailure, ok.injEq] at original
        obtain ⟨read, result, witnessed⟩ := failed4_read_at s1 s1.now target
        cases read with
        | false => exact result
        | true =>
          obtain ⟨row, member, empty, address, live⟩ := witnessed.mp rfl
          have earlier := reflected.mpr ⟨row, member, empty, address, Nat.lt_of_le_of_lt hle live⟩
          rw [← original] at earlier
          cases earlier
      by_cases hcond1 : s1.addresses_len.val > 0
      · have hnot1 : ∀ n ∈ s1.neighbours.val, n.address = core.num.U32.from_be_bytes a →
            ¬ (n.kept = .Resolved ∧ s1.now.val < n.until.val) := fun n hn ha ⟨hr, hlt⟩ =>
          hnot n hn ha ⟨hr, Nat.lt_of_le_of_lt hle hlt⟩
        obtain ⟨s'_ok, resolve4_post⟩ := resolve4_spec inv1 target
        have hres4' := resolve4_post.run
        have hs'_f := resolve4_post.frame
        have inv' := resolve4_post.inv
        have scheduled := resolve4_post.scheduled
        rw [hres4, ok.injEq] at hres4'; subst hres4'
        have progress := scheduled hcond1 unicast fresh hnot1
        have hwake_of_arp : ∀ (st : ArrayLink), st.owed_start.val < 8 → st.owed_len.val ≤ 8 →
            (st.arp_due.val < U64.max ∨ 0 < st.owed_up_len.val) → ∃ w, linkLayer.wake st = ok w ∧ w.val ≠ U64.max := by
          intro st _ _ hlt
          apply LinkEffect.wake_ne_max_of_plain Mem st
          unfold LinkEffect.plainWake
          split
          · have := u64_max_nat; intro h0; change (0 : Nat) = _ at h0; omega
          · rename_i noOutput
            have noUpper : ¬ 0 < st.owed_up_len.val := by
              intro positive
              apply noOutput
              have count : st.owed_up_len > 0#usize := by
                change (0#usize).val < st.owed_up_len.val
                exact positive
              rw [decide_eq_true count, Bool.or_true]
            have deadline : st.arp_due.val < U64.max := hlt.resolve_right noUpper
            split <;> rename_i hc
            · omega
            · have : st.due.val ≤ st.arp_due.val := by
                have : ¬ (st.arp_due.val < st.due.val) := fun h => hc h
                omega
              omega
        have wakeNow : s'.arp_due.val < U64.max ∨ 0 < s'.owed_up_len.val :=
          progress.elim Or.inr (fun scheduled => Or.inl scheduled.1)
        refine ⟨Or.inl (hwake_of_arp s' inv'.owed_start_lt inv'.owed_len_le wakeNow), ?_⟩
        intro s'' hprep
        have hs'_now : s'.now = now1 := by rw [hs'_f]
        have hnow_le_s' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs'_now, hnow1_val]; exact le_max_right _ _
        rw [prepare_eq_at_now s' now hnow_le_s'] at hprep
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s' s'.now = _ at hprep
        have run := (LinkEffect.prepare_effect Mem s' s'.now none s'').mp hprep
        have hnot_gt : ¬ (callNow s'.now > s'.now) := not_callNow_gt (Nat.min_le_left _ _)
        have hadv' : fictionet_layer_link.Link.advance Mem s' s'.now = ok s' := by
          rw [advance_spec]; simp only [hnot_gt, ↓reduceIte]
        obtain ⟨s2, q2, htm, inv2, ⟨now2, addresses2, neighbours2, keep2, arpDue2⟩, h2_up⟩ : ∃ s2 q2,
            LinkEffect.PrepareTimers Mem s' s2 ∧
            StateInv c s2 q2 ∧
            (s2.now = s'.now ∧ s2.addresses_len = s'.addresses_len ∧
             s2.neighbours = s'.neighbours ∧ s2.keep_ms = s'.keep_ms ∧ s2.arp_due = s'.arp_due) ∧
            s'.owed_up_len.val ≤ s2.owed_up_len.val := by
          by_cases hge : s'.now >= s'.due
          · obtain ⟨s2, -, q2, htm, -, -, -, -, -, -, inv2, -, h1, h2, h3, h5, h6, up, -⟩ :=
              deps.timers_spec inv' hge
            exact ⟨s2, q2, .due hge htm, inv2, ⟨h1, h2, h3, h5, h6⟩, up⟩
          · exact ⟨s', q.at now1.val, .early hge, inv', ⟨rfl, rfl, rfl, rfl, rfl⟩, Nat.le_refl _⟩
        obtain ⟨s3, q3, hpr, inv3, h3_arp, h3_up⟩ : ∃ s3 q3,
            LinkEffect.PreparePrune Mem s2 s'.now s3 ∧
            StateInv c s3 q3 ∧
            (s3.now = s'.now ∧ s3.addresses_len = s'.addresses_len ∧
             s3.neighbours = s'.neighbours ∧ s3.keep_ms = s'.keep_ms ∧ s3.arp_due = s'.arp_due) ∧
            s'.owed_up_len.val ≤ s3.owed_up_len.val := by
          by_cases hpos_o : s2.owed_len > 0#usize
          · have h2n : s'.now = s2.now := now2.symm
            rw [h2n]
            obtain ⟨s3, -, q3, hpr, -, -, -, -, -, -, inv3, -, h1, h2, h3, h5, h6, up, -, -⟩ :=
              deps.prune_owed_spec inv2
            exact ⟨s3, q3, .owed hpos_o hpr, inv3, ⟨h1, h2.trans addresses2,
              h3.trans neighbours2, h5.trans keep2, h6.trans arpDue2⟩, h2_up.trans up⟩
          · exact ⟨s2, q2, .empty hpos_o, inv2, ⟨now2, addresses2, neighbours2, keep2, arpDue2⟩, h2_up⟩
        have settle : LinkEffect.PrepareSettle Mem s' s'.now s' s2 s3 :=
          { advance := hadv', timers := htm, prune := hpr }
        by_cases hheld : LinkEffect.deferredAt s3.deferred s3.now = true
        · obtain ⟨-, held⟩ := run.held_of settle hheld
          rcases held.eq_or_due with rfl | ⟨_, _, _, _, _, _, _, rfl⟩ <;>
          · apply hwake_of_arp _ (by exact inv3.owed_start_lt) (by exact inv3.owed_len_le)
            exact progress.elim (fun upper => Or.inr (upper.trans_le h3_up))
              (fun ⟨scheduledAt, _⟩ => Or.inl (by (try dsimp only); rw [h3_arp.2.2.2.2]; exact scheduledAt))
        have hdef : LinkEffect.deferredAt s3.deferred s3.now = false := by simpa using hheld
        obtain ⟨s3d, inv3d, ⟨now3d, addresses3d, neighbours3d, -, arpDue3d⟩, h3d_up, hreq_or_lt⟩ : ∃ s3d, StateInv c s3d q3 ∧
            (s3d.now = s'.now ∧ s3d.addresses_len = s'.addresses_len ∧
              s3d.neighbours = s'.neighbours ∧ s3d.keep_ms = s'.keep_ms ∧ s3d.arp_due = s'.arp_due) ∧
            s'.owed_up_len.val ≤ s3d.owed_up_len.val ∧
            LinkEffect.PrepareArp Mem s'.now s3d none s'' := by
          by_cases hreq_eq : s3.owed_len = 0#usize
          · by_cases hgd : s'.now >= s3.due
            · obtain ⟨len, _, _, _, _, nd_ready_len_post⟩ :=
                LinkLayerNdWire.nd_ready_len_spec s3 s'.now inv3.own_len_le
              have hrl := nd_ready_len_post.len_run
              by_cases hlpos : len > 0#usize
              · cases (run.nd_of settle hdef hreq_eq hgd hrl hlpos).1
              · obtain ⟨d, hd_ok, hd_bound, -⟩ := LinkLayerNdCore.next_due_spec s3 inv3.own_len_le
                exact ⟨{ s3 with due := d }, inv3.with_due hd_bound, h3_arp, h3_up,
                  run.due_of settle hdef hreq_eq hgd hrl hlpos hd_ok⟩
            · exact ⟨s3, inv3, h3_arp, h3_up, run.idle_of settle hdef hreq_eq hgd⟩
          · exfalso
            obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
              (Slice.index_usize_spec s3.owed.to_slice s3.owed_start
                (by simp [Slice.length, Array.val_to_slice, s3.owed.property]; exact inv3.owed_start_lt))
            obtain ⟨n, owed_len_of_post⟩ := LinkLayerNdWire.owed_len_of_spec item
            have hn := owed_len_of_post.run
            cases (run.owed_of settle hdef hreq_eq (mem_owed_ref s3.owed) hitem hn).1
        by_cases hlt_a : s'.now < s3d.arp_due
        · obtain ⟨-, rfl⟩ := hreq_or_lt.quiet_of hlt_a
          apply hwake_of_arp s3d inv3d.owed_start_lt inv3d.owed_len_le
          exact progress.elim (fun upper => Or.inr (upper.trans_le h3d_up))
            (fun ⟨scheduledAt, _⟩ => Or.inl (by rw [arpDue3d]; exact scheduledAt))
        · have hreq_or_lt := hreq_or_lt.request_of hlt_a
          by_cases upper : 0 < s'.owed_up_len.val
          · have retained := request_header_upward_length_le inv3d hreq_or_lt
            obtain ⟨_, _, _, _, request_header_post⟩ := request_header_spec inv3d
            have read := request_header_post.run
            have inv'' := request_header_post.inv
            rw [hreq_or_lt, ok.injEq, Prod.mk.injEq] at read
            obtain ⟨-, rfl⟩ := read
            exact hwake_of_arp _ inv''.owed_start_lt inv''.owed_len_le
              (Or.inr (upper.trans_le (h3d_up.trans retained)))
          obtain ⟨harp_lt, hpost⟩ := progress.resolve_left upper
          have hge_a : s'.arp_due.val ≤ s'.now.val := by
            have : ¬ (s'.now.val < s3d.arp_due.val) := fun h => hlt_a h
            rw [arpDue3d] at this; omega
          have hcond3 : s3d.addresses_len.val > 0 ∧
              ((∃ n ∈ s3d.neighbours.val, LinkEffect.isPending n.kept ∧ n.want = .Yes) ∨
                (s3d.now.val ≥ U64.max - 1 ∧
                  fictionet_layer_link.Link.free_place Mem s3d s3d.now = ok 8#usize)) := by
            obtain ⟨hpos, hunres | ⟨capacity, hfp8, hlt_m1⟩⟩ := hpost
            · refine ⟨by rw [addresses3d]; exact hpos, Or.inl ?_⟩
              rw [neighbours3d]; exact hunres
            · refine ⟨by rw [addresses3d]; exact hpos, Or.inr ⟨?_, ?_⟩⟩
              · rw [now3d]; by_contra hlt_n; exact absurd (hlt_m1 (by omega)) (by omega)
              · obtain ⟨index, read, bound, reusable, _⟩ := free_place_spec s3d s3d.now
                have atEnd : index.val = 8 := by
                  by_contra smaller
                  obtain ⟨row, found, eligible⟩ := reusable (by omega)
                  have member := List.mem_of_getElem? found
                  rw [neighbours3d] at member
                  have beforeClock : s3d.now = s1.now := by rw [now3d, hs'_f]
                  rw [beforeClock] at eligible
                  rcases eligible with freshSlot | old
                  · exact (capacity row member).1 freshSlot
                  · exact (capacity row member).2 old
                have eight : index = 8#usize := UScalar.eq_of_val_eq atEnd
                rwa [eight] at read
          have hs''_arp := request_header_busy_of_resolve4 inv3d
            (by rw [arpDue3d]; exact harp_lt) hreq_or_lt hcond3
          obtain ⟨_, s3', _, qFinal, request_header_post⟩ := request_header_spec inv3d
          have hreq' := request_header_post.run
          have inv3' := request_header_post.inv
          rw [hreq_or_lt, ok.injEq, Prod.mk.injEq] at hreq'; obtain ⟨-, rfl⟩ := hreq'
          exact hwake_of_arp s'' inv3'.owed_start_lt inv3'.owed_len_le hs''_arp
      · exfalso
        rcases hguard with ⟨s₀, hprep₀⟩ | hhd'
        · have hnow_le : min now.val (U64.max - 1) ≤ s.now.val := prepare_now_ge hprep₀
          have hnow1_eq : s1.now = s.now :=
            UScalar.eq_of_val_eq (by change now1.val = s.now.val; rw [hnow1_val]; omega)
          exact hcond1 hcond
        · obtain ⟨s'_ok, resolve4_post⟩ := resolve4_spec inv1 (core.num.U32.from_be_bytes a)
          have hres4' := resolve4_post.run
          have hs'_f := resolve4_post.frame
          have inv' := resolve4_post.inv
          rw [hres4, ok.injEq] at hres4'; subst hres4'
          obtain ⟨o', header_v4_post⟩ := header_v4_spec inv' rq a hhop
          have ho' := header_v4_post.run
          have hlater' := header_v4_post.later_case
          change LinkEffect.headerAnswer Mem s' rq = ok o' at ho'
          rw [hhd', ok.injEq] at ho'; subst ho'
          obtain ⟨hcond', -, -, -⟩ := hlater' rfl
          rw [hs'_f] at hcond'
          exact hcond1 hcond'
    · intro f heq now
      subst heq
      change LinkEffect.headerAnswer Mem s rq = _ at ho
      obtain ⟨esF, qF, hrunsF, hsilF, hclkF, hndF, invF, hfreshF, hstep⟩ : ∃ esF qF,
          Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) esF qF ∧
          (∀ e ∈ esF,
            LinkSilentUntimed c e) ∧
          qF.arp.clock = q.arp.clock ∧ qF.nd = q.nd ∧ StateInv c s qF ∧
          (∀ ea ∈ qF.arp.table, qF.arp.clock < ea.2 + c.station.timeout) ∧
          _root_.Link.Calls.Step c qF
            (.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)) qF := by
        cases (LinkEffect.header_effect Mem s rq _).mp ho with
        | disabledV6 dis =>
          obtain ⟨⟨_, h⟩, -⟩ := dis; rw [hhop] at h; cases h
        | tooLarge _ big =>
          rw [hhop] at big
          have hgt : c.deviceMtu < rq.bytes.val := by
            rw [inv.device_mtu_eq]
            change rq.bytes > s.device_mtu at big
            scalar_tac
          exact ⟨[], q, .nil rfl, by simp, rfl, rfl, inv, hfresh,
            ⟨Or.inl ⟨rfl, Or.inl ⟨by simp [a.property], hgt⟩⟩, rfl⟩⟩
        | v6 _ _ _ hop' _ => rw [hhop] at hop'; cases hop'
        | v4 _ _ hop' send =>
          rw [hhop] at hop'
          cases hop'
          obtain ⟨failure, readFailure, reflects⟩ := resolution_failed4_read s a
          have ⟨refusal, er, reason⟩ : f = .LocalNetwork ∧ Link.destination Mem s (.V4 a) = ok none ∧
              ((∃ row ∈ s.neighbours.val, row.kept = .Empty ∧
                row.address = core.num.U32.from_be_bytes a ∧ s.now.val < row.until.val) ∨
                s.addresses_len = 0#usize) := by
            cases send with
            | failed dest failed =>
              rw [readFailure] at failed
              cases Result.ok_injective failed
              exact ⟨rfl, dest, Or.inl (reflects.mp rfl)⟩
            | unaddressed dest failed unaddressed =>
              exact ⟨rfl, dest, Or.inr unaddressed⟩
          subst refusal
          obtain ⟨hne_bc, hne_mc, hnot_held⟩ := destination_v4_none_spec s a inv.nb_nodup inv.nb_used_bound inv.nb_hint_valid er
          have octets := bytes4_from_be_bytes a
          obtain ⟨esU, q1, forget⟩ := inv.forget_unkept (core.num.U32.from_be_bytes a)
            (fun m hm hmr hmu haddr => hnot_held m hm haddr ⟨hmr, hmu⟩) hfresh
          have hrunsU := forget.runs
          have hsilU := forget.quiet
          have hclkU := forget.clock_eq
          have haddrU := forget.addrs4_eq
          have hndU := forget.nd_eq
          have inv1 := forget.inv
          have hfresh1 := forget.fresh
          have hnone := forget.spa_ne
          have eligible : q1.addrs4 = [] ∨ q1.ArpCoolingDown (a.val.map _root_.Link.ofWire) := by
            rcases reason with cooling | absent
            · right
              rw [← octets]
              exact (inv1.arp_coolingDown_iff _).mpr cooling
            · left
              rw [haddrU]
              exact addrs4_nil inv (by simp [absent])
          have missing : ¬ ∃ ea ∈ q1.arp.table, ea.1.pro = _root_.Link.Eth.etherTypeIPv4 ∧
              ea.1.spa = a.val.map _root_.Link.ofWire := by
            rintro ⟨ea, member, _, value⟩
            exact hnone ea member (by rwa [octets])
          exact ⟨esU, q1, hrunsU, hsilU, hclkU, hndU, inv1, hfresh1,
            ⟨Or.inr (Or.inl ⟨rfl, by simp [a.property], hne_bc, hne_mc, missing, eligible⟩), rfl⟩⟩
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (esF ++ [ev]) qF :=
        runs_append hrunsF (runs_single hstep)
      have hbF : esF.flatMap (_root_.Link.Calls.rfc c).below = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).below_nil)
      have haF : esF.flatMap (_root_.Link.Calls.rfc c).above = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).above_nil)
      have huF : esF.flatMap (_root_.Link.Calls.rfc c).up = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).up_nil)
      have hdF : esF.flatMap (_root_.Link.Calls.rfc c).down = [] :=
        List.flatMap_eq_nil_iff.mpr (fun e he => (hsilF e he).down_nil)
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.request rq), .up (.never f)])
        (by rw [List.flatMap_append, hbF]; simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by rw [List.flatMap_append, haF]; simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by rw [List.flatMap_append, huF]; simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by rw [List.flatMap_append, hdF]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l (esF ++ [ev])
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
        rw [clock_eq_max hrun inv now]
        exact onTime_of_cleanAt hrun hrun_es inv invF hquiet (le_max_left _ _)
          (by rw [hclkF, inv.clock_eq]; exact le_max_left _ _)
          (fun hcl => cleanAt_of_nd_eq hcl (le_of_eq hclkF.symm)
            (by rw [hndF]; exact nd_with_missed_false hcl.1) (by rw [hndF]; exact hcl.1) rfl rfl)
      have hnodefF : ∀ e ∈ esF ++ [ev], ∀ t, e ≠ .deferred t := fun e he t heq => by
        subst heq
        rcases List.mem_append.mp he with h | h
        · have hb := (hsilF _ h).below_nil
          simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb
        · simp [ev] at h
      refine ⟨esF ++ [ev], ⟨qF, runs_append hrun hrun_es, hkept', invF, hsol, ⟨hcap, hfreshF⟩,
        Quiet.of_clean hrun_es inv hquiet (le_refl _)
          (fun e he t heq => by
            subst heq
            rcases List.mem_append.mp he with h | h
            · have hb := (hsilF _ h).below_nil
              simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb
            · simp [ev] at h)
          (fun hcl => cleanAt_of_nd_eq hcl (le_of_eq hclkF.symm)
            (by rw [hndF]; exact nd_with_missed_false hcl.1) (by rw [hndF]; exact hcl.1) rfl rfl),
        NsLate.of_runs hrun_es inv hlate (le_refl _) hnodefF,
        QuietNext.of_runs hrun hrun_es inv invF hqn (le_refl _) hnodefF⟩,
        at_of_time_eq (fun e he => ?_), hon⟩
      rcases List.mem_append.mp he with h | h
      · exact Or.inl (hsilF e h).time_eq
      · simp only [List.mem_singleton] at h; subst h
        left; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  | V6 a =>
    obtain ⟨o, header_v6_post⟩ := LinkLayerNdWire.header_v6_spec inv rq a hhop
    have ho := header_v6_post.run
    have hnow := header_v6_post.now
    have hlater := header_v6_post.later
    have hnever := header_v6_post.never
    refine ⟨o, ho, ?_, ?_, ?_⟩
    · intro hd heq
      subst heq
      obtain ⟨rfl, hle_mtu, -, -, -, -⟩ := hnow _ rfl
      have hmtu_le : s.nd.link_mtu.val ≤ c.station.deviceMtu := by
        rw [inv.station_device_mtu_eq]; exact inv.mtu_bounds.2
      refine ⟨by dsimp only; rw [h14]; omega, by dsimp only; rw [h60]; omega, ?_, fun f selected => ⟨f, by cases selected <;> rfl, fun now => hnow_devref _ now f⟩⟩
      intro now out hout_ge hout_eq
      obtain ⟨s1, out', es, q1, wrap_v6_full_post⟩ :=
        wrap_v6_full inv rq a hhop _ ho now out hout_ge hout_eq
      have hwr := wrap_v6_full_post.run
      have hlen' := wrap_v6_full_post.len_eq
      have hdrop := wrap_v6_full_post.drop_eq
      have hrun_es := wrap_v6_full_post.runs
      have hb_es := wrap_v6_full_post.below_nil
      have ha_es := wrap_v6_full_post.above_eq
      have hu_es := wrap_v6_full_post.up_nil
      have hd_es := wrap_v6_full_post.down_eq
      have ht_es := wrap_v6_full_post.time_ok
      have hclk1 := wrap_v6_full_post.clock_eq
      have inv1 := wrap_v6_full_post.inv
      have hcl1 := wrap_v6_full_post.clean
      have hsol1 : SolicitAtInv s1 := by
        have hw_rs : rsFields s1.nd = rsFields s.nd := by
          change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = ok (s1, out') at hwr
          unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Link.wrap_resolved at hwr
          rw [inv.medium] at hwr
          simp only [Std.bind_ok, hhop] at hwr
          obtain ⟨od, s_d, hdest, hwr⟩ := bind_pair_ok_elim hwr
          have hsd_eq : s_d = { s with medium := .Ethernet, neighbour_hint := s_d.neighbour_hint } := by
            unfold Link.destination_for_send at hdest
            obtain ⟨_, slot, -, hdest⟩ := bind_pair_ok_elim hdest
            split at hdest
            · obtain ⟨self1, hrem, hdest⟩ := bind_ok_elim hdest
              rw [ok.injEq, Prod.mk.injEq] at hdest
              have hf := ((LinkEffect.remember_neighbour_effect Mem _ self1 slot).mp hrem).frame
              rw [← hdest.2, hf]
            · rw [ok.injEq, Prod.mk.injEq] at hdest
              rw [← hdest.2]
          cases od with
          | none =>
            rw [ok.injEq, Prod.mk.injEq] at hwr
            rw [← hwr.1, hsd_eq]
          | some _ =>
            dsimp only at hwr
            rw [call_time_eq] at hwr
            have hsd_med : s_d.medium = .Ethernet := by rw [hsd_eq]
            rw [hsd_med] at hwr
            simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, lift, Std.bind_ok] at hwr
            obtain ⟨s2, hw6, hwr⟩ := bind_ok_elim hwr
            obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
            obtain ⟨_, -, hwr⟩ := bind_ok_elim hwr
            have result := Prod.mk.inj (Library.ok_inj hwr)
            rw [← result.1]
            have h1 := wrapping6_rs_eq hw6
            have h2 : s_d.nd = s.nd := by rw [hsd_eq]
            simpa [rsFields, h2] using h1
        exact solicitAtInv_of_rsFields hw_rs hsol
      have hpad_len : (Machines.Calls.pad MIN_FRAME.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) := by
        rw [Machines.Calls.pad_length, h60, inv.station_device_mtu_eq]
        change max 60 out'.length ≤ max 60 (14 + s.device_mtu.val)
        have := inv.mtu_bounds.2
        rw [hlen']; rw [h14] at hout_ge hout_eq; omega
      obtain ⟨es_all, _, finish_topRel_post⟩ :=
        finish_topRel (quiet := hquiet) (late := hlate) (qnext := hqn) hrun hkept inv hrun_es (now := now)
          (xs := [.above (.unit rq (out.val.drop HEADER.val)),
                  .down (.unit () (Machines.Calls.pad MIN_FRAME.val out'.val))])
          (by simpa [Machines.Calls.tookBelow] using hb_es)
          (by simpa [Machines.Calls.tookAbove, linkReading, readAddress, hhop, h14] using ha_es)
          (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, hu_es])
          (by rw [hd_es]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading, h60])
          ht_es inv1 hsol1 (LinkLayerResCap.wrap_preserves_resolution_capacity inv hcap hwr)
          hclk1 hcl1
      have hrel' := finish_topRel_post.rel
      have hat := finish_topRel_post.at_time
      have hon := finish_topRel_post.on_time
      have hnext : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es_all
          ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now + 1) := by
        rw [clock_eq_max hrun inv now]
        refine onTime_of_cleanAt hrun finish_topRel_post.runs inv finish_topRel_post.inv hquiet
          ((le_max_left _ _).trans (Nat.le_succ _)) ?_
          (fun hcl => finish_topRel_post.clean_from _ (hclk1.le.trans (Nat.le_succ _))
            (wrap_v6_full_post.clean_next hquiet hcl))
        rw [finish_topRel_post.inv.clock_eq, ← inv1.clock_eq, hclk1]
        exact Nat.le_succ _
      exact ⟨s1, out', es_all, hwr, hlen', by rw [h14]; exact hdrop, hpad_len, hrel', hat, hon, hnext⟩
    · intro hlat now s' hwant hguard
      subst hlat
      obtain ⟨-, hcond6⟩ := hlater rfl
      let now1 : U64 := if callNow now > s.now then callNow now else s.now
      let s1 : ArrayLink := { s with now := now1 }
      have hnow1_val : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
      have hle : s.now.val ≤ now1.val := by rw [hnow1_val]; exact le_max_left _ _
      have hs_eth : ({ s with medium := .Ethernet } : ArrayLink) = s := by
        have hm := inv.medium; cases s; simp only at hm; subst hm; rfl
      have hres6 : discovery.Link.resolve6 Mem s1 s1.now (core.num.U128.from_be_bytes a) = ok s' := by
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _ at hwant
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
        rw [inv.medium] at hwant
        simp only [Std.bind_ok, advance_spec, hhop, lift] at hwant
        have hs_m : { s with medium := Medium.Ethernet, now := now1 } = s1 := by
          have hm := inv.medium; cases s; simp only [s1] at *; rw [hm]
        change (if false = true then _ else discovery.Link.resolve6 Mem { s with medium := Medium.Ethernet, now := now1 } now1 (core.num.U128.from_be_bytes a)) = ok s' at hwant
        simp only [Bool.false_eq_true, ↓reduceIte, hs_m] at hwant
        exact hwant
      have inv1 : StateInv c s1 (q.at now1.val) := inv.tick now1 hle
      obtain ⟨s2, _, q2, resolve6_post⟩ :=
        deps.resolve6_spec inv1 (core.num.U128.from_be_bytes a)
      have hres6' := resolve6_post.run
      have inv2 := resolve6_post.inv
      have hs2_now := resolve6_post.now_eq
      have hbusy6 := resolve6_post.stale_fill
      rw [hres6, ok.injEq] at hres6'; subst hres6'
      have haddr_ne1 : core.num.U128.from_be_bytes a ≠ 1#u128 := by
        intro h1
        have ho_u := ho
        change LinkEffect.headerAnswer Mem s rq = ok .Later at ho_u
        cases (LinkEffect.header_effect Mem s rq _).mp ho_u with
        | v4 _ _ hop' _ => rw [hhop] at hop'; cases hop'
        | v6 _ _ _ hop' send =>
          rw [hhop] at hop'
          cases hop'
          cases send with
          | stale usable _ _ => exact usable (Or.inr h1)
          | waiting usable _ _ _ _ _ => exact usable (Or.inr h1)
      have hcond6_1 :
          (Link.stale_would_fill_active Mem s1 (.V6 a) = ok true ∧ activeCount s1.nd.cache.val = 7 ∧
            core.num.U128.from_be_bytes a ≠ 1#u128) ∨
          (Link.destination Mem s1 (.V6 a) = ok none ∧
            let addr := core.num.U128.from_be_bytes a
            addr ≠ 0#u128 ∧ addr ≠ 1#u128 ∧ addr.val / 2 ^ 120 ≠ 0xff ∧
            (s1.resolution_serial ≠ core.num.U64.MAX ∨ HasActiveOrTentative s1) ∧
            (∃ src, nd.Nd.assigned_source Mem s1.nd = ok src ∧
              (src ≠ 0#u128 ∨ nd.Nd.has_tentative Mem s1.nd = ok true))) :=
        hcond6.imp (fun h => ⟨h.1, h.2, haddr_ne1⟩) (fun h => by
          obtain ⟨dest, nonzero, nonloop, multicast, sources⟩ := h
          refine ⟨dest, nonzero, nonloop, multicast, ?_, sources⟩
          have header := ho
          change LinkEffect.headerAnswer Mem s rq = ok .Later at header
          cases (LinkEffect.header_effect Mem s rq _).mp header with
          | v4 _ _ hop _ => rw [hhop] at hop; cases hop
          | v6 _ _ _ hop send =>
            rw [hhop] at hop
            cases hop
            cases send with
            | stale _ resolved _ =>
              change Link.destination Mem s (.V6 a) = ok none at dest
              rw [dest] at resolved
              cases Library.ok_inj resolved
            | waiting _ _ _ room _ _ _ =>
              rcases room with space | ⟨token, tokenRead⟩
              · exact Or.inl space
              · obtain ⟨answer, answerRead, row⟩ := LinkEffect.resolving_v6_read s rq
                unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.resolving_v6 at answerRead
                rw [hhop] at answerRead
                simp only [lift, Std.bind_ok, tokenRead] at answerRead
                have answerEq : answer = some token := congrArg Prod.fst (Library.ok_inj answerRead).symm
                obtain ⟨address, index, socket, hopRead, _, within, slot, socketAddr, live, incomplete, _, _⟩ :=
                  row token answerEq
                have addrEq : address = a := by rw [hhop] at hopRead; cases hopRead; rfl
                subst address
                exact Or.inr (Or.inr (Or.inl
                  ⟨index.val, within, socket, slot, socketAddr ▸ nonzero, Or.inr ⟨live, Or.inl incomplete⟩⟩)))
      have hguard6 :
          (∃ s₀, linkLayer.prepare s₀ s1.now = ok (none, s1)) ∨
          (Link.stale_would_fill_active Mem s' (.V6 a) = ok true ∧ activeCount s'.nd.cache.val = 7) ∨
          Link.destination Mem s' (.V6 a) = ok none := by
        rcases hguard with ⟨s₀, hprep₀⟩ | hlat'
        · left
          have hnow_le : min now.val (U64.max - 1) ≤ s.now.val := prepare_now_ge hprep₀
          have hnow1_eq : now1 = s.now := UScalar.eq_of_val_eq (by rw [hnow1_val]; omega)
          have hs1_eq : s1 = s := by dsimp only [s1]; rw [hnow1_eq]
          rw [hs1_eq]
          exact ⟨s₀, prepare_at_output_now hprep₀⟩
        · obtain ⟨o', header_v6_post⟩ := LinkLayerNdWire.header_v6_spec inv2 rq a hhop
          have ho' := header_v6_post.run
          have hlater' := header_v6_post.later
          change LinkEffect.headerAnswer Mem s' rq = ok o' at ho'
          rw [hlat', ok.injEq] at ho'; subst ho'
          obtain ⟨-, hcond'⟩ := hlater' rfl
          rcases hcond' with hsf | hdst
          · exact Or.inr (Or.inl hsf)
          · exact Or.inr (Or.inr hdst.1)
      obtain ⟨hbusy_s', hprep_s'⟩ := hbusy6 a rfl hcond6_1 hguard6
      have hnow_le_s' : min now.val (U64.max - 1) ≤ s'.now.val := by rw [hs2_now, hnow1_val]; exact le_max_right _ _
      have hprep_eq := prepare_eq_at_now s' now hnow_le_s'
      refine ⟨?_, fun s'' hp => hprep_s' s'' (by rwa [← hprep_eq])⟩
      rcases hbusy_s' with hw | ⟨hd, s'', hp⟩
      · exact Or.inl hw
      · exact Or.inr ⟨hd, s'', by rwa [hprep_eq]⟩
    · intro f heq now
      subst heq
      have hstep := hnever f rfl
      let ev := _root_.Link.Calls.Ev.sendRefused (a.val.map _root_.Link.ofWire) rq.bytes.val (readSendRefusal f)
      have hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) [ev] q :=
        runs_single hstep
      have hkept' := kept_extend hrun hrun_es hkept
        (xs := [.above (.request rq), .up (.never f)])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading, readAddress, hhop])
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
        (by simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      have hon : Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l [ev]
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
        rw [clock_eq_max hrun inv now]
        exact onTime_of_cleanAt hrun hrun_es inv inv hquiet (le_max_left _ _)
          (by rw [inv.clock_eq]; exact le_max_left _ _) id
      exact ⟨[ev], ⟨q, runs_append hrun hrun_es, hkept', inv, hsol, ⟨hcap, hfresh⟩, hquiet, hlate, hqn⟩,
        at_of_time_eq (by simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps]), hon⟩

/-- The mutable header preserves the Link refinement while it records the hint. -/
theorem link_header_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (rq : fictionet_interface_packets.Frame U32) (hrel : TopRel c s l h) :
    ∃ o prepared, linkLayer.header s rq = ok (o, prepared) ∧ TopRel c prepared l h ∧
      linkLayer.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ max 60 (14 + c.station.deviceMtu) ∧ hd.least.val ≤ max 60 (14 + c.station.deviceMtu) ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          out.length - hd.len.val = rq.bytes.val →
          ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            (Machines.Calls.pad hd.least.val out'.val).length ≤ max 60 (14 + c.station.deviceMtu) ∧
            TopRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool), ∃ g,
            Machines.Calls.headerRefusal linkLayer prepared hd.len selected f = ok g ∧ ∀ now : U64,
          ∃ es, TopRel c prepared (l ++ es)
              (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want prepared now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ ∃ waiting, linkLayer.header s' rq = ok (.Later, waiting)) →
        Machines.Calls.Busy linkTakes s' now ∧
        ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        TopRel c prepared (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨answer, before, _⟩ := link_header_answer_spec deps rq hrel
  have read := (LinkEffect.header_effect Mem s rq answer).mp before
  obtain ⟨q, related⟩ := hrel
  obtain ⟨prepared, header, stable, frame, coh⟩ :=
    LinkLayerArp.header_from_run_stable s rq (LinkLayerArp.LinkCoherent.of_stateInv related.inv) answer read
  have stillRelated : TopRel c prepared l h := by
    refine ⟨q, related.runs, related.kept, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [frame]
      exact LinkLayerArp.stateInv_with_hint related.inv _ (by rwa [← frame])
    · rw [frame]
      exact related.solicit_at
    · rw [frame]
      exact related.cap_fresh
    · rw [frame]
      exact related.quiet
    · rw [frame]
      exact related.ns_late
    · rw [frame]
      exact related.quiet_next
  obtain ⟨answer', answerEq, nowCase, laterCase, neverCase⟩ := link_header_answer_spec deps rq stillRelated
  have same := LinkEffect.header_answer_of_ok Mem prepared prepared rq answer stable
  rw [same, ok.injEq] at answerEq
  subst answer'
  refine ⟨answer, prepared, header, stillRelated, stable, fun hd now => ?_, ?_, neverCase⟩
  · obtain ⟨len, least, sent, refused⟩ := nowCase hd now
    refine ⟨len, least, fun now out room size => ?_, refused⟩
    obtain ⟨s', out', es, ran, length, kept, wire, rel, at', on, -⟩ := sent now out room size
    exact ⟨s', out', es, ran, length, kept, wire, rel, at', on⟩
  intro later now wanted want condition
  have leave := LinkEffect.header_without_destination Mem s rq answer read (by
    intro hd h
    rw [later] at h
    cases h)
  rw [leave, ok.injEq, Prod.mk.injEq] at header
  obtain ⟨-, rfl⟩ := header
  apply laterCase later now wanted want
  rcases condition with empty | ⟨waiting, checked⟩
  · exact Or.inl empty
  · exact Or.inr (LinkEffect.header_answer_of_ok Mem wanted waiting rq .Later checked)

/-- A sent packet leaves nothing late, at the time of the call or the time after: the rules that
could still be met then before the packet can be met then after it. -/
theorem link_wrap_next_spec {c : _root_.Link.Calls.Config} (deps : TopDeps c)
    {s l h} (rq : fictionet_interface_packets.Frame U32) (hrel : TopRel c s l h)
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} {prepared : ArrayLink}
    (asked : linkLayer.header s rq = ok (.Now hd, prepared)) (now : U64) (out : Slice U8)
    (room : hd.len.val ≤ out.length) (size : out.length - hd.len.val = rq.bytes.val) :
    ∃ s' out' es, linkLayer.wrap prepared now rq out = ok (s', out') ∧
      TopRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
        .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now + 1) ((_root_.Link.Calls.rfc c).clock l now + 1) := by
  obtain ⟨answer, prepared', again, related, repeated, -⟩ := link_header_spec deps rq hrel
  rw [asked, ok.injEq, Prod.mk.injEq] at again
  obtain ⟨rfl, rfl⟩ := again
  obtain ⟨answer', read, sends, -⟩ := link_header_answer_spec deps rq related
  rw [LinkEffect.header_answer_of_ok Mem prepared prepared rq _ repeated, ok.injEq] at read
  subst read
  obtain ⟨-, -, sent, -⟩ := sends hd rfl
  obtain ⟨s', out', es, ran, -, -, -, rel, at', on, next⟩ := sent now out room size
  exact ⟨s', out', es, ran, rel, at', on, next⟩

end LinkLayerTop
