import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.SilentAt.Station
import LinkLayer.Top.Deps.SilentAt.Small
import LinkLayer.Top.Deps.SilentAt.Collect
import LinkLayer.Top.Deps.SilentAt.DropNa
import LinkLayer.Top.Deps.SilentAt.NsUnsendable
import LinkLayer.Top.Deps.SilentAt.DadEnd
import LinkLayer.Top.Deps.SilentAt.Nud
import LinkLayer.Top.Deps.SilentAt.Resolve
import LinkLayer.Top.Deps.SilentAt.Age
import LinkLayer.Effect.Constants

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `silentAt_step_preserves_not_overdue`. -/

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

/-- Every `SilentAt c t` step preserves `missedDeadline = false ∧ ¬ Overdue c t ∧
(q.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q.nd`. -/
theorem silentAt_step_preserves_not_overdue {c : _root_.Link.Calls.Config} {t : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hstep : _root_.Link.Calls.Step c q e q')
    (hsil : LinkLayerNdCore.SilentAt c t e)
    (hnm : q.nd.missedDeadline = false) (hnod : ¬ Late c q.nd t)
    (hnd_own : (q.nd.own.map (·.address)).Nodup)
    (hmatch : OwedNsMatchesCache q.nd) :
    q'.nd.missedDeadline = false ∧ ¬ Late c q'.nd t ∧
      (q'.nd.own.map (·.address)).Nodup ∧ OwedNsMatchesCache q'.nd := by
  cases e with
  | station se =>
    exact silentAt_step_preserves_not_overdue_station hstep hsil hnm hnod hnd_own hmatch
  | tick t0 =>
    exact silentAt_step_preserves_not_overdue_tick hstep hsil hnm hnod hnd_own hmatch
  | arpResolutionFailed _ =>
    exact silentAt_step_preserves_not_overdue_arpResolutionFailed hstep hsil hnm hnod hnd_own hmatch
  | collectDest d =>
    exact silentAt_step_preserves_not_overdue_collectDest hstep hsil hnm hnod hnd_own hmatch
  | collect t0 a =>
    exact silentAt_step_preserves_not_overdue_collect hstep hsil hnm hnod hnd_own hmatch
  | evict t0 cl a =>
    exact silentAt_step_preserves_not_overdue_evict hstep hsil hnm hnod hnd_own hmatch
  | retargetNa sol mac =>
    exact silentAt_step_preserves_not_overdue_retargetNa hstep hsil hnm hnod hnd_own hmatch
  | collectRouter t0 a =>
    exact silentAt_step_preserves_not_overdue_collectRouter hstep hsil hnm hnod hnd_own hmatch
  | routerExpires t0 a =>
    exact silentAt_step_preserves_not_overdue_routerExpires hstep hsil hnm hnod hnd_own hmatch
  | dropUnresolvedNa t0 sol =>
    exact silentAt_step_preserves_not_overdue_dropUnresolvedNa hstep hsil hnm hnod hnd_own hmatch
  | expireUnresolvedAnycastNa t0 sol =>
    exact silentAt_step_preserves_not_overdue_expireUnresolvedAnycastNa hstep hsil hnm hnod hnd_own hmatch
  | nsUnsendable t0 target act =>
    exact silentAt_step_preserves_not_overdue_nsUnsendable hstep hsil hnm hnod hnd_own hmatch
  | nsEnds t0 target =>
    have clock : t0 = t := by
      rcases hsil.time_eq with untimed | timed
      · cases untimed
      · exact Option.some.inj timed
    subst t0
    obtain ⟨m, en, step⟩ := LinkStep.nsEnds_iff.mp hstep
    have missed := silentAt_step_preserves_not_overdue_missed hnm hnod m step.missed
    obtain rfl := step.next
    refine ⟨missed, fun late => hnod (overdue_after_collect (m := m) late), hnd_own, ?_⟩
    intro a act owed
    simp only [_root_.Link.Calls.NdState.setEntry, List.mem_filter] at owed
    obtain ⟨entry, row, matching⟩ := hmatch a act owed.1
    have other : a ≠ target := by
      rintro rfl
      simp at owed
    exact ⟨entry, by simpa [_root_.Link.Calls.NdState.setEntry, other] using row, matching⟩
  | dadEnd t0 a =>
    exact silentAt_step_preserves_not_overdue_dadEnd hstep hsil hnm hnod hnd_own hmatch
  | nud t0 a ev _ =>
    exact silentAt_step_preserves_not_overdue_nud hstep hsil hnm hnod hnd_own hmatch
  | resolve t0 a =>
    exact silentAt_step_preserves_not_overdue_resolve hstep hsil hnm hnod hnd_own hmatch
  | age t0 own' reports =>
    exact silentAt_step_preserves_not_overdue_age hstep hsil hnm hnod hnd_own hmatch
  | ipv6DisabledDrop _ _ | nd _ _ _ _ _ _ _ _ | deviceRefusedSend _ _ _ | deviceRefusedOwn _ _ | bareIpIn _ _
  | deferred _ =>
    cases hsil.below_nil
  | send6 _ _ _ _ _ | address4 _ | request _ _ _ _ | confirm _ _ | queryReport _ _
  | queryParameters _ | sendRefused _ _ _ =>
    cases hsil.above_nil
  | up _ _ =>
    cases hsil.up_nil
  | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | dadNs _ _ _ _ _ _ _ | rs _ _ _ _ _ _ | bareIpOut _ =>
    cases hsil.down_nil

end LinkLayerTop
