import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.ResCap.Preserve
import LinkLayer.Step.Nd.Wire
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.Deps.Takes
import LinkLayer.Top.Deps.TopDeps

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `a1_emit_core`, `a1_dad_parts`. -/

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
    ($config).neighbours6.val ≤ 8 ∧ ($config).routers6.val ≤ 2 ∧ ($config).destinations6.val ≤ 8 ∧ ($config).owed.val ≤ 8)

theorem emit_eq_at_now (s : ArrayLink) (now : U64) (hle : min now.val (U64.max - 1) ≤ s.now.val)
    (out : Slice U8) :
    linkLayer.emit s s.now out = linkLayer.emit s now out := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s s.now out =
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s now out
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
  rw [advance_spec, advance_spec]
  have h1 : ¬ (callNow now > s.now) := not_callNow_gt hle
  have h2 : ¬ (callNow s.now > s.now) := not_callNow_gt (Nat.min_le_left _ _)
  simp only [h1, h2, ↓reduceIte]

/-- What `a1_emit_core` gives about `s''`, `out'`, `es_w`, `q''`. -/
structure A1EmitCorePost (c : _root_.Link.Calls.Config) (s3 : ArrayLink) (q_r : _root_.Link.Calls.State) (now : U64) (len : Usize) (out : Slice U8) (s'' : ArrayLink) (out' : Aeneas.Std.Slice Aeneas.Std.U8) (es_w : List _root_.Link.Calls.Ev) (q'' : _root_.Link.Calls.State) : Prop where
  run : linkLayer.emit s3 now out = ok (s'', out')
  out_len : out'.length = len.val
  runs : Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) es_w q''
  below_nil : es_w.flatMap (_root_.Link.Calls.rfc c).below = []
  above_nil : es_w.flatMap (_root_.Link.Calls.rfc c).above = []
  up_nil : es_w.flatMap (_root_.Link.Calls.rfc c).up = []
  down_eq : es_w.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)]
  time_ok : (∀ e ∈ es_w, (_root_.Link.Calls.rfc c).time e = none ∨
      (_root_.Link.Calls.rfc c).time e = some (max s3.now.val (min now.val (U64.max - 1))))
  inv : StateInv c s'' q''
  solicit_inv : SolicitAtInv s''
  clock_eq : q''.arp.clock = max s3.now.val (min now.val (U64.max - 1))
  clean : (CleanAt c s3 q_r (max s3.now.val (min now.val (U64.max - 1))) → CleanAt c s'' q'' (max s3.now.val (min now.val (U64.max - 1))))
  frames_not_dad : ((¬ ∃ dad, discovery.Link.ready_dad Mem s3 s3.now = ok dad ∧ dad.val < s3.nd.own_len.val) →
      FramesNotDad c es_w)

/-- `emit` of the ready Neighbor Discovery frame at `s3` (`prepare`'s branch
A1), as one event of the reading; when no Duplicate Address Detection
solicitation is ready, that event is not one. -/
theorem a1_emit_core {c : _root_.Link.Calls.Config} {s3 : ArrayLink} {q_r : _root_.Link.Calls.State}
    {now : U64} {ready len : Usize} (inv_r : StateInv c s3 q_r) (hsol_r : SolicitAtInv s3)
    (hadv3 : fictionet_layer_link.Link.advance Mem s3 now = ok s3)
    (hready : discovery.Link.ready_owed_offset Mem s3 = ok ready) (hreq_eq : ready = s3.owed_len)
    (hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len) (hlen_pos : len > 0#usize)
    (hmax_s3 : max s3.now.val (min now.val (U64.max - 1)) = s3.now.val)
    (out : Slice U8) (hout_len : out.length = len.val) :
    ∃ s'' out' es_w q'', A1EmitCorePost c s3 q_r now len out s'' out' es_w q'' := by
  have hpos_v : 0 < len.val := hlen_pos
  obtain ⟨s'', out', ev, q'', write_nd_ready_post⟩ :=
    LinkLayerNdWire.write_nd_ready_spec inv_r out len hlen_s3 hpos_v hout_len
  have hwnr := write_nd_ready_post.run
  have hout'_len := write_nd_ready_post.out_len
  have hstep_nd := write_nd_ready_post.step
  have hbe := write_nd_ready_post.below_out
  have hae := write_nd_ready_post.above_out
  have hue := write_nd_ready_post.up_out
  have hde := write_nd_ready_post.down_out
  have hte := write_nd_ready_post.time
  have inv'' := write_nd_ready_post.inv
  have hsol'' : SolicitAtInv s'' := write_nd_ready_preserves_solicitAtInv hwnr hsol_r
  have hcl'' : CleanAt c s3 q_r s3.now.val → CleanAt c s'' q'' s3.now.val :=
    emit_frame_step_preserves_cleanAt hstep_nd hbe hae hue hde hte inv''
  have hemit : linkLayer.emit s3 now out = ok (s'', out') := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem s3 now out = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    rw [hadv3, Std.bind_ok, hready, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hreq_eq),
      hwnr, Std.bind_ok]
    simp
  refine ⟨s'', out', [ev], q'', { run := hemit,
                                  out_len := hout'_len,
                                  runs := runs_single hstep_nd,
                                  below_nil := by simp [hbe],
                                  above_nil := by simp [hae],
                                  up_nil := by simp [hue],
                                  down_eq := by simp [hde],
                                  time_ok := by intro e he; simp at he; subst he; exact Or.inr (by rw [hte, hmax_s3]),
                                  inv := inv'',
                                  solicit_inv := hsol'',
                                  clock_eq := by have := step_clock hstep_nd; rw [hte] at this; rw [this.2, hmax_s3],
                                  clean := by rw [hmax_s3]; exact hcl'',
                                  frames_not_dad := ?_ }⟩
  intro hndr e he _ t a opts ip icmp r w heq
  simp only [List.mem_singleton] at he
  subst he; subst heq
  have ht : t = s3.now.val := by
    simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hte; exact hte
  subst ht
  exact hndr (dad_ready_of_step inv_r hstep_nd)

/-- `prepare`'s branch A1 when a Duplicate Address Detection solicitation is
ready: `emit` sends it, and `unsent` refuses it without counting it. -/
theorem a1_dad_parts {c : _root_.Link.Calls.Config} {s3 : ArrayLink}
    {l es_all : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    {now : U64} {ready len dad : Usize}
    (hrel_h : TopRel c s3 (l ++ es_all) h)
    (hadv3 : fictionet_layer_link.Link.advance Mem s3 now = ok s3)
    (hready : discovery.Link.ready_owed_offset Mem s3 = ok ready) (hreq_eq : ready = s3.owed_len)
    (hlen_s3 : discovery.Link.nd_ready_len Mem s3 s3.now = ok len) (hlen_pos : len > 0#usize)
    (hnow_le : min now.val (U64.max - 1) ≤ s3.now.val)
    (hdad : discovery.Link.ready_dad Mem s3 s3.now = ok dad) (hdlt : dad.val < s3.nd.own_len.val) :
    (∀ out : Slice U8, out.length = len.val →
      ∃ s'' out' es', linkLayer.emit s3 now out = ok (s'', out') ∧ out'.length = len.val ∧
        TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit () out'.val)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', linkLayer.unsent s3 now f = ok s'' ∧
        TopRel c s'' (l ++ es_all ++ es')
          (h ++ [Machines.Calls.Ev.down (.request ()), Machines.Calls.Ev.unsent f]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) := by
  have hmax_s3 : max s3.now.val (min now.val (U64.max - 1)) = s3.now.val := Nat.max_eq_left hnow_le
  obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, hcap_r, -⟩ := hrel_h
  constructor
  · intro out hout_len
    obtain ⟨s'', out', es_w, q'', a1_emit_core_post⟩ :=
      a1_emit_core inv_r hsol_r hadv3 hready hreq_eq hlen_s3 hlen_pos hmax_s3 out hout_len
    have hemit := a1_emit_core_post.run
    have hout'_len := a1_emit_core_post.out_len
    have hrun_w := a1_emit_core_post.runs
    have hbw := a1_emit_core_post.below_nil
    have haw := a1_emit_core_post.above_nil
    have huw := a1_emit_core_post.up_nil
    have hdw := a1_emit_core_post.down_eq
    have htw := a1_emit_core_post.time_ok
    have inv'' := a1_emit_core_post.inv
    have hsol'' := a1_emit_core_post.solicit_inv
    have hclk'' := a1_emit_core_post.clock_eq
    have hcl'' := a1_emit_core_post.clean
    obtain ⟨es_em, _, finish_topRel_post⟩ :=
      finish_topRel hrun_r hkept_r inv_r hrun_w (now := now)
        (xs := [.down (.unit () out'.val)])
        (by simpa [Machines.Calls.tookBelow] using hbw)
        (by simpa [Machines.Calls.tookAbove] using haw)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huw])
        (by rw [hdw]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        htw inv'' hsol'' (LinkLayerResCap.emit_preserves_resolution_capacity hcap_r hemit)
        hclk'' hcl''
    have hrel'' := finish_topRel_post.rel
    have hat' := finish_topRel_post.at_time
    have hon' := finish_topRel_post.on_time
    exact ⟨s'', out', es_em, hemit, hout'_len, hrel'', hat', hon'⟩
  · intro f
    have hready' : discovery.Link.ready_owed_offset Mem s3 = ok s3.owed_len := by
      rw [hready, hreq_eq]
    obtain ⟨s_u, es_u, q_u, dad_unsent_post⟩ :=
      dad_unsent_spec inv_r hsol_r now hnow_le hready' dad hdad hdlt f
    have hun := dad_unsent_post.run
    have hrun_u := dad_unsent_post.runs
    have hbu := dad_unsent_post.below_eq
    have hau := dad_unsent_post.above_nil
    have huu := dad_unsent_post.up_nil
    have hdu := dad_unsent_post.down_eq
    have htu := dad_unsent_post.times
    have inv_u := dad_unsent_post.inv
    have hsol_u := dad_unsent_post.solicit_at
    have hclk_u := dad_unsent_post.clock_eq
    have hcl_u := dad_unsent_post.clean
    obtain ⟨es_all', _, finish_topRel_post⟩ :=
      finish_topRel hrun_r hkept_r inv_r hrun_u (now := now)
        (xs := [.down (.request ()), .unsent f])
        (by rw [hbu]; simp [Machines.Calls.tookBelow, linkReading])
        (by simpa [Machines.Calls.tookAbove] using hau)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huu])
        (by rw [hdu]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        (fun e he => Or.inr (by rw [htu e he, hmax_s3])) inv_u hsol_u
        (LinkLayerResCap.unsent_preserves_resolution_capacity inv_r hcap_r (show fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem s3 now f = ok s_u from hun))
        (by rw [hclk_u, hmax_s3]) (by rw [hmax_s3]; exact hcl_u)
    have hrel'' := finish_topRel_post.rel
    have hat' := finish_topRel_post.at_time
    have hon' := finish_topRel_post.on_time
    exact ⟨s_u, es_all', hun, hrel'', hat', hon'⟩

theorem arp_output_at {c : _root_.Link.Calls.Config}
    {emission : ArrayLink} {state : _root_.Link.Calls.State} (valid : StateInv c emission state)
    (now : U64) (heldClock : min now.val (U64.max - 1) ≤ emission.now.val)
    (ready : discovery.Link.ready_owed_offset Mem emission = ok emission.owed_len)
    (noNd : discovery.Link.nd_ready_len Mem emission emission.now = ok 0#usize)
    (recheck : Link.request_header Mem emission = ok (some ⟨MIN_FRAME, (), 0#usize⟩, emission)) :
    (∀ out, linkLayer.emit emission now out = Link.write_request Mem emission out) ∧
    (∀ (refusal : fictionet_interface_datagrams.SendRefusal) (scratch : Slice U8) back,
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := MIN_FRAME } = ok (scratch, back) →
      linkLayer.unsent emission now refusal =
        (do let (next, _) ← linkLayer.emit emission now scratch; ok next)) := by
  have noAdvance : Link.advance Mem emission now = ok emission := by
    rw [advance_spec, ite_eq_right (not_callNow_gt heldClock)]
  obtain ⟨length, dad, ns, _, rs, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec emission emission.now valid.own_len_le
  have dadRead := nd_ready_len_post.dad_run
  have nsRead := nd_ready_len_post.ns_run
  have rsRead := nd_ready_len_post.rs_run
  have lengthRead := nd_ready_len_post.len_run
  have readyIff := nd_ready_len_post.len_zero_iff
  rw [noNd, ok.injEq] at lengthRead
  subst length
  obtain ⟨noDad, noNs, noRs⟩ := readyIff.mp rfl
  have dadNone : ¬ dad < emission.nd.own_len := by
    intro h
    have below : dad.val < emission.nd.own_len.val := h
    omega
  have ndNoOutput (out : Slice U8) :
      discovery.Link.write_nd_ready Mem emission emission.now out = ok (false, emission, out) := by
    unfold discovery.Link.write_nd_ready
    rw [dadRead, Std.bind_ok, ite_eq_right dadNone, nsRead, Std.bind_ok]
    have cacheCount : nd.Nd.cache_len Mem emission.nd = ok 8#usize := by
      unfold nd.Nd.cache_len
      simp only [array_as_ref_eq, Std.bind_ok]
      congr 1
      exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, emission.nd.cache.property])
    have nsNone : ¬ ns < 8#usize := by
      intro h
      have below : ns.val < 8 := h
      omega
    rw [cacheCount, Std.bind_ok, ite_eq_right nsNone, rsRead, Std.bind_ok, noRs]
    rfl
  constructor
  · intro out
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem emission now out = _
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit
    rw [noAdvance, Std.bind_ok, ready, Std.bind_ok, ite_eq_left rfl, ndNoOutput, Std.bind_ok]
    rfl
  · intro refusal scratch back scratchRead
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent Mem emission now refusal = _
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
    rw [noAdvance, Std.bind_ok, ready, Std.bind_ok, ite_eq_left rfl, dadRead, Std.bind_ok, ite_eq_right dadNone]
    unfold Link.drop_unsent
    rw [ite_eq_left rfl, noNd, Std.bind_ok, ite_eq_right (by decide : ¬ 0#usize > 0#usize),
      recheck, Std.bind_ok]
    have fits : MIN_FRAME ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
      have size : (Slice.len (Array.repeat 96#usize 0#u8).to_slice).val = 96 := by
        simp [Slice.len, Array.val_to_slice, Array.repeat_val]
      have frameSize : MIN_FRAME.val = 60 := by simp [MIN_FRAME]
      change MIN_FRAME.val ≤ _
      rw [size, frameSize]
      decide
    simp only [uncurry_apply_pair, core.option.Option.is_some, Option.isSome_some,
      ↓reduceIte, lift, Std.bind_ok, ite_eq_left fits]
    rw [scratchRead, Std.bind_ok]
    simp only [uncurry_apply_pair]
    have clock := emit_eq_at_now emission now heldClock scratch
    change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem emission emission.now scratch =
      Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Mem emission now scratch at clock
    rw [clock]

theorem build_emit_unsent {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {h} {now : U64}
    {s' : ArrayLink} {es_all : List _root_.Link.Calls.Ev}
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hrel' : TopRel c s' (l ++ es_all) h)
    (hle96 : hd.len.val ≤ 96)
    (hunsent_via_emit : ∀ (f : fictionet_interface_datagrams.SendRefusal) (s_scr : Slice U8) (back : _),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := hd.len } = ok (s_scr, back) →
      ∀ s'' out', linkLayer.emit s' now s_scr = ok (s'', out') → linkLayer.unsent s' now f = ok s'')
    (hcore : ∀ (q_r : _root_.Link.Calls.State)
      (hrun_r : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c) (_root_.Link.Calls.Step c) (l ++ es_all) q_r)
      (inv_r : StateInv c s' q_r) (hsol_r : SolicitAtInv s')
      (hfresh_r : ∀ ea ∈ q_r.arp.table, q_r.arp.clock < ea.2 + c.station.timeout)
      (out : Slice U8), out.length = hd.len.val →
      ∃ s'' out' es_w q'',
        linkLayer.emit s' now out = ok (s'', out') ∧
        out'.length = hd.len.val ∧
        Machines.Rfc.Runs (fun x => x = q_r) (_root_.Link.Calls.Step c) es_w q'' ∧
        es_w.flatMap (_root_.Link.Calls.rfc c).below = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc c).above = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc c).up = [] ∧
        es_w.flatMap (_root_.Link.Calls.rfc c).down = [.frame (out'.val.map _root_.Link.ofWire)] ∧
        (∀ e ∈ es_w, (_root_.Link.Calls.rfc c).time e = none ∨
          (_root_.Link.Calls.rfc c).time e = some (max s'.now.val (min now.val (U64.max - 1)))) ∧
        StateInv c s'' q'' ∧ SolicitAtInv s'' ∧
        q''.arp.clock = max s'.now.val (min now.val (U64.max - 1)) ∧
        (CleanAt c s' q_r (max s'.now.val (min now.val (U64.max - 1))) → CleanAt c s'' q'' (max s'.now.val (min now.val (U64.max - 1)))) ∧
        FramesNotDad c es_w) :
    (∀ out : Slice U8, out.length = hd.len.val →
      ∃ s'' out' es', linkLayer.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
        TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.unit hd.requested out'.val)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) ∧
    (∀ f : fictionet_interface_datagrams.SendRefusal,
      ∃ s'' es', linkLayer.unsent s' now f = ok s'' ∧
        TopRel c s'' (l ++ es_all ++ es') (h ++ [Machines.Calls.Ev.down (.request hd.requested), Machines.Calls.Ev.unsent f]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es_all) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)
          ((_root_.Link.Calls.rfc c).clock (l ++ es_all) now)) := by
  obtain ⟨q_r, hrun_r, hkept_r, inv_r, hsol_r, hcap_r, hfresh_r⟩ := hrel'
  constructor
  · intro out hout_len
    obtain ⟨s'', out', es_w, q'', hemit, hout'_len, hrun_w, hbw, haw, huw, hdw, htw,
      inv'', hsol'', hclk'', hcl'', -⟩ := hcore q_r hrun_r inv_r hsol_r hfresh_r out hout_len
    obtain ⟨es_em, _, finish_topRel_post⟩ :=
      finish_topRel hrun_r hkept_r inv_r hrun_w (now := now)
        (xs := [.down (.unit hd.requested out'.val)])
        (by simpa [Machines.Calls.tookBelow] using hbw)
        (by simpa [Machines.Calls.tookAbove] using haw)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huw])
        (by rw [hdw]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        htw inv'' hsol'' (LinkLayerResCap.emit_preserves_resolution_capacity hcap_r hemit)
        hclk'' hcl''
    have hrel'' := finish_topRel_post.rel
    have hat' := finish_topRel_post.at_time
    have hon' := finish_topRel_post.on_time
    exact ⟨s'', out', es_em, hemit, hout'_len, hrel'', hat', hon'⟩
  · intro f
    obtain ⟨s_scr, back, hscr, hscr_len⟩ := scratch_slice_ok hd.len hle96
    obtain ⟨s'', out', es_w, q'', hemit, -, hrun_w, hbw, haw, huw, hdw, htw,
      inv'', hsol'', hclk'', hcl'', hnd_w⟩ := hcore q_r hrun_r inv_r hsol_r hfresh_r s_scr hscr_len
    have hun : linkLayer.unsent s' now f = ok s'' := hunsent_via_emit f s_scr back hscr s'' out' hemit
    obtain ⟨es_u, unsent_run_of_emit_run_post⟩ :=
      unsent_run_of_emit_run hrun_w hbw haw huw hdw htw hnd_w f
    have hrun_u := unsent_run_of_emit_run_post.runs
    have hbu := unsent_run_of_emit_run_post.below_eq
    have hau := unsent_run_of_emit_run_post.above_nil
    have huu := unsent_run_of_emit_run_post.up_nil
    have hdu := unsent_run_of_emit_run_post.down_eq
    have htu := unsent_run_of_emit_run_post.time_ok
    obtain ⟨es_all', _, finish_topRel_post⟩ :=
      finish_topRel hrun_r hkept_r inv_r hrun_u (now := now)
        (xs := [.down (.request hd.requested), .unsent f])
        (by rw [hbu]; simp [Machines.Calls.tookBelow, linkReading])
        (by simpa [Machines.Calls.tookAbove] using hau)
        (by simp [Machines.Calls.ups, List.filterMap, Machines.Calls.Ev.asUp, huu])
        (by rw [hdu]; simp [Machines.Calls.downs, List.filterMap, Machines.Calls.Ev.asDown, linkReading])
        htu inv'' hsol'' (LinkLayerResCap.emit_preserves_resolution_capacity hcap_r hemit)
        hclk'' hcl''
    have hrel'' := finish_topRel_post.rel
    have hat' := finish_topRel_post.at_time
    have hon' := finish_topRel_post.on_time
    exact ⟨s'', es_all', hun, hrel'', hat', hon'⟩

end LinkLayerTop
