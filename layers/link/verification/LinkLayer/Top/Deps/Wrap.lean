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
import LinkLayer.Lemmas.StationSend
import LinkLayer.Step.Nd.Core
import LinkLayer.Step.Nd.Wire
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.NdReady
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes
import LinkLayer.Record.Clause.Calls

/-! # Top-level RFC refinement proof for `Link<Arrays>`

This file: `wrap_v6_full`. -/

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

private theorem prepare_now_eq {s₀ s : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : linkLayer.prepare s₀ now = ok (o, s)) : s.now.val = max s₀.now.val (min now.val (U64.max - 1)) := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ now = ok (o, s) at h
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at h
  obtain ⟨s1, hadv, h⟩ := bind_ok_elim h
  have hnow1 : s1.now.val = max s₀.now.val (min now.val (U64.max - 1)) := by
    rw [advance_spec, ok.injEq] at hadv; rw [← hadv]
    exact advance_now_val s₀ now
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h2 : s2.now = s1.now := by
    split at hs2
    · exact (timers_now_solicit hs2).1
    · rw [ok.injEq] at hs2; rw [← hs2]
  obtain ⟨s3, hs3, h⟩ := bind_ok_elim h
  have h3 : s3.now = s2.now := by
    split at hs3
    · exact (prune_owed_now_solicit hs3).1
    · rw [ok.injEq] at hs3; rw [← hs3]
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  have h4 : s.now = s3.now := by
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := bind_ok_elim h
        split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        · obtain ⟨_, -, h⟩ := bind_ok_elim h
          split at h
          · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
          · have := request_header_now_eq h; exact this
      · split at h
        · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
        · exact request_header_now_eq h
    · obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      obtain ⟨_, -, h⟩ := bind_ok_elim h
      rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]
  rw [h4, h3, h2]; exact hnow1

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
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s₀ now = ok (o, s) at h
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare at h ⊢
  rw [hadv_eq]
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
  ipv6_encodes : _root_.Link.Nd.Ipv6Encodes q.nd.vars.linkMtu hop f.bytes r w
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
    (hhdr : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok (.Now hd))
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
      _root_.Link.Nd.Ipv6Encodes q1.nd.vars.linkMtu (ip6Of (core.num.U128.from_be_bytes a))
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
    (hipv6_enc : _root_.Link.Nd.Ipv6Encodes q1.nd.vars.linkMtu hop f.bytes r w)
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
  clean : (CleanAt c s q (max s.now.val (min now.val (U64.max - 1))) → CleanAt c s1 q1 (max s.now.val (min now.val (U64.max - 1))))

/-- Complete IPv6 `wrap` bridge wiring `LinkLayerNdWire.header_v6_spec` +
`LinkLayerNdCore.wrapping6_spec` + `LinkLayerNdWire.wrap_v6_eth_spec` + `CleanAt` preservation. -/
theorem wrap_v6_full {c : _root_.Link.Calls.Config}
    {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q)
    (rq : fictionet_interface_packets.Frame U32) (a : Std.Array U8 16#usize)
    (hhop : rq.next_hop = .V6 a)
    (hd : fictionet_core.layer.Header fictionet_interface_frames.Device)
    (hhdr : linkLayer.header s rq = ok (.Now hd))
    (now : U64) (out : Slice U8)
    (hout_ge : hd.len.val ≤ out.length) (hout_eq : out.length - hd.len.val = rq.bytes.val) :
    ∃ s1 out' es q1, WrapV6FullPost c s q rq a now out s1 out' es q1 := by
  obtain ⟨o, header_v6_post⟩ := LinkLayerNdWire.header_v6_spec inv rq a hhop
  have ho := header_v6_post.run
  have hnow := header_v6_post.now
  change linkLayer.header s rq = ok o at ho
  rw [hhdr, ok.injEq] at ho; subst ho
  obtain ⟨rfl, -, haddr_nz, hne1, ⟨toMac, hdst⟩, hnot_stale_fill⟩ := hnow _ rfl
  let addr := core.num.U128.from_be_bytes a
  have ha16 : a.val.length = 16 := a.property
  have hstale_active : ∀ nb ∈ s.nd.cache.val, nb.address = addr →
      (nb.entry.reach = .Stale ∨ nb.entry.reach = .Reachable) →
      activeCount s.nd.cache.val + 1 < 8 ∧ addr ≠ 1#u128 := by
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
  obtain ⟨s1, es_pre, q1, m, es_post, q', hwrap6, hrun_pre, hsil_pre, hq1_clk, hq1_en, hq1_pre,
      hm_at, hrun_post, hsil_post, inv'⟩ :=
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
      simp only [_root_.Link.ofWire, UInt8.toNat_ofNat] at hnat
      exact hnat
    exact (Std.Array.eq_iff s1.address s.address).mpr hval
  have hhdr_raw : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = ok (.Now _) := hhdr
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
                              clean := ?_ }⟩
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
  · intro hcl
    obtain ⟨hnm1, hnod1, hnd1, hm1⟩ := silentAt_runs_preserves_not_overdue hrun_pre hsil_pre
      hcl.1 hcl.2.1 (own_nodup_of_stateInv inv) (owedNsMatchesCache_of_stateInv inv)
    obtain ⟨hnm2, hnod2, hnd2, hm2⟩ := send6_preserves_not_overdue hstep_send hnm1 hnod1 hnd1 hm1
    obtain ⟨hnm3, hnod3, -, -⟩ := silentAt_runs_preserves_not_overdue hrun_post' hsil_post hnm2 hnod2 hnd2 hm2
    exact cleanAt_of_not_overdue inv' (le_of_eq hs1_now) hnm3 hnod3

theorem stateInv_with_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} {d : U64}
    (inv : StateInv c s q) (hdb : dueBound { s with due := d }) :
    StateInv c { s with due := d } q :=
  { inv with due_bound := hdb }

private theorem timers_due_max_of_next_due_max {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q' : _root_.Link.Calls.State} {now : U64}
    (inv' : StateInv c s' q')
    (ht : discovery.Link.timers Mem s now = ok s')
    (hd : discovery.Link.next_due Mem s' = ok core.num.U64.MAX) :
    s'.due = core.num.U64.MAX := by
  obtain ⟨hsol_max, hno_tent, hall_stale, hno_rtr⟩ :=
    (LinkLayerNdCore.next_due_eq_max_iff inv' hd).mp rfl
  unfold discovery.Link.timers at ht
  obtain ⟨_, -, ht⟩ := bind_ok_elim ht
  obtain ⟨p, -, ht⟩ := bind_ok_elim ht
  obtain ⟨n1, -, ht⟩ := bind_ok_elim ht
  obtain ⟨_, -, ht⟩ := bind_ok_elim ht
  obtain ⟨_, -, ht⟩ := bind_ok_elim ht
  obtain ⟨i33, -, ht⟩ := bind_ok_elim ht
  obtain ⟨i34, hi34, ht⟩ := bind_ok_elim ht
  rw [ok.injEq] at ht
  let s4_pre : ArrayLink := { LinkLayerNdCore.linkOfFields p with nd := { n1 with solicit_at := i33 } }
  have hnd_eq : s4_pre.nd = s'.nd := by rw [← ht]
  have hdue_eq : s'.due = i34 := by rw [← ht]
  have hown_le : s4_pre.nd.own_len.val ≤ 4 := by rw [hnd_eq]; exact inv'.own_len_le
  obtain ⟨d', hd', -, hwit⟩ := LinkLayerNdCore.next_due_spec s4_pre hown_le
  change discovery.Link.next_due Mem s4_pre = ok i34 at hi34
  rw [hi34, ok.injEq] at hd'; subst hd'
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
      rw [hcf.2.2.2.2.2.2.2.2.1 hnf]; simp [cacheDeadline, hrc]
    rw [hdl]; exact UScalar.eq_of_val_eq (by rw [hdl_val, u64_max_val])
  · rw [hnd_eq] at hn
    exact absurd (hall_stale n hn hnz).2 hwn
  · rw [hnd_eq] at hr; exact absurd (hno_rtr r hr) hnz

private theorem resolve6_now_eq_of_place_8_all_stale {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q) (addr : U128)
    (hpl : addr ≠ 0#u128 → nd.Nd.place Mem s.nd addr = ok 8#usize)
    (hr : discovery.Link.resolve6_now Mem s s.now addr = ok s')
    (hall_stale : ∀ n ∈ s'.nd.cache.val, n.address ≠ 0#u128 → n.entry.reach = .Stale) :
    s' = s := by
  unfold discovery.Link.resolve6_now at hr
  rw [(LinkLayerNdCore.is_multicast_spec addr).1, Std.bind_ok] at hr
  by_cases hskip : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
  · have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = true := by
      rcases hskip with h | h | h
      · simp only [h, decide_true, Bool.true_or]
      · simp only [h, decide_true, Bool.or_true, Bool.true_or]
      · have hd : decide (addr.val / 2 ^ 120 = 0xff) = true := decide_eq_true h
        simp only [hd, Bool.or_true]
    simp only [hcond, ↓reduceIte, ok.injEq] at hr
    exact hr.symm
  · push Not at hskip
    obtain ⟨hnz, hne1, hnm⟩ := hskip
    have hcond : (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff))) = false := by
      have hd0 : decide (addr = 0#u128) = false := decide_eq_false hnz
      have hd1 : decide (addr = 1#u128) = false := decide_eq_false hne1
      have hdm : decide (addr.val / 2 ^ 120 = 0xff) = false := decide_eq_false hnm
      simp only [hd0, hd1, hdm, Bool.or_self]
    have hclen : nd.Nd.cache_len Mem s.nd = ok 8#usize := by
      unfold nd.Nd.cache_len; simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
      congr 1
      exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s.nd.cache.property])
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hpl hnz, hclen, Std.bind_ok] at hr
    have hnot_lt : ¬ (8#usize < 8#usize) := by decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_lt)] at hr
    obtain ⟨src, -, hr⟩ := bind_ok_elim hr
    by_cases hsrc0 : src = 0#u128
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hsrc0), ok.injEq] at hr; exact hr.symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hsrc0)] at hr
      obtain ⟨bcr, -, hr⟩ := bind_ok_elim hr
      cases bcr with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hr; exact hr.symm
      | true =>
      simp only [↓reduceIte] at hr
      obtain ⟨ac, hac, hac_v⟩ := LinkLayerNdCore.active_count_spec s.nd
      rw [hac, Std.bind_ok] at hr
      have hac_lt : ac.val < 8 := by rw [hac_v.1]; exact inv.active_count_lt
      obtain ⟨ac1, hac1, hac1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := ac) (y := 1#usize) (by clear * - hac_lt; scalar_tac))
      rw [hac1, Std.bind_ok] at hr
      by_cases hge : ac1 >= 8#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hge), ok.injEq] at hr; exact hr.symm
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hge)] at hr
        have hact_lt : activeCount s.nd.cache.val + 1 < 8 := by
          have hnot_ge : ¬ (ac1.val ≥ 8) := fun h => hge h
          have h1v : (1#usize).val = 1 := rfl
          rw [← hac_v.1]; omega
        obtain ⟨v, victim_post⟩ := LinkLayerNdCore.victim_spec s.nd
        have hv := victim_post.run
        have hv_le := victim_post.idx_le
        have hv_lt := victim_post.found
        rw [hv, Std.bind_ok] at hr
        by_cases hv8 : v = 8#usize
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hv8), ok.injEq] at hr; exact hr.symm
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hv8)] at hr
          have hv_lt8 : v.val < 8 := by
            have : v.val ≠ 8 := fun e => hv8 (UScalar.eq_of_val_eq e)
            omega
          obtain ⟨nb_v, hnb_v_get, hnb_v_ok⟩ := hv_lt hv_lt8
          obtain ⟨b1, -, hr⟩ := bind_ok_elim hr
          let router : nd.IsRouter := if b1 then .Yes else .No
          have hrt : (if b1 = true then ok nd.IsRouter.Yes else ok nd.IsRouter.No) = ok router := by
            dsimp only [router]; split_ifs <;> rfl
          rw [hrt, Std.bind_ok] at hr
          let after1 : Option nd.Entry :=
            some { reach := .Incomplete, link := nd.NO_NEIGHBOUR6.entry.link, router := router }
          let acts : nd.Actions := { nd.NO_ACTIONS with solicit := .Multicast }
          have hnud : nd.nud_step none (nd.Event.Send router) = ok (after1, acts) := by
            dsimp only [after1, acts]; unfold nd.nud_step nd.soliciting
            simp [nd.NO_NEIGHBOUR6, nd.NO_ACTIONS, Std.bind_ok]
          rw [hnud, Std.bind_ok] at hr
          change discovery.Link.apply6 Mem s s.now addr after1 acts discovery.Confirmed.No = ok s' at hr
          have hno_cache : ∀ nb ∈ s.nd.cache.val, nb.address ≠ addr := by
            intro nb hnb ha
            obtain ⟨pl, place_post⟩ := LinkLayerNdCore.place_spec s.nd addr
            have hpl' := place_post.run
            have hpl_ne := place_post.no_dup
            rw [hpl hnz, ok.injEq] at hpl'; subst hpl'
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hnb
            have hj8 : j < 8 := by rw [s.nd.cache.property] at hj; exact hj
            exact hpl_ne hnz j hj8 _ (List.getElem?_eq_getElem hj) ha
          obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
          obtain ⟨s_ap, -, -, hap_ok, -, hap_post, -, -, -⟩ :=
            LinkLayerNdCore.apply6_spec inv addr after1 acts discovery.Confirmed.No m hm hnz hnm
              (fun _ _ _ => hne1)
              ⟨fun _ => ⟨_, rfl, rfl⟩, fun h => by cases h⟩
              (fun _ _ _ _ h => by cases h)
              (fun h => by simp [acts, nd.NO_ACTIONS] at h)
              (fun _ _ _ _ => hact_lt)
              (fun _ nb hnb ha => absurd ha (hno_cache nb hnb))
              (fun _ _ _ => ⟨nb_v, List.mem_of_getElem? hnb_v_get, hnb_v_ok⟩)
              false
              (fun _ row hrow ha _ => absurd ha (hno_cache row hrow))
          rw [hr, ok.injEq] at hap_ok; subst hap_ok
          obtain ⟨nb', hnb'_m, hnb'_a⟩ := hap_post.target_cache_exists _ rfl
          obtain ⟨en, hen, hnb'_e, -⟩ := hap_post.target_cache_entry nb' hnb'_m hnb'_a
          dsimp only [after1] at hen; cases hen
          have hst := hall_stale nb' hnb'_m (by rw [hnb'_a]; exact hnz)
          rw [hnb'_e] at hst; cases hst

private theorem prune_owed_loop0_eq_of_all_stale {c : _root_.Link.Calls.Config} :
    ∀ (m : Nat) {sa sb : ArrayLink} {qa : _root_.Link.Calls.State} (inv_a : StateInv c sa qa)
      (k : Usize), k.val ≤ sa.owed_len.val → sa.owed_len.val - k.val = m →
      discovery.Link.prune_owed_loop0 Mem sa sa.now 8#usize k = ok
        (sb.medium, sb.address, sb.addresses, sb.addresses_len, sb.ipv4_broadcasts,
         sb.neighbours, sb.keep_ms, sb.nd, sb.owed, sb.owed_start,
         sb.owed_len, sb.owed_up, sb.owed_up_start, sb.owed_up_len,
         sb.now, sb.due, sb.unheld_since, sb.arp_due) →
      (∀ n ∈ sb.nd.cache.val, n.address ≠ 0#u128 → n.entry.reach = .Stale) →
      sb = sa := by
  intro m; induction m with
  | zero =>
    intro sa sb qa inv_a k hk hm hloop _
    have hge : ¬ (k < sa.owed_len) := fun h => by have : k.val < sa.owed_len.val := h; omega
    rw [discovery.Link.prune_owed_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq] at hloop
    cases sa; cases sb
    simp only [Prod.mk.injEq] at hloop
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hloop
    rfl
  | succ m ih =>
    intro sa sb qa inv_a k hk hm hloop hall_stale
    have hk_lt : k.val < sa.owed_len.val := by omega
    have hlt : k < sa.owed_len := hk_lt
    have hk8 : k.val < 8 := by have := inv_a.owed_len_le; omega
    have hloop_u := hloop
    rw [discovery.Link.prune_owed_loop0, ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hloop_u
    obtain ⟨idx, hidx, hidx_lt⟩ : ∃ idx : Usize, ring_at sa.owed_start k 8#usize = ok idx ∧ idx.val < 8 := by
      unfold ring_at
      have hst_lt := inv_a.owed_start_lt
      obtain ⟨s_add, hs_add, hs_addv⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := sa.owed_start) (y := k) (by clear * - hst_lt hk8; scalar_tac))
      rw [hs_add, Std.bind_ok]
      by_cases hc : s_add >= 8#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have hge8 : 8 ≤ s_add.val := hc
        have h8v : (8#usize).val = 8 := rfl
        obtain ⟨d, hd, hdv⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s_add) (y := 8#usize) (by omega))
        exact ⟨d, hd, by omega⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        have hlt8 : s_add.val < 8 := by have : ¬ (8 ≤ s_add.val) := fun h => hc h; omega
        exact ⟨s_add, rfl, hlt8⟩
    rw [hidx, Std.bind_ok] at hloop_u
    simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok] at hloop_u
    obtain ⟨item, hitem, -⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec sa.owed.to_slice idx
        (by simp [Slice.length, Array.val_to_slice, sa.owed.property]; exact hidx_lt))
    rw [hitem, Std.bind_ok] at hloop_u
    obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := k) (y := 1#usize) (by clear * - hk8; scalar_tac))
    have hk1_val : k1.val = k.val + 1 := by have h1v : (1#usize).val = 1 := rfl; omega
    cases item with
    | Arp a =>
      simp only [Std.bind_ok, hk1] at hloop_u
      exact ih inv_a k1 (by omega) (by omega) hloop_u hall_stale
    | Nd out =>
      dsimp only at hloop_u
      obtain ⟨oen, hoen, hoen_eq⟩ := LinkLayerNdCore.entry_eq_cache inv_a out.destination
      rw [hoen, Std.bind_ok] at hloop_u
      by_cases hcond : ((out.destination != nd.ALL_NODES) && core.option.Option.is_none oen) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hloop_u
        obtain ⟨sa1, _, qa1, resolve6_now_post⟩ :=
          LinkLayerNdCore.resolve6_now_spec inv_a out.destination
        have hr6 := resolve6_now_post.run
        have hnow1 := resolve6_now_post.now_eq
        have holen1 := resolve6_now_post.owed_len_eq
        have inv_a1 := resolve6_now_post.inv
        rw [hr6, Std.bind_ok, hk1, Std.bind_ok] at hloop_u
        have hsb_sa1 : sb = sa1 :=
          ih inv_a1 k1 (by rw [holen1]; omega) (by rw [holen1]; omega) (by rw [hnow1]; exact hloop_u) hall_stale
        have hoen_none : oen = none := by
          simp only [Bool.and_eq_true] at hcond
          cases oen with
          | none => rfl
          | some _ => simp [core.option.Option.is_none] at hcond
        have hsa1_sa : sa1 = sa := by
          by_cases hnz : out.destination = 0#u128
          · exact resolve6_now_eq_of_place_8_all_stale inv_a out.destination
              (fun h => absurd hnz h) hr6 (hsb_sa1 ▸ hall_stale)
          · obtain ⟨pl, place_post⟩ := LinkLayerNdCore.place_spec sa.nd out.destination
            have hpl_ok := place_post.run
            have hpl_le := place_post.idx_le
            have hpl_lt := place_post.found
            have hpl_ne := place_post.no_dup
            by_cases hlt8 : pl.val < 8
            · have hcf := LinkLayerNdCore.cache_find_iff_place sa.nd out.destination pl hpl_le
                (fun h => absurd h hnz) hpl_lt hpl_ne
              rw [ite_eq_left_of_eq_true _ _ (eq_true hlt8)] at hcf
              obtain ⟨-, nb', hnb', hnb'_addr⟩ := hpl_lt hlt8
              have hq_c := inv_a.cache_eq (ip6Of out.destination)
              rw [hcf, hnb'] at hq_c
              rw [hoen_none] at hoen_eq
              rw [← hoen_eq] at hq_c
              have hnb'_fl : nb'.failed = true := by
                cases hfl : nb'.failed with
                | true => rfl
                | false => simp [hfl] at hq_c
              have hnb'_inc : nb'.entry.reach = .Incomplete :=
                (inv_a.cache_failed nb' (List.mem_of_getElem? hnb') (hnb'_addr ▸ hnz) hnb'_fl).1
              have hclen : nd.Nd.cache_len Mem sa.nd = ok 8#usize := by
                unfold nd.Nd.cache_len; simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok]
                congr 1
                exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, sa.nd.cache.property])
              have hr6_u := hr6
              unfold discovery.Link.resolve6_now at hr6_u
              rw [(LinkLayerNdCore.is_multicast_spec out.destination).1, Std.bind_ok] at hr6_u
              by_cases hskip : (((decide (out.destination = 0#u128) || decide (out.destination = 1#u128)) ||
                  decide (out.destination.val / 2 ^ 120 = 0xff))) = true
              · simp only [hskip, ↓reduceIte, ok.injEq] at hr6_u; exact hr6_u.symm
              · simp only [hskip, ↓reduceIte, hpl_ok, hclen, Std.bind_ok] at hr6_u
                have hpl_u : pl < 8#usize := hlt8
                rw [ite_eq_left_of_eq_true _ _ (eq_true hpl_u)] at hr6_u
                simp only [mem_cache_ref, array_as_ref_eq, Std.bind_ok] at hr6_u
                obtain ⟨nb'', hnb''_idx, hnb''_eq⟩ := LinkStationSend.ok_of_spec
                  (Slice.index_usize_spec sa.nd.cache.to_slice pl
                    (by simp [Slice.length, Array.val_to_slice, sa.nd.cache.property]; exact hlt8))
                have hnb''_is : nb'' = nb' := by
                  simp only [Array.val_to_slice] at hnb''_eq
                  have hlt_c : pl.val < sa.nd.cache.val.length := by rw [sa.nd.cache.property]; exact hlt8
                  rw [List.getElem?_eq_getElem hlt_c, Option.some.injEq] at hnb'
                  exact hnb''_eq.trans hnb'
                rw [hnb''_idx, Std.bind_ok, hnb''_is, hnb'_inc] at hr6_u
                obtain ⟨ac, hac, hac_v⟩ := LinkLayerNdCore.active_count_spec sa.nd
                have hac_lt : ac.val < 8 := by rw [hac_v.1]; exact inv_a.active_count_lt
                obtain ⟨ac1, hac1, -⟩ := LinkStationSend.ok_of_spec
                  (Usize.add_spec (x := ac) (y := 1#usize) (by clear * - hac_lt; scalar_tac))
                simp only [Std.bind_ok, hac, hac1, hclen, Bool.false_and, Bool.false_eq_true,
                  ↓reduceIte, ok.injEq] at hr6_u
                exact hr6_u.symm
            · have hpl_eq8 : pl = 8#usize := UScalar.eq_of_val_eq (by change pl.val = 8; omega)
              exact resolve6_now_eq_of_place_8_all_stale inv_a out.destination
                (fun _ => hpl_eq8 ▸ hpl_ok) hr6 (hsb_sa1 ▸ hall_stale)
        exact hsb_sa1.trans hsa1_sa
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Std.bind_ok, hk1, Std.bind_ok] at hloop_u
        exact ih inv_a k1 (by omega) (by omega) hloop_u hall_stale

theorem prune_owed_due_max_of_next_due_max {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s')
    (hge : s'.due.val ≤ s'.now.val)
    (hd : discovery.Link.next_due Mem s' = ok core.num.U64.MAX) :
    s'.due = core.num.U64.MAX := by
  unfold discovery.Link.prune_owed at hpr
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
  have hnoexp2 := expire_anycast_owed_post.anycast_fresh
  have inv2 := expire_anycast_owed_post.inv
  rw [← hnow1, hexp, Std.bind_ok] at hpr
  simp only [mem_owed_ref, array_as_ref_eq, Std.bind_ok] at hpr
  have hlen8 : s2.owed.to_slice.len = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s2.owed.property])
  rw [hlen8] at hpr
  have hs2_now : s2.now = s1.now := by rw [hs2_eq]
  obtain ⟨s3, _, q3, prune_owed_loop0_post⟩ :=
    LinkLayerNdCore.prune_owed_loop0_spec s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
  have hloop0 := prune_owed_loop0_post.run
  have hs3_now := prune_owed_loop0_post.now_eq
  have hs3_ow := prune_owed_loop0_post.owed_eq
  have hs3_ost := prune_owed_loop0_post.owed_start_eq
  have hs3_olen := prune_owed_loop0_post.owed_len_eq
  have hloop0_f := prune_owed_loop0_post.fields_kept
  have inv3 := prune_owed_loop0_post.inv
  rw [← hs2_now, hloop0, Std.bind_ok] at hpr
  have hnoexp3 : ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 → s3.now.val < t0.val + 1001 := by
    rw [hs3_ow, hs3_ost, hs3_olen, hs3_now, hs2_now]; exact hnoexp2
  have hmax_cache3 : s3.due = core.num.U64.MAX → s3.owed_up_len = 0#usize →
      ∀ out ∈ owedNds (ringElems s3.owed.val s3.owed_start.val s3.owed_len.val 8),
        out.destination ≠ nd.ALL_NODES →
        ∃ n ∈ s3.nd.cache.val, n.address ≠ 0#u128 ∧ n.address = out.destination := by
    intro hmax quiet out hout hne_all
    obtain ⟨hs3_s2, hhit⟩ := hloop0_f.2.2.2.2.2.2.2.2.2 hmax
    rw [hs3_s2] at hout ⊢
    exact hhit quiet out (by simpa using hout) hne_all
  obtain ⟨s4, -, q4, hloop1, -, -, hs4_eq, -, -, -, -, inv4⟩ :=
    LinkLayerNdCore.prune_owed_loop1_spec (2 * s3.owed_len.val) inv3 0#usize (Nat.zero_le _) (by simp)
      hnoexp3 hmax_cache3 (by intro _ h; simp at h)
  simp only [uncurry_apply_pair] at hpr
  rw [hloop1, Std.bind_ok, ok.injEq] at hpr
  have hs4_eq_s' : s4 = s' := hs4_eq.trans hpr
  subst hs4_eq_s'
  obtain ⟨hsol_max, hno_tent, hall_stale, hno_rtr⟩ :=
    (LinkLayerNdCore.next_due_eq_max_iff inv4 hd).mp rfl
  have hs'_nd3 : s4.nd = s3.nd := by rw [hs4_eq]
  have hs'_due3 : s4.due = s3.due := by rw [hs4_eq]
  have hs'_now3 : s4.now = s3.now := by rw [hs4_eq]
  have hs3_eq_s2 : s3 = s2 :=
    prune_owed_loop0_eq_of_all_stale s2.owed_len.val inv2 0#usize (Nat.zero_le _) (by simp)
      hloop0 (fun n hn hnz => (hall_stale n (hs'_nd3 ▸ hn) hnz).1)
  have hs'_nd1 : s4.nd = s1.nd := by rw [hs'_nd3, hs3_eq_s2, hs2_eq]
  have hs'_due1 : s4.due = s1.due := by rw [hs'_due3, hs3_eq_s2, hs2_eq]
  have hs'_now1 : s4.now = s1.now := by rw [hs'_now3, hs3_eq_s2, hs2_eq]
  rcases htm_or_lt with htm | hlt
  · obtain ⟨d1, hd1, -, -⟩ := LinkLayerNdCore.next_due_spec s1 inv1.own_len_le
    have hd1_max : d1 = core.num.U64.MAX :=
      (LinkLayerNdCore.next_due_eq_max_iff inv1 hd1).mpr
        ⟨hs'_nd1 ▸ hsol_max, hs'_nd1 ▸ hno_tent, hs'_nd1 ▸ hall_stale, hs'_nd1 ▸ hno_rtr⟩
    rw [hs'_due1]
    exact timers_due_max_of_next_due_max inv1 htm (hd1_max ▸ hd1)
  · rw [hs'_due1, hs'_now1] at hge; omega

end LinkLayerTop
