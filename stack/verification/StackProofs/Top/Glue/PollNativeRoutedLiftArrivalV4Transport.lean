import StackProofs.Top.Glue.PollNativeRoutedLiftArrival

/-! Exact native IPv4 upper transport delivery on the routed IP relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem transportBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

/-- Actual native whole IPv4 transport delivery, preserving the entire
reached routed IP state and its exact packet and upper observations. -/
theorem ipNativeRoutedAt_arrive_v4_transport_up
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (header : fictionet_proto_ip.ipv4.Header)
    (taken : v4.taken_ingress p = ok (some header)) (info : TakenPost p header)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (transport : v4Protocol (wire p.val) ≠ 1) :
    let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
    ∃ dg specific interfaces,
      let up : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport header.protocol dg)
      let a : layer.Arrival _ fictionet_interface_packets.Taken := .Up up
      let out : FictionetSpec.Ip.Host.Upward := .transport (v4Protocol (wire p.val))
        (received4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link) specific interfaces)
      let ev := IpNativeRoutedEv.evolved (.normal (.recv4 (wire p.val) (castOf link) out))
      (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s) ∧
      Received4Read c e4 e6 st.groups4 st.groups6 (wire p.val) link dg specific interfaces ∧
      ReadUp4 up (.upward out) ∧
      wire dg.packet.val = datagram4 (wire p.val) ∧ 0 < dg.packet.length ∧
      byteAt (wire dg.packet.val) 0 / 16 = 4 ∧
      IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [ev])
        (h ++ .below (.Packet (.Ipv4 p link)) :: answer a) st ∧
      r.At (r.clock l now) [ev] ∧ OnTime r l [ev] (r.clock l now) (r.clock l now) := by
  dsimp only
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let cfg := hostOf c e4 e6 st.groups4 st.groups6
  have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have cfg1280 := atSt.inv.cfgOk.toConfigOkWithMtu1280
  obtain ⟨addresses, read, bound, same⟩ := atSt.inv.addr4
  obtain ⟨wellFormed, clean, _, _, head, total, tos, _, _, more, offset, _, protocol, src, dst⟩ :=
    info
  obtain ⟨cast, classRun, castEq⟩ := ok_of_spec
    (addressed4_spec (ipMem R MB) { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 cfg1280 s.host
      addresses read bound same atSt.inv.groups4Len atSt.inv.groups4Take
      (by rw [atSt.inv.cfgEq]; exact atSt.inv.anyIpOff) (by rw [atSt.inv.cfgEq])
      header.source header.destination link)
  have castSpec := addressed4_iff_spec { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6 cfg1280
    (wire p.val) wellFormed.1 header.source header.destination src dst link
  rw [← castEq] at castSpec
  have addressed1280 :=
    (hostOf_with_mtu_addressed4 c 1280#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)).mpr addressed
  have nonAcquiring : cast ≠ .Acquiring := by rw [castEq]; split_ifs <;> cases link <;> nofun
  have nonNot := castSpec.1.mpr addressed1280
  have noFrag : (header.more_fragments || (header.fragment_offset != 0#u16)) = false := by
    have noneMore := more.trans whole.1
    have zero : header.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (offset.trans whole.2)
    simp [noneMore, zero]
  have nonIcmp : header.protocol ≠ v4.ICMP := by
    intro icmp
    apply transport
    rw [← protocol, icmp]
    unfold v4.ICMP
    rfl
  have bounded : header.total_len.val ≤ p.length := by
    rw [total]
    exact wellFormed.fields.total_le_len.trans (wire_length p.val).le
  obtain ⟨packet, trim, packetVal, _⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
        { «end» := header.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 header.total_len.val ∧ sl.length = header.total_len.val ⦄ by
    step as ⟨sl, slVal, slLen⟩; exact ⟨slVal, slLen⟩)
  have packetWire : wire packet.val = datagram4 (wire p.val) := by
    rw [packetVal, total]; unfold datagram4; simp [List.slice, wire_take]
  obtain ⟨dg, delivery⟩ := datagram_spec (ipMem R MB) { c with mtu := 1280#usize } e4 e6 st.groups4 st.groups6
    cfg1280 s.host addresses read bound same header cast link packet (wire p.val) wellFormed whole
    transport packetWire head total src dst tos nonNot nonAcquiring addressed1280 castSpec.2.1 castSpec.2.2.1
  obtain ⟨specific, interfaces, readback576⟩ := delivery.received
  have readback : Received4Read c e4 e6 st.groups4 st.groups6 (wire p.val) link dg specific interfaces := by
    obtain ⟨specificDest, interfaceAddresses, reads⟩ := readback576
    exact ⟨specificDest, interfaceAddresses, reads⟩
  let up : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport header.protocol dg)
  let a : layer.Arrival _ fictionet_interface_packets.Taken := .Up up
  let record := received4 cfg (wire p.val) (castOf link) specific interfaces
  let out : FictionetSpec.Ip.Host.Upward := .transport (v4Protocol (wire p.val)) record
  let ev : IpNativeRoutedEv := .evolved (.normal (.recv4 (wire p.val) (castOf link) out))
  have ran : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s) := by
    dsimp only [ipTakes]
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    rw [call_time_eq, bind_ok]
    dsimp only
    unfold v4.arrive
    rw [taken, bind_ok]
    dsimp only
    rw [classRun, bind_ok]
    refine transportBind (match_cast_not cast nonNot) ?_
    simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, noFrag, bind_ok]
    unfold v4.deliver
    simp only [nonIcmp, ↓reduceIte, trim, bind_ok, delivery.run]
    rfl
  have step : Whole.Step cfg ipChoices st.q (.recv4 (wire p.val) (castOf link) out) st.q :=
    ⟨Or.inl ⟨taken_source_route_allowed taken, Or.inl (Recv4TransportFields.spec {
      accepted := ⟨wellFormed, whole, addressed, clean⟩, protocol_eq := rfl, protocol_ne_icmp := transport
      upper := by simp [cfg, hostOf, RfcFormIpReading.ipHostOf, transport]
      dest_spec := specific, interfaces := interfaces, spec_dest := readback.spec_dest
      interface_addresses := readback.interface_addresses, received := rfl }),
      fun icmp => transport icmp.1, fun frag => absurd whole frag.2.2.2⟩, rfl⟩
  have nativeStep : IpNativeRoutedStep c₀ st ev st := by
    refine ⟨st.q, (Whole.hostStep_iff (by simp [Whole.Ev.Reconfig])).2 ?_, rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices st.q _ st.q
    rw [atSt.hostConfig_eq]
    exact step
  have runs := atSt.runs.snoc nativeStep
  have runsInit : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ [ev]) st :=
    runs_start_imp (fun _ hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, trivial⟩) runs
  have readUp : ReadUp4 up (.upward out) := ⟨protocol, readback.read⟩
  have kept : Kept r RfcFormIpReading.ipReading (l ++ [ev])
      (h ++ .below (.Packet (.Ipv4 p link)) :: answer a) :=
    kept_native_routed_append runsInit atSt.kept
      (by simp [ipNativeRoutedBelow, ipEvolvedBelow, ev, tookBelow, a, answer, RfcFormIpReading.ipReading, Whole.whole,
        Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [ipNativeRoutedAbove, ipEvolvedAbove, ev, tookAbove, a, answer, Whole.whole, Machines.Rfc.ofSteps])
      (.cons (readUp4_to_reading _ _ readUp) .nil)
      (by simp [ipNativeRoutedDown, ipEvolvedDown, ev, downs, a, answer, Whole.whole, Machines.Rfc.ofSteps])
  have arrived : IpNativeRoutedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s (l ++ [ev])
      (h ++ .below (.Packet (.Ipv4 p link)) :: answer a) st :=
    { atSt with runs := runs, kept := kept
                now_eq := by rw [IpLayerTop.latest_append, latest_singleton_none _ _ rfl, ← atSt.now_eq, Nat.max_zero] }
  have atTime : r.At (r.clock l now) [ev] := fun x mem _ time => by
    rw [List.mem_singleton] at mem
    rw [mem] at time
    cases time
  have positive : 0 < dg.packet.length := by
    have totalFits : 20 ≤ v4TotalLength (wire p.val) := by
      have headerFits : v4Ihl (wire p.val) * 4 ≤ v4TotalLength (wire p.val) :=
        wellFormed.fields.header_le_total
      have ihl := wellFormed.fields.ihl_ge_5
      omega
    have length := (datagram4_header_eq (wire p.val) wellFormed).length_eq
    have packetLen : packet.length = v4TotalLength (wire p.val) := by
      rw [← length, ← packetWire]
      exact (wire_length packet.val).symm
    rw [delivery.packet_eq, packetLen]
    omega
  have version : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
    rw [delivery.packet_eq, packetWire]
    exact (datagram4_header_eq (wire p.val) wellFormed).well_formed.fields.version_4
  refine ⟨dg, specific, interfaces, ran, readback, readUp, ?_, positive, version, arrived, atTime, ?_⟩
  · rw [delivery.packet_eq, packetWire]
  · exact ipNativeRouted_onTime_of_runs atSt.runsInit (fun key entry member _ => atSt.inv.sound key entry member)
      runsInit atSt.inv.heldNone (fun f hf => by rw [← mtu]; exact atSt.inv.owedWire f hf) atTime

end StackGlue.Poll
