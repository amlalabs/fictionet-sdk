import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtu
import StackProofs.Top.Glue.PollEntryIpNativeRefusedV4LowMtu

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem arrival_bind {α β : Type} {x : Result α} {a : α}
    {f : α → Result β} {r : Result β} (run : x = ok a) (rest : f a = r) :
    (do let value ← x; f value) = r := by
  rw [run, bind_ok, rest]

/-- Whole addressed IPv4 transport arrivals at low MTU, including any
subsequent protocol or port refusal, preserve the native observation history. -/
theorem ipNativeEvolvedAt_arrive_v4_transport_of_lt_576
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpNativeEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (low : c₀.mtu.val < 576)
    (addressed : Addressed4 (hostOf c e4 e6 st.groups4 st.groups6) (wire p.val) (castOf link))
    (whole : Whole4 (wire p.val)) (transport : v4Protocol (wire p.val) ≠ 1)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpNativeEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  obtain ⟨parsed, taken, info⟩ := ok_of_spec (taken_ingress_spec p)
  cases parsed with
  | none => exact ipNativeEvolvedAt_arrive_v4_malformed now p link atSt taken
  | some header =>
    obtain ⟨s1, q1, pre, hsetOk, hs1Eq, _, hinv1, hq1Reasm, _, hpreCase⟩ := ipNativeEvolvedAt_v4_enter now atSt
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let cfg := hostOf c e4 e6 st.groups4 st.groups6
    have mtu : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
    have cfg576 := hinv1.cfgOk.liftConfigOk_576 (show c.mtu.val < 576 by rwa [mtu])
    obtain ⟨addresses, read, bound, same⟩ := hinv1.addr4
    obtain ⟨wellFormed, clean, _, _, head, total, tos, _, _, more, offset, _, protocol, src, dst⟩ :=
      info.1
    obtain ⟨cast, classRun, castEq⟩ := ok_of_spec
      (addressed4_none_taken (ipMem R MB) rfl cfg576 s1.host rfl hinv1.cfgEq hinv1.routes4Take plain4 hinv1.addr4 hinv1.addr6
        hinv1.groups4Len hinv1.groups4Take
        header.source header.destination link)
    have castSpec := addressed4_iff_spec { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6 cfg576
      (wire p.val) wellFormed.1 header.source header.destination src dst link
    rw [← castEq] at castSpec
    have addressed576 :=
      (hostOf_with_mtu_addressed4 c 576#usize e4 e6 st.groups4 st.groups6 (wire p.val) (castOf link)).mpr addressed
    have nonAcquiring : cast ≠ .Acquiring := by rw [castEq]; split_ifs <;> cases link <;> nofun
    have nonNot := castSpec.1.mpr addressed576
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
    obtain ⟨dg, delivery⟩ := datagram_spec (ipMem R MB) { c with mtu := 576#usize } e4 e6 st.groups4 st.groups6
      cfg576 s1.host addresses read bound same header cast link packet (wire p.val) wellFormed whole
      transport packetWire head total src dst tos nonNot nonAcquiring addressed576 castSpec.2.1 castSpec.2.2.1
    obtain ⟨specific, interfaces, readback576⟩ := delivery.received
    have readback : Received4Read c e4 e6 st.groups4 st.groups6 (wire p.val) link dg specific interfaces := by
      obtain ⟨specificDest, interfaceAddresses, reads⟩ := readback576
      exact ⟨specificDest, interfaceAddresses, reads⟩
    let up : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport header.protocol dg)
    let a : layer.Arrival _ fictionet_interface_packets.Taken := .Up up
    let record := received4 cfg (wire p.val) (castOf link) specific interfaces
    let out : FictionetSpec.Ip.Host.Upward := .transport (v4Protocol (wire p.val)) record
    let ev : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) out)
    have ran : (ipTakes R MB).arrive s now (.Packet (.Ipv4 p link)) = ok (a, s1) := by
      dsimp only [ipTakes]
      unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      rw [call_time_eq, bind_ok]
      dsimp only
      rw [hsetOk, bind_ok, ← hs1Eq]
      unfold v4.arrive
      rw [taken, bind_ok]
      dsimp only
      rw [classRun, bind_ok]
      refine arrival_bind (match_cast_not cast nonNot) ?_
      simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, noFrag, bind_ok]
      unfold v4.deliver
      simp only [nonIcmp, ↓reduceIte, trim, bind_ok, delivery.run]
      rfl
    have step : Whole.Step cfg ipChoices q1 (.recv4 (wire p.val) (castOf link) out) q1 :=
      ⟨Or.inl ⟨taken_source_route_allowed taken, Or.inl (Recv4TransportFields.spec {
        accepted := ⟨wellFormed, whole, addressed, clean⟩, protocol_eq := rfl, protocol_ne_icmp := transport
        upper := by simp [cfg, hostOf, RfcFormIpReading.ipHostOf, transport]
        dest_spec := specific, interfaces := interfaces, spec_dest := readback.spec_dest
        interface_addresses := readback.interface_addresses, received := rfl }),
        fun icmp => transport icmp.1, fun frag => absurd whole frag.2.2.2⟩, rfl⟩
    have readUp : ReadUp4 up (.upward out) := ⟨protocol, readback.read⟩
    have aged1 : q1.aged = s1.host.now.val := by
      rcases hpreCase with ⟨_, rfl, rfl⟩ | ⟨_, _, _, hs1n, hq1ag, _, _⟩
      · exact atSt.aged
      · rw [hq1ag, hs1n]
    obtain ⟨arrived, atTime, onTime⟩ := ipNativeEvolvedAt_v4_entered_untimed
      (xs := .below (.Packet (.Ipv4 p link)) :: answer a) atSt hinv1 hpreCase hinv1 hq1Reasm rfl aged1
      step (by intro impossible; cases impossible) rfl
      (by simp [ipEvolvedBelow, tookBelow, a, answer, RfcFormIpReading.ipReading, Whole.whole,
          Machines.Rfc.ofSteps, ipWire_eq_ev, ipCastOf_eq_ev])
      (by simp [ipEvolvedAbove, tookAbove, a, answer, Whole.whole, Machines.Rfc.ofSteps])
      (.cons (readUp4_to_reading _ _ readUp) .nil)
      (by simp [ipEvolvedDown, downs, a, answer, Whole.whole, Machines.Rfc.ofSteps])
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
    refine ⟨a, s1, ran, trivial, Or.inl ⟨pre ++ [ev], fun _ => ⟨c, e4, e6, r4, r6, { st with q := q1 }, arrived⟩,
      atTime, onTime,
      (fun impossible => by
        change layer.Arrival.Up up = .Held at impossible
        cases impossible), ?_⟩⟩
    intro result sameUp why back
    have same : up = result := by injection sameUp
    subst result
    exact ipNativeEvolvedRel_refused_v4_of_lt_576 (plain4 := plain4) now up arrived low
      (fun _ _ eq => by
        change fictionet_interface_datagrams.Up.Upward (.Transport header.protocol dg) = _ at eq
        injection eq with transportEq
        injection transportEq with _ datagramEq
        rw [← datagramEq]
        exact ⟨positive, version⟩)
      ⟨_, rfl⟩ why back

#print axioms ipNativeEvolvedAt_arrive_v4_transport_of_lt_576

end StackGlue.Poll
