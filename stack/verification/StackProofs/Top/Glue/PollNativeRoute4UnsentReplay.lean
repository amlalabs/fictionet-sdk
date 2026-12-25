import StackProofs.Top.Glue.PollAnyIpSendEvent
import StackProofs.Top.Glue.PollAnyIpSender4First
import StackProofs.Top.Glue.PollEntryIpNativeHeaderRefusalsAux
import StackProofs.Top.Glue.PollStaticRouteUnsentReplay

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The native IPv4 header determines a provisional SEND refusal at any
modeled event clock, with the route witnessed at the host's header clock. -/
theorem ipNative_route4_headerRefusal_of_header
    {s : StackDriven.IpState R MB} {q : Whole.State} {c₀ c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal} {selected : Bool} {now : Nat}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val) (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Now hd)) :
    let dst := core.num.U32.from_be_bytes da
    let request := RfcFormIpReading.ipRequestOf rq
    let ev := Whole.Ev.send4Unsent now 0 request (sendRefusalOf why)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
    ∃ staticGateway : Option U32, ∃ result,
      let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) staticGateway none) (senderOf c e4 e6 r4 r6 s.host.now rq)
      let routed := sendEv ev s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) staticGateway none
      (ipLayer R MB).header s rq = ok (.Now hd, s) ∧
      headerRefusal (ipLayer R MB) s hd.len selected why = ok result ∧
      sendRefusalOf result = sendRefusalOf why ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv q.aged (staticGateway.map UScalar.bv) ∧
      StaticRouteSendReplay cfg q (redirOf s.host) false ev q ∧
      ipEvolvedBelow c₀ routed = [.unsent (sendRefusalOf why)] ∧
      ipEvolvedAbove c₀ routed = [.request request] ∧
      ipEvolvedDown c₀ routed =
        [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
      ipEvolvedUp c₀ routed = [.refused (sendRefusalOf result)] ∧ ipEvolvedTime c₀ routed = none := by
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v4 inv aged destination
  have same := Library.ok_inj (post.header_eq.symm.trans header)
  obtain ⟨_, _, _, bytes, traffic, headerFields, wrap, _⟩ := post.now hd same
  simp only [destination] at headerFields
  obtain ⟨sa, hop, source, lenEq, nextHop, configured⟩ := headerFields
  obtain ⟨staticGateway, longest, choice⟩ := configured
  have first : FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) staticGateway none) (senderOf c e4 e6 r4 r6 s.host.now rq))
      (staticRoutePathView q.paths (redirOf s.host) false) (sendKey (sendOf rq []))
      (addrOf hd.requested.next_hop) := by
    simp only [nextHop, addrOf, u32_to_be_bytes_wire]
    simpa [sendKey, sendOf, RfcFormIpReading.ipSendOf, source, destination, RfcFormIpReading.ipAddrOf,
      IpLayerSend.ipWire_eq_wire, ← u32_from_be_bytes_wire] using
        (inv.sender_firstHop4 source destination longest (natBytes 4 hop.val)).mpr ⟨hop, choice.symm, rfl⟩
  have length : hd.len.val = 20 := by rw [lenEq]; rfl
  obtain ⟨ttl, sourceOk, destinationDefined, destinationNotLoopback⟩ :=
    ipNative_header_v4_arguments inv destination source header (by intro impossible; cases impossible)
  have packet (pay : List UInt8) (payLen : pay.length = rq.payload.val) :
      ∃ dg, Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq pay) dg ∧
        hd.requested.bytes.val = dg.header.totalLength.toNat ∧ hd.requested.tos = rq.tos := by
    have bound : 20 + pay.length ≤ Usize.max := by
      rw [payLen, ← length, ← bytes]
      scalar_tac
    let buf := mkBuf 20 pay bound
    have size : buf.length = hd.len.val + rq.payload.val := by
      rw [mkBuf_length, length, payLen]
    have monotone : (match rq.destination with
      | .V4 _ => True
      | .V6 _ => r6 ≠ [] → s.host.now.val ≤ callTime s.host.now) := by
      rw [destination]
      trivial
    obtain ⟨_, out, _, _, outLen, _, _, _, _, _, _, wireFacts, _⟩ := wrap s.host.now buf monotone size
    simp only [destination] at wireFacts
    obtain ⟨native, _, _, _, nativeSize, _, _⟩ := wireFacts
    have fits : buf.length ≤ 65535 := by
      have wordBound := native.header.totalLength.isLt
      rw [outLen] at nativeSize
      omega
    obtain ⟨_, dg, written⟩ := sender4_built_of_write (r4 := r4) (r6 := r6) (clock := s.host.now) inv.cfgOk rq sa da buf 0
      source destination (by rw [mkBuf_length]; omega) fits ttl sourceOk destinationDefined
      destinationNotLoopback
    have payload : wire (buf.val.drop 20) = pay := by rw [wire_drop]; exact mkBuf_drop 20 pay bound
    refine ⟨dg, by simpa only [payload] using written.built, ?_, traffic⟩
    rw [written.total_length, size, ← bytes]
  obtain ⟨result, refused, reason⟩ := configured_headerRefusal_ok s hd.len why selected
  obtain ⟨below, above, up, down, time⟩ := sendEv_reads (c₀ := c₀)
    (ev := .send4Unsent now 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val)
  refine ⟨staticGateway, result, layer_header_of_host header, refused, reason, ?_,
    staticRouteSendReplay_unsent4 first (fun pay length => ?_), below, above, down,
    by rw [reason]; exact up, time⟩
  · rw [aged]; exact longest
  · obtain ⟨dg, built, size, traffic⟩ := packet pay length
    exact ⟨dg, built, size, congrArg UScalar.val traffic⟩

/-- The actual IPv4 offer determines the provisional untimed SEND refusal.
The witness carries the longest-prefix choice at the modeled header clock
and preserves the state, including the send histories. -/
theorem ipNative_route4_headerRefusal_at_poll_clock
    {s : Stack R MB} {q : Whole.State} {c₀ c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {rq : IpSend U32 Unit} {da : Array U8 4#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal} {selected : Bool} {now : Nat}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (aged : q.aged = s.ip.host.now.val) (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now hd)) :
    let dst := core.num.U32.from_be_bytes da
    let request := RfcFormIpReading.ipRequestOf rq
    let ev := Whole.Ev.send4Unsent now 0 request (sendRefusalOf why)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
    ∃ staticGateway : Option U32, ∃ result,
      let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) staticGateway none) (senderOf c e4 e6 r4 r6 s.ip.host.now rq)
      let routed := sendEv ev s.ip.host.now (senderOf c e4 e6 r4 r6 s.ip.host.now rq) staticGateway none
      (ipLayer R MB).header s.ip rq = ok (.Now hd, s.ip) ∧
      headerRefusal (ipLayer R MB) s.ip hd.len selected why = ok result ∧
      sendRefusalOf result = sendRefusalOf why ∧
      LongestPrefixRoute4 (r4.map toSpecRoute4) dst.bv q.aged (staticGateway.map UScalar.bv) ∧
      StaticRouteSendReplay cfg q (redirOf s.ip.host) false ev q ∧
      ipEvolvedBelow c₀ routed = [.unsent (sendRefusalOf why)] ∧
      ipEvolvedAbove c₀ routed = [.request request] ∧
      ipEvolvedDown c₀ routed =
        [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
      ipEvolvedUp c₀ routed = [.refused (sendRefusalOf result)] ∧ ipEvolvedTime c₀ routed = none :=
  ipNative_route4_headerRefusal_of_header inv aged destination header

#print axioms ipNative_route4_headerRefusal_of_header
#print axioms ipNative_route4_headerRefusal_at_poll_clock

end StackGlue.Poll
