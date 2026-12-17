import StackProofs.Top.Glue.PollEntryIpNativeHeaderV6
import StackProofs.Top.Glue.PollNativeStaticRoute6Replay
import StackProofs.Top.Glue.PollStaticRouteUnsentReplay

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A native IPv6 header and link refusal determine the provisional untimed
SEND event. The header postcondition supplies packet evidence at the offered
size, and the route lookup witness uses the modeled header clock. -/
theorem ipNative_route6_headerRefusal_at_poll_clock
    {s : Stack R MB} {q : Whole.State} {c₀ c : Config}
    {e4 : List Cidr4} {e6 : List Cidr6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {rq : IpSend U32 Unit} {da : Array U8 16#usize}
    {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {why : fictionet_interface_datagrams.SendRefusal} {selected : Bool} {now : Nat}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s.ip q)
    (ready : IpLast6FreshAtPollClock s) (aged : q.aged = s.ip.host.now.val)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem R MB) s.ip.host rq = ok (.Now hd)) :
    let dst := core.num.U128.from_be_bytes da
    let staticGateway := selectRoute6 r6 dst (callNow s.last_now)
    let sender := senderOf c e4 e6 r4 r6 s.ip.host.now rq
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none staticGateway) sender
    let request := RfcFormIpReading.ipRequestOf rq
    let ev := Whole.Ev.send6Unsent now request (sendRefusalOf why)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
    let routed := sendEv ev s.ip.host.now sender none staticGateway
    ∃ result, (ipLayer R MB).header s.ip rq = ok (.Now hd, s.ip) ∧
      headerRefusal (ipLayer R MB) s.ip hd.len selected why = ok result ∧
      sendRefusalOf result = sendRefusalOf why ∧
      LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv q.aged (staticGateway.map UScalar.bv) ∧
      StaticRouteSendReplay cfg q (redirOf s.ip.host) true ev q ∧
      ipEvolvedBelow c₀ routed = [.unsent (sendRefusalOf why)] ∧
      ipEvolvedAbove c₀ routed = [.request request] ∧
      ipEvolvedDown c₀ routed =
        [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
      ipEvolvedUp c₀ routed = [.refused (sendRefusalOf result)] ∧ ipEvolvedTime c₀ routed = none := by
  let dst := core.num.U128.from_be_bytes da
  let staticGateway := selectRoute6 r6 dst (callNow s.last_now)
  let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) none staticGateway
  have clock (nonempty : r6 ≠ []) : s.ip.host.now.val = callTime s.last_now :=
    ready.1 (by rwa [inv.routes6Take])
  have fresh : Last6Fresh r6 s.ip := by
    intro nonempty stored
    have live : liveRoutes6 s.ip ≠ [] := by rwa [inv.routes6Take]
    exact (ready.2 live).resolve_left stored
  obtain ⟨o, post⟩ := ipNativeEvolvedInv_header_v6 inv fresh aged destination
  have same := Library.ok_inj (post.header_eq.symm.trans header)
  obtain ⟨_, _, _, bytes, traffic, offered, wrap, _⟩ := post.now hd same
  simp only [destination] at offered
  obtain ⟨sa, _, source, lenEq, _, _⟩ := offered
  obtain ⟨hop, _, selectedHop, nextHop, _, _, linkFits, _, _, _⟩ :=
    ipNative_header6_now_at_poll_clock inv ready destination header
  have first : FirstHop cfg (staticRoutePathView q.paths (redirOf s.ip.host) true)
      (sendKey (sendOf rq [])) (addrOf hd.requested.next_hop) := by
    have first := ipv6_provisionalFirstHop_of_hop6Of (e4 := e4) (g4 := g4) (g6 := g6)
      (src := wire sa.val) (tos := rq.tos.val) inv.paths selectedHop
    rw [nextHop, (addrOf_v6 hop).2]
    simpa [cfg, staticGateway, dst, sendKey, sendOf, RfcFormIpReading.ipSendOf, source, destination,
      RfcFormIpReading.ipAddrOf, IpLayerSend.ipWire_eq_wire, u128_from_be_bytes_wire] using first
  have length : hd.len.val = 40 := by rw [lenEq]; rfl
  have packet (pay : List UInt8) (payLen : pay.length = rq.payload.val) :
      ∃ fr, Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 s.ip.host.now rq) (sendOf rq pay) fr ∧
        hd.requested.bytes.val = fr.bytes.length ∧ hd.requested.tos = rq.tos := by
    have bound : 40 + pay.length ≤ Usize.max := by
      have requested : rq.payload.val ≤ s.ip.host.payload_max.2.val := by scalar_tac
      rw [inv.pmax.payload6] at requested
      have capacity : 65575 ≤ Usize.max := by
        have : (65575#usize : Usize).val ≤ Usize.max := by scalar_tac
        exact this
      rw [payLen]
      omega
    let buf := mkBuf 40 pay bound
    have size : buf.length = hd.len.val + rq.payload.val := by
      rw [mkBuf_length, length, payLen]
    have monotone : (match rq.destination with
      | .V4 _ => True
      | .V6 _ => r6 ≠ [] → s.ip.host.now.val ≤ callTime s.last_now) := by
      rw [destination]
      exact fun nonempty => (clock nonempty).le
    obtain ⟨_, out, _, _, outLen, _, _, _, _, _, _, wireFacts, _⟩ := wrap s.last_now buf monotone size
    simp only [destination] at wireFacts
    obtain ⟨_, _, built, _, _, _⟩ := wireFacts
    have payload : wire (buf.val.drop 40) = pay := by rw [wire_drop]; exact mkBuf_drop 40 pay bound
    rw [payload, ← traffic] at built
    refine ⟨⟨addrOf hd.requested.next_hop, wire out.val, hd.requested.tos.val⟩, built, ?_, traffic⟩
    change hd.requested.bytes.val = (wire out.val).length
    rw [wire_length]
    exact bytes.trans (size.symm.trans outLen.symm)
  have longest : LongestPrefixRoute6 (r6.map toSpecRoute6) dst.bv q.aged
      (staticGateway.map UScalar.bv) := by
    by_cases empty : r6 = []
    · simp [empty, staticGateway, selectRoute6_nil, LongestPrefixRoute6]
    · rw [aged, clock empty, show callTime s.last_now = (callNow s.last_now).val from (callNow_val _).symm]
      exact ipNative_selectedRoute6_at_poll_clock inv dst
  obtain ⟨result, headerRun, refused, reason, replay, below, above, down, up, time⟩ :=
    ipNative_route6_headerRefusal_replay (c₀ := c₀) (clock := s.ip.host.now)
      (address := senderOf c e4 e6 r4 r6 s.ip.host.now rq) (now := now)
      (selected := selected) (why := why) header first packet
  exact ⟨result, headerRun, refused, reason, longest, replay, below, above, down, up, time⟩

#print axioms ipNative_route6_headerRefusal_at_poll_clock

end StackGlue.Poll
