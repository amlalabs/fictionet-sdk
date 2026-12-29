import StackProofs.Top.Glue.PollStaticRouteSendReplay
import StackProofs.Top.Glue.PollEntryIpConfiguredHeaderV4
import StackProofs.Top.Glue.PollAnyIpSendEvent
import StackProofs.Top.Glue.PollEntryIpTakenPaths

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams
open IpLayerWire IpLayerSend IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

theorem staticRouteSendReplay_unsent4
    {cfg : HostConfig} {q : Whole.State} {redir : Option (U32 × U32 × U8 × U32)}
    {now : Nat} {rq : Whole.SendRequest} {why : StackBoundary.SendRefusal}
    {hop : List UInt8} {bytes tos : Nat}
    (first : FirstHop cfg (staticRoutePathView q.paths redir false) (sendKey (rq.send [])) hop)
    (packet : ∀ pay : List UInt8, pay.length = rq.length →
      ∃ dg, Ipv4Built cfg 0 (rq.send pay) dg ∧ bytes = dg.header.totalLength.toNat ∧ tos = rq.tos) :
    StaticRouteSendReplay cfg q redir false (.send4Unsent now 0 rq why hop bytes tos) q := by
  let view := { q with paths := staticRoutePathView q.paths redir false }
  refine ⟨view, Whole.StepSend4UnsentFacts.step ⟨?_, rfl⟩, ?_⟩
  · intro pay length
    exact ⟨rfl, rfl, first, packet pay length⟩
  · cases q
    rfl

private theorem staticRouteSendReplay_unsent6
    {cfg : HostConfig} {q : Whole.State} {redir : Option (U32 × U32 × U8 × U32)}
    {now : Nat} {rq : Whole.SendRequest} {why : StackBoundary.SendRefusal}
    {hop : List UInt8} {bytes tos : Nat}
    (first : FirstHop cfg (staticRoutePathView q.paths redir true) (sendKey (rq.send [])) hop)
    (packet : ∀ pay : List UInt8, pay.length = rq.length →
      ∃ fr, Ipv6Built cfg (rq.send pay) fr ∧ bytes = fr.bytes.length ∧ tos = rq.tos) :
    StaticRouteSendReplay cfg q redir true (.send6Unsent now rq why hop bytes tos) q := by
  let view := { q with paths := staticRoutePathView q.paths redir true }
  refine ⟨view, Whole.StepSend6UnsentFacts.step ⟨?_, rfl⟩, ?_⟩
  · intro pay length
    obtain ⟨fr, built, size, traffic⟩ := packet pay length
    exact ⟨built.1, Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩,
      (fun _ _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))), first, ⟨fr, built, size, traffic⟩⟩
  · cases q
    rfl

/-- A candidate routed IPv4 link refusal retains the offered request and
observed reason. Its provisional send leaves the persistent state intact. -/
theorem ipNative_route4_headerRefusal_replay
    {s : StackDriven.IpState im} {q : Whole.State} {c₀ c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {rq : IpSend U32 Unit} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {staticGateway : Option U32} {lookupNow now : Nat} {why : fictionet_interface_datagrams.SendRefusal}
    {selected : Bool}
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (first : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) staticGateway none)
      (staticRoutePathView q.paths (redirOf s.host) false) (sendKey (sendOf rq []))
      (addrOf hd.requested.next_hop))
    (packet : ∀ pay : List UInt8, pay.length = rq.payload.val →
      ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg ∧
        hd.requested.bytes.val = dg.header.totalLength.toNat ∧ hd.requested.tos = rq.tos) :
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) staticGateway none
    let request := RfcFormIpReading.ipRequestOf rq
    let ev := Whole.Ev.send4Unsent now 0 request (sendRefusalOf why)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
    let routed := IpEvolvedEv.routed ev lookupNow staticGateway none
    ∃ result, (ipLayer im).header s rq = ok (.Now hd, s) ∧
      headerRefusal (ipLayer im) s hd.len selected why = ok result ∧
      sendRefusalOf result = sendRefusalOf why ∧
      StaticRouteSendReplay cfg q (redirOf s.host) false ev q ∧
      ipEvolvedBelow c₀ routed = [.unsent (sendRefusalOf why)] ∧
      ipEvolvedAbove c₀ routed = [.request request] ∧
      ipEvolvedDown c₀ routed =
        [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
      ipEvolvedUp c₀ routed = [.refused (sendRefusalOf result)] ∧ ipEvolvedTime c₀ routed = none := by
  obtain ⟨result, run, reason⟩ := configured_headerRefusal_ok s hd.len why selected
  refine ⟨result, layer_header_of_host header, run, reason, staticRouteSendReplay_unsent4 first ?_,
    rfl, rfl, rfl, ?_, rfl⟩
  · intro pay length
    obtain ⟨dg, built, size, traffic⟩ := packet pay length
    exact ⟨dg, built, size, congrArg UScalar.val traffic⟩
  · rw [reason]
    rfl

/-- A candidate static IPv4 link refusal retains the offered request and
observed reason. Its provisional send leaves the persistent state intact. -/
theorem ipNative_static_route4_headerRefusal_replay
    {s : StackDriven.IpState im} {q : Whole.State} {c₀ c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {rq : IpSend U32 Unit} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {gateway : U32} {lookupNow now : Nat} {why : fictionet_interface_datagrams.SendRefusal}
    {selected : Bool}
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (first : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gateway) none)
      (staticRoutePathView q.paths (redirOf s.host) false) (sendKey (sendOf rq []))
      (addrOf hd.requested.next_hop))
    (packet : ∀ pay : List UInt8, pay.length = rq.payload.val →
      ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg ∧
        hd.requested.bytes.val = dg.header.totalLength.toNat ∧ hd.requested.tos = rq.tos) :
    let cfg := hostConfigWithStatic (hostOf c e4 e6 g4 g6) (some gateway) none
    let request := RfcFormIpReading.ipRequestOf rq
    let ev := Whole.Ev.send4Unsent now 0 request (sendRefusalOf why)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
    let routed := IpEvolvedEv.routed ev lookupNow (some gateway) none
    ∃ result, (ipLayer im).header s rq = ok (.Now hd, s) ∧
      headerRefusal (ipLayer im) s hd.len selected why = ok result ∧
      sendRefusalOf result = sendRefusalOf why ∧
      StaticRouteSendReplay cfg q (redirOf s.host) false ev q ∧
      ipEvolvedBelow c₀ routed = [.unsent (sendRefusalOf why)] ∧
      ipEvolvedAbove c₀ routed = [.request request] ∧
      ipEvolvedDown c₀ routed =
        [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
      ipEvolvedUp c₀ routed = [.refused (sendRefusalOf result)] ∧ ipEvolvedTime c₀ routed = none :=
  ipNative_route4_headerRefusal_replay (staticGateway := some gateway) header first packet

/-- The corresponding IPv6 link refusal keeps the exact native reason and
offered request, with no change to the persistent state, from a source held or taken in. -/
theorem ipNative_route6_headerRefusal_replay
    {s : StackDriven.IpState im} {q : Whole.State} {c₀ c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {rq : IpSend U32 Unit} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {staticGateway : Option U128} {clock : U64} {address : TakenAddress} {now : Nat} {why : fictionet_interface_datagrams.SendRefusal}
    {selected : Bool}
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (first : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none staticGateway)
      (staticRoutePathView q.paths (redirOf s.host) true) (sendKey (sendOf rq []))
      (addrOf hd.requested.next_hop))
    (packet : ∀ pay : List UInt8, pay.length = rq.payload.val →
      ∃ fr, Ipv6Built (hostConfigTaking (hostOf c e4 e6 g4 g6) address) (sendOf rq pay) fr ∧
        hd.requested.bytes.val = fr.bytes.length ∧ hd.requested.tos = rq.tos) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none staticGateway) address
    let request := RfcFormIpReading.ipRequestOf rq
    let ev := Whole.Ev.send6Unsent now request (sendRefusalOf why)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
    let routed := sendEv ev clock address none staticGateway
    ∃ result, (ipLayer im).header s rq = ok (.Now hd, s) ∧
      headerRefusal (ipLayer im) s hd.len selected why = ok result ∧
      sendRefusalOf result = sendRefusalOf why ∧
      StaticRouteSendReplay cfg q (redirOf s.host) true ev q ∧
      ipEvolvedBelow c₀ routed = [.unsent (sendRefusalOf why)] ∧
      ipEvolvedAbove c₀ routed = [.request request] ∧
      ipEvolvedDown c₀ routed =
        [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
      ipEvolvedUp c₀ routed = [.refused (sendRefusalOf result)] ∧ ipEvolvedTime c₀ routed = none := by
  have family : (sendKey (sendOf rq [])).ipv6 = true := by
    obtain ⟨_, built, _⟩ := packet (List.replicate rq.payload.val 0) (List.length_replicate ..)
    exact built.1
  obtain ⟨result, run, reason⟩ := configured_headerRefusal_ok s hd.len why selected
  refine ⟨result, layer_header_of_host header, run, reason, staticRouteSendReplay_unsent6
    ((firstHop6_taking family).mpr first) ?_, sendEv_reads.1, sendEv_reads.2.1, sendEv_reads.2.2.2.1, ?_,
    sendEv_reads.2.2.2.2⟩
  · intro pay length
    obtain ⟨fr, built, size, traffic⟩ := packet pay length
    exact ⟨fr, built, size, congrArg UScalar.val traffic⟩
  · rw [reason]
    exact sendEv_reads.2.2.1

/-- The corresponding IPv6 link refusal keeps the exact native reason and
offered request, with no change to the persistent state, from a source held or taken in. -/
theorem ipNative_static_route6_headerRefusal_replay
    {s : StackDriven.IpState im} {q : Whole.State} {c₀ c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {rq : IpSend U32 Unit} {hd : layer.Header (fictionet_interface_packets.Frame U32)}
    {gateway : U128} {clock : U64} {address : TakenAddress} {now : Nat} {why : fictionet_interface_datagrams.SendRefusal}
    {selected : Bool}
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (first : FirstHop (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gateway))
      (staticRoutePathView q.paths (redirOf s.host) true) (sendKey (sendOf rq []))
      (addrOf hd.requested.next_hop))
    (packet : ∀ pay : List UInt8, pay.length = rq.payload.val →
      ∃ fr, Ipv6Built (hostConfigTaking (hostOf c e4 e6 g4 g6) address) (sendOf rq pay) fr ∧
        hd.requested.bytes.val = fr.bytes.length ∧ hd.requested.tos = rq.tos) :
    let cfg := hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (some gateway)) address
    let request := RfcFormIpReading.ipRequestOf rq
    let ev := Whole.Ev.send6Unsent now request (sendRefusalOf why)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val
    let routed := sendEv ev clock address none (some gateway)
    ∃ result, (ipLayer im).header s rq = ok (.Now hd, s) ∧
      headerRefusal (ipLayer im) s hd.len selected why = ok result ∧
      sendRefusalOf result = sendRefusalOf why ∧
      StaticRouteSendReplay cfg q (redirOf s.host) true ev q ∧
      ipEvolvedBelow c₀ routed = [.unsent (sendRefusalOf why)] ∧
      ipEvolvedAbove c₀ routed = [.request request] ∧
      ipEvolvedDown c₀ routed =
        [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
      ipEvolvedUp c₀ routed = [.refused (sendRefusalOf result)] ∧ ipEvolvedTime c₀ routed = none := by
  exact ipNative_route6_headerRefusal_replay header first packet

#print axioms ipNative_route4_headerRefusal_replay
#print axioms ipNative_static_route4_headerRefusal_replay
#print axioms ipNative_route6_headerRefusal_replay
#print axioms ipNative_static_route6_headerRefusal_replay

end StackGlue.Poll
