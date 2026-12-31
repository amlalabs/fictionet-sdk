import StackProofs.Top.Glue.PollNativeRoutedLiftHeader4Selected

/-! The actual IPv4 header whose frame the layer below refuses, as one untimed
unsent native event on the same state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- A selected IPv4 header that is refused below is one routed unsent event
under the row the host selected: the exact request, native first hop, byte count
and traffic class, with the state unchanged. -/
theorem ipNativeRoutedInv_header_refusal4_selected
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (aged : st.q.aged = s.host.now.val)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (anyIp : st.anyIp = c.any_ip) (addressed : st.addrs4 = e4) (rows : st.tried4 = r4)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (f : fictionet_interface_datagrams.SendRefusal) (t : Nat) :
    ∃ selected, NativeWrap4Selected c e4 r4 s.host.redirect4_router (redirOf s.host) rq hd s.host.now selected ∧
      IpEvolvedStep c₀ st (sendEv
        (.send4Unsent t 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf f)
          (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val)
        s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none) st := by
  obtain ⟨_, post⟩ := ipNativeRoutedInv_header_v4 inv aged destination
  obtain ⟨_, _, _, bytes, traffic, offered, _, _⟩ :=
    post.now hd (Library.ok_inj (post.header_eq.symm.trans header))
  simp only [destination] at offered
  obtain ⟨sa, _, source, len, _, _⟩ := offered
  obtain ⟨ttl, sourceOk, defined, notLoopback, ⟨most, limit, within⟩, selected, choice⟩ :=
    ipNativeRouted_header4_now inv source destination header
  refine ⟨selected, choice, ?_⟩
  obtain ⟨sa', da', hop, source', destination', ordered, native, nextHop⟩ := choice
  cases addresses.Address.V4.inj (source'.symm.trans source)
  cases addresses.Address.V4.inj (destination'.symm.trans destination)
  have first := (ipNativeRouted_firstHop4_selected inv noStale source destination ordered []
    (addrOf hd.requested.next_hop)).mpr ⟨hop, native, by rw [nextHop]; exact (addrOf_v4 hop).2⟩
  obtain ⟨least, top⟩ := nativeConfigOk_mtu4_ge_68 inv.cfgOk
  have room : 20 + rq.payload.val ≤ c.mtu.val := by
    have path := IpLayerPmtu.payload_max4_le limit
    have link := inv.pmax.payload4
    omega
  have size : hd.requested.bytes.val = 20 + rq.payload.val := by rw [bytes, len]; rfl
  refine ipEvolvedStep_routed4_of_selected host anyIp addressed rows source destination
    (by simp [Whole.Ev.Reconfig]) rfl rfl aged.symm ordered (.of_step
        (Whole.StepSend4UnsentFacts.step ⟨fun pay length => ?_, size ▸ room, rfl⟩))
  have length : pay.length = rq.payload.val := length
  obtain ⟨dg, built, total⟩ := ipNativeRouted_datagram4 inv source destination ttl sourceOk defined
    notLoopback false pay (by omega)
  exact ⟨rfl, rfl, first, dg, built, by omega, congrArg UScalar.val traffic⟩

/-- A refusal below an actual IPv4 header is translated by the native
`headerRefusal` and recorded as one untimed event on the same state. -/
theorem ipNativeRoutedInv_header_refusal4_event
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {hd : layer.Header (Frame U32)}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (aged : st.q.aged = s.host.now.val)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (anyIp : st.anyIp = c.any_ip) (addressed : st.addrs4 = e4) (rows : st.tried4 = r4)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool) (t : Nat) :
    ∃ g, headerRefusal (ipLayer im) s hd.len selected f = ok g ∧
      sendRefusalOf g = sendRefusalOf f ∧
      ∃ e : IpEvolvedEv, IpEvolvedStep c₀ st e st ∧ (∀ i, RoutedIds c₀ st i (.evolved e) st i) ∧ e.PreservesSix ∧
        ipEvolvedBelow c₀ e = [.unsent (sendRefusalOf f)] ∧
        ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        ipEvolvedUp c₀ e = [.refused (sendRefusalOf g)] ∧
        ipEvolvedDown c₀ e =
          [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
        ipEvolvedTime c₀ e = none := by
  obtain ⟨g, refused, reason⟩ := configured_headerRefusal_ok s hd.len f selected
  obtain ⟨_, _, step⟩ := ipNativeRoutedInv_header_refusal4_selected (c₀ := c₀) inv aged host anyIp addressed rows
    noStale destination header f t
  obtain ⟨below, above, up, down, time⟩ := sendEv_reads (c₀ := c₀)
    (ev := .send4Unsent t 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf f)
      (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val)
  exact ⟨g, refused, reason, _, step, fun _ => sendEv_ids (.still rfl), sendEv_preservesSix, below, above,
    by rw [reason]; exact up, down, time⟩

#print axioms ipNativeRoutedInv_header_refusal4_selected
#print axioms ipNativeRoutedInv_header_refusal4_event

end StackGlue.Poll
