import StackProofs.Top.Glue.PollNativeRoutedLiftHeader4Selected
import StackProofs.Top.Glue.PollEntryIpNativeCapPrepared

/-! The actual IPv4 header the host refuses before any frame, as one untimed
refused native event on the same state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- An IPv4 header refused for its route or its size is one routed refusal under
the row the host selected, at any event clock. -/
theorem ipNativeRoutedInv_header_never4_selected
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {why : fictionet_interface_datagrams.SendRefusal}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (aged : st.q.aged = s.host.now.val)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (idKey : c.ipv4_id_key = c₀.ipv4_id_key)
    (anyIp : st.anyIp = c.any_ip) (addressed : st.addrs4 = e4) (rows : st.routes4 = r4)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why))
    (legal : why ≠ .Arguments) (t : Nat) :
    ∃ selected, NativeNever4Selected c e4 r4 (redirOf s.host) rq s.host.now why selected ∧
      IpEvolvedStep c₀ st (sendEv
        (.send4Refused t 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why))
        s.host.now (senderOf c e4 e6 r4 r6 s.host.now rq) selected none) st := by
  obtain ⟨_, post⟩ := ipNativeRoutedInv_header_v4 inv aged destination
  have refused := post.never why (Library.ok_inj (post.header_eq.symm.trans header))
  simp only [NativeHeaderRefusal, destination] at refused
  have source : ∃ sa, rq.source = .V4 sa := by
    rcases refused with ⟨bad, _⟩ | ⟨_, sa, source, _⟩ | ⟨_, _, _, _, sa, _, source, _⟩
    · exact absurd bad legal
    · exact ⟨sa, source⟩
    · exact ⟨sa, source⟩
  obtain ⟨sa, source⟩ := source
  obtain ⟨ttl, sourceOk, defined, notLoopback, selected, choice⟩ :=
    ipNativeRouted_header4_never_selected inv source destination header legal
  refine ⟨selected, choice, ?_⟩
  obtain ⟨sa', da', hop, source', destination', ordered, native, reason⟩ := choice
  cases addresses.Address.V4.inj (source'.symm.trans source)
  cases addresses.Address.V4.inj (destination'.symm.trans destination)
  have first := fun pay hop =>
    ipNativeRouted_firstHop4_selected inv noStale source destination ordered pay hop
  refine ipEvolvedStep_routed4_of_selected host idKey anyIp addressed rows source destination
    (by simp [Whole.Ev.Reconfig]) rfl rfl aged.symm ordered (.of_any (.of_empty_same (Whole.StepSend4RefusedFacts.step
      ⟨fun pay length => ?_, Whole.uniqueEach_nil, rfl⟩)) fun _ => inv.sent4Ids.sentCountedAs inv.ident4Key)
  rcases reason with ⟨rfl, rfl⟩ | ⟨most, nextHop, rfl, rfl⟩
  · have noHop : ¬ ∃ nh, FirstHop (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) selected none)
        (senderOf c e4 e6 r4 r6 s.host.now rq)) st.q.paths (sendKey (sendOf rq pay)) nh := by
      rintro ⟨nh, found⟩
      obtain ⟨_, some, _⟩ := (first pay nh).mp found
      rw [native] at some
      cases some
    exact ⟨⟨rfl, fun ⟨nh, _, _, sendable, _⟩ => noHop ⟨nh, sendable.2.1⟩⟩, Or.inr (Or.inl ⟨rfl, noHop⟩)⟩
  · rcases refused with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, same, over, limit, _⟩
    · cases bad
    · cases bad
    · cases same
      have datagram := ipNativeRouted_datagram4 inv source destination ttl sourceOk defined notLoopback
        (st.q.paths.floorHeld (sendKey (sendOf rq [])))
      refine ⟨⟨rfl, ipNative_send4_no_fit_of_tooLarge destination over limit pay length⟩,
        Or.inr (Or.inr ⟨rfl, ?_, natBytes 4 nextHop.val, (first pay _).mpr ⟨nextHop, native, rfl⟩⟩)⟩
      by_cases fits : 20 + pay.length ≤ 65535
      · obtain ⟨dg, built, _⟩ := datagram pay fits
        exact Or.inl ⟨dg, built⟩
      · obtain ⟨dg, built, _⟩ := datagram [] (by simp)
        exact Or.inr ⟨by change 20 + pay.length > 65535; omega, dg, built⟩

/-- Every IPv4 header the host refuses before a frame is one untimed refused
event on the same state: the request from above and the native refusal up. Only
`Arguments`, `NoRoute` and `TooLarge` occur. -/
theorem ipNativeRoutedInv_header_never4_event
    {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 4#usize} {why : fictionet_interface_datagrams.SendRefusal}
    (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (aged : st.q.aged = s.host.now.val)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (idKey : c.ipv4_id_key = c₀.ipv4_id_key)
    (anyIp : st.anyIp = c.any_ip) (addressed : st.addrs4 = e4) (rows : st.routes4 = r4)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (destination : rq.destination = .V4 da)
    (header : Host.header_for (ipMem R MB) s.host rq = ok (.Never why)) :
    ∃ e : IpEvolvedEv, IpEvolvedStep c₀ st e st ∧ e.PreservesSix ∧
      ipEvolvedBelow c₀ e = [] ∧
      ipEvolvedAbove c₀ e = [.request (RfcFormIpReading.ipRequestOf rq)] ∧
      ipEvolvedUp c₀ e = [.refused (sendRefusalOf why)] ∧
      ipEvolvedDown c₀ e = [] ∧ ipEvolvedTime c₀ e = none := by
  by_cases legal : why = .Arguments
  · subst legal
    obtain ⟨_, post⟩ := ipNativeRoutedInv_header_v4 inv aged destination
    have refused := post.never _ (Library.ok_inj (post.header_eq.symm.trans header))
    simp only [NativeHeaderRefusal, destination] at refused
    rcases refused with ⟨_, invalid⟩ | ⟨bad, _⟩ | ⟨_, bad, _⟩
    · have step : CountedIds4 c (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) st.q
          (.send4Refused s.host.now.val 0 (RfcFormIpReading.ipRequestOf rq) .arguments) st.q :=
        .of_any (.of_empty_same (Whole.StepSend4RefusedFacts.step ⟨fun pay length =>
          ⟨⟨rfl, fun ⟨_, dg, _, sendable, _⟩ => invalid pay length ⟨dg, sendable.1⟩⟩,
            Or.inl ⟨rfl, invalid pay length⟩⟩, Whole.uniqueEach_nil, rfl⟩)) fun _ => inv.sent4Ids.sentCountedAs inv.ident4Key
      exact ⟨.normal (.send4Refused s.host.now.val 0 (RfcFormIpReading.ipRequestOf rq) .arguments),
        (IpEvolvedStep.counted id st.q (by simp [Whole.Ev.Reconfig]) (by
          change CountedIds4 c₀ (Whole.Step (st.hostConfig c₀) ipChoices) st.q _ st.q
          rw [host]; exact step.of_key idKey)),
        by simp [IpEvolvedEv.PreservesSix, Whole.Ev.Reconfig], rfl, rfl, rfl, rfl, rfl⟩
    · cases bad
    · cases bad
  · obtain ⟨_, _, step⟩ := ipNativeRoutedInv_header_never4_selected (c₀ := c₀) inv aged host idKey anyIp addressed rows
      noStale destination header legal s.host.now.val
    obtain ⟨below, above, up, down, time⟩ := sendEv_reads (c₀ := c₀)
      (ev := .send4Refused s.host.now.val 0 (RfcFormIpReading.ipRequestOf rq) (sendRefusalOf why))
    exact ⟨_, step, sendEv_preservesSix, below, above, up, down, time⟩

#print axioms ipNativeRoutedInv_header_never4_selected
#print axioms ipNativeRoutedInv_header_never4_event

end StackGlue.Poll
