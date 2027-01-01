import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.Acquire4
import IpLayer.Top.Rfc.IpMeetsRfcAux
import RfcFormIpAcquisitionCompletion
import IpLayer.Lemmas.Setters.Redirect4Fields

/-! The ordinary IP call boundary returns unit for the actual acquisition setter. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

def ipTotalApi (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Api (Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) IpCall IpAnswerWithCompletion where
  call state now request :=
    match request with
    | .maxSizes q => do
      let sizes ← Ip.max_sizes4 mem state now q
      ok (.inl (.sizes sizes), state)
    | .pathTooBig report => do
      let next ← Ip.path_too_big mem state now report
      ok (.inl .taken, next)
    | .acquiring enabled => do
      let next ← Ip.set_acquiring4 mem state enabled
      ok (.inr (), next)
    | .loopback on => do
      let next ← Ip.set_loopback mem state on
      ok (.inr (), next)
    | .anyIp on => do
      let next ← Ip.set_any_ip mem state now on
      ok (.inr (), next)
    | .gateway4 g learned => do
      let next ← Ip.set_gateway4 mem state now g (learned.map fun (s, d, t, g, r) => (⟨s, d, t, g, r⟩ : Redirect4))
      ok (.inr (), next)
    | .reassemblyTimeout ms => do
      let (accepted, next) ← Ip.set_reassembly_timeout_ms mem state ms
      if accepted then ok (.inr (), next) else ok (.inl .refused, next)

theorem ipTotalApi_call_transport
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (request : IpCall) (admitted : (ipTransportApi mem).admits s request) :
    (ipTotalApi mem).call s now request = (do
      let (answer, next) ← (ipTransportApi mem).call s now request
      ok (.inl answer, next)) := by
  cases request with
  | maxSizes q => simp [ipTotalApi, ipTransportApi]
  | pathTooBig report => simp [ipTotalApi, ipTransportApi]
  | acquiring _ | loopback _ | reassemblyTimeout _ | anyIp _ | gateway4 _ _ =>
    exact (show False from admitted).elim

abbrev IpEvWithCompletion :=
  Ev (fictionet_interface_packets.ToIp (Slice U8)) IpLayerUp
    (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (fictionet_core.layer.PairRefusal IpLayerUp
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
    IpCall IpAnswerWithCompletion fictionet_interface_datagrams.SendRefusal

def forgetIpUnitEvent : IpEvWithCompletion → Option IpEv
  | .below b => some (.below b)
  | .offered b => some (.offered b)
  | .unsent reason => some (.unsent reason)
  | .up told => (forgetIpUnitCompletion told).map Ev.up
  | .above w => some (.above w)
  | .down d => some (.down d)
  | .deferred time => some (.deferred time)
  | .lost told => (forgetIpUnitCompletion told).map Ev.lost
  | .released => some .released
  | .failedUp token => some (.failedUp token)
  | .failed token => some (.failed token)
  | .resolving token => some (.resolving token)
  | .waiting token => some (.waiting token)

/-- The extended observation keeps the original IP relation after
erasing unit acknowledgments. Its own log matches all actual API results. -/
def IpRelWithCompletion
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hosts : Whole.Hosts)
    (c₀ : Config) (e4 : List Cidr4) (g4 : List U32) (g6 : List U128)
    (ct : Whole.State → Prop) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (log : List Whole.Ev) (calls : List IpEvWithCompletion) : Prop :=
  IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log (calls.filterMap forgetIpUnitEvent) ∧
  Kept (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) ipReadingWithCompletion log calls

theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (first : List.Forall₂ R a₁ b₁) (last : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction first with
  | nil => exact last
  | cons related _ ih => exact .cons related ih

/-- One native acquisition call returns unit and preserves the ordinary
extended reading. Projecting the new history keeps exactly the original command. -/
theorem ipRelWithCompletion_set_acquiring4
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEvWithCompletion}
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls)
    (now : U64) (enabled : Bool) :
    ∃ written, (ipTotalApi mem).call ip now (.acquiring enabled) = ok (.inr (), written) ∧
      IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written
        (log ++ [.setAcquiring4 enabled])
        (calls ++ [.above (.call (.acquiring enabled)), .up (.answer (.inr ()))]) ∧
      let clock := (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now
      (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).At clock [.setAcquiring4 enabled] ∧
        OnTime (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) log [.setAcquiring4 enabled] clock clock := by
  obtain ⟨written, run, projected⟩ := ipRelHosts_set_acquiring4 live.1 enabled
  have outer : IpRelHosts mem hosts c₀ e4 g4 g6 ct written
      (log ++ [.setAcquiring4 enabled])
      (List.filterMap forgetIpUnitEvent
        (calls ++ [.above (.call (.acquiring enabled)), .up (.answer (.inr ()))])) := by
    simpa only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      forgetIpUnitEvent, forgetIpUnitCompletion, Option.map_none] using projected
  obtain ⟨_, _, _, oldState, prior⟩ := live.1
  obtain ⟨c, e6, _, newState, readback⟩ := projected
  have atTime : (Whole.wholeAnyIds4 hosts ipChoices).At ((Whole.wholeAnyIds4 hosts ipChoices).clock log now)
      [.setAcquiring4 enabled] := by
    intro event member _ time
    obtain rfl := List.mem_singleton.mp member
    cases time
  have clockEq : (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now =
      (Whole.wholeAnyIds4 hosts ipChoices).clock log now := by
    simp only [Rfc.clock, ipRfcWithCompletion_latest]
  refine ⟨written, by simp [ipTotalApi, run], ⟨outer, ?_⟩, ?_, ?_⟩
  · have retained := live.2
    refine ⟨readback.kept.allowed, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, retained.below, tookBelow_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookBelow]
    · rw [List.flatMap_append, retained.above, tookAbove_append, List.nil_append]
      simp [ipRfcWithCompletion, ipReadingWithCompletion, ipReading, Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps, tookAbove]
    · rw [ups_append, Rfc.madeUp, List.flatMap_append]
      refine forall₂_append retained.up ?_
      exact .cons trivial .nil
    · rw [downs_append, Rfc.madeDown, List.flatMap_append]
      exact forall₂_append retained.down .nil
  · rw [clockEq]
    exact atTime
  · rw [clockEq]
    exact IpLayerSend.onTime_of_runs mem hosts c e4 e6 g4 g6 ip written log _ oldState newState
      prior.runsInit prior.inv readback.host.now readback.runsInit readback.inv _ atTime

end IpLayerTop
