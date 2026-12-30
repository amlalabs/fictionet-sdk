import Ip.Facts.HostRules
import RfcFormIpHostAnyIds4
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Top.Inside.Event

/-! # The event of an IPv4 datagram that is sent inside

`inHost_send4`: a datagram that the rules let the host send to one of its own addresses, whole, is the event `.inHost` of the log.
Its first hop is the destination, since inside the host every address of it is on its networks. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st : IpEvolvedState} {now : U64} {cfg : HostConfig} {req : Send} {dg : Ipv4Datagram}

/-- Inside the host a datagram goes straight to its destination. -/
theorem direct4_inside {floorHeld : Bool} (built : Ipv4Built cfg 0 req dg floorHeld) :
    direct4 (insideHost cfg) req.source req.destination = true := by
  have facts := built.fields
  rcases facts.may_send.2.1 with ⟨own, -⟩ | ⟨-, -, broadcast, -⟩
  · have own : cfg.local4 (natBytes 4 dg.header.src.toNat) = true := own
    rw [facts.src_eq, natBytes_addr4 _ facts.source_len] at own
    simp [direct4, connected4, sameNet4, insideHost, own]
  · have to_ := natBytes_addr4 _ facts.destination_len
    rw [← facts.dst_eq, show dg.header.dst.toNat = 4294967295 from broadcast] at to_
    simp [direct4, ← to_, show limited4 (natBytes 4 4294967295) = true by decide]

/-- **A whole IPv4 datagram to an address of the host itself leaves inside.** -/
theorem inHost_send4 {taken : TakenAddress} {keep : Nat → Bool} {frame : StackBoundary.Frame} (aged : st.q.aged ≤ now.val)
    (takes : st.Taking c₀ now taken none) (self : st.ToSelf c₀ now.val req.destination)
    (mayForget : ∀ i, keep i = false → (st.q.pmtu4.entry i).isSome = true →
      Ipv4PmtuIncreaseAllowed now.val (st.q.pmtu4.tooBigAt i) none)
    (built : Ipv4Built (hostConfigTaking (st.hostConfig c₀) taken) 0 req dg
      (floorHeld := (st.q.pmtu4.keep keep).floorHeld (addr4 req.destination)))
    (plain : (st.hostConfig c₀).discover4 = false)
    (fits : dg.header.totalLength.toNat ≤ sendLimit4 (st.hostConfig c₀) st.q.paths st.q.pmtu4 req)
    (hands : HandsLink4 (st.hostConfig c₀) (.sent req.destination [dg]) [frame]) (alive : 0 < (st.hostConfig c₀).mdl) :
    IpNativeRoutedStep c₀ st (.inHost now.val (.send4 now.val 0 req (.sent req.destination [dg]) [frame] .sent) taken)
      { st with q := { st.q with sent4 := st.q.sent4 ++ [(now.val, (st.hostConfig c₀).mdl, dg)] } } := by
  have here : direct (insideHost (hostConfigTaking (st.hostConfig c₀) taken)) (sendKey req).ipv6 (sendKey req).source
      (sendKey req).destination = true := by
    rw [show (sendKey req).ipv6 = false from built.1]
    exact direct4_inside built
  refine ⟨aged, fun _ same => (Option.some.inj same).symm, ⟨now, rfl, takes⟩, ⟨req.destination, self, .inl rfl⟩, st.q, _, [],
      ⟨rfl, rfl⟩,
    ⟨{ st.q with sent4 := [(now.val, (st.hostConfig c₀).mdl, dg)] }, StepSend4Facts.step (ch := ipChoices) (paths := st.q.paths) {
      not_local_error := nofun
      send := ⟨keep, mayForget, dg, ⟨built, .onLink here,
        ⟨rfl, rfl, rfl, fun _ inside => .inl inside, fun away => by cases here.symm.trans away⟩, fun discovers => by cases plain.symm.trans discovers⟩, .inl ⟨fits, rfl⟩⟩
      hands_link := hands
      result_up := rfl
      ident_unique := (uniqueEach_single now.val (st.hostConfig c₀).mdl dg).mpr alive
      state_eq := rfl }, rfl⟩, fun _ => rfl, by rw [List.append_nil]; rfl⟩

end IpLayerTop
