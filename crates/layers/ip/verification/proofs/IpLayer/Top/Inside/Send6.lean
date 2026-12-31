import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Top.Inside.Event
import IpLayer.Top.Inside.Limit

/-! # The event of an IPv6 packet that is sent inside

`inHost_send6`: a packet that the rules let the host send to one of its own addresses, whole, is the event `.inHost` of the log.
Its first hop is the destination, since inside the host every address of it is on its networks. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st : IpEvolvedState} {now : U64} {req : Send} {bytes : List UInt8} {tos : Nat}

/-- **A whole IPv6 packet to an address of the host itself leaves inside.** -/
theorem inHost_send6 {taken : TakenAddress} (aged : st.q.aged ≤ now.val) (takes : st.Taking c₀ now taken none)
    (self : st.ToSelf c₀ now.val req.destination)
    (built : Sends6 (hostConfigTaking (st.hostConfig c₀) taken) req ⟨req.destination, bytes, tos⟩)
    (honored : Ipv6DontFragmentHonored req [⟨req.destination, bytes, tos⟩] .sent)
    (neighbor : Ipv6NdNoFragment req [⟨req.destination, bytes, tos⟩]) (key : Whole.key6 bytes = sendKey req)
    (fits : bytes.length ≤ receives6 (st.hostConfig c₀) st.q) (class_ : tos = trafficClass6 bytes) :
    IpNativeRoutedStep c₀ st (.inHost now.val (.send6 now.val req [⟨req.destination, bytes, tos⟩] .sent) taken)
      { st with q := { st.q with sent6 := st.q.sent6 ++ [(source6 bytes, destination6 bytes)] } } := by
  have six : req.ipv6 = true := built.1
  let cfg := sizesInside (.send6 now.val req [⟨req.destination, bytes, tos⟩] .sent) st.q
    (insideHost (hostConfigTaking (st.hostConfig c₀) taken))
  have own : direct (st.q.withoutSizes.cfg6 cfg) (Whole.key6 bytes).ipv6
      (Whole.key6 bytes).source (Whole.key6 bytes).destination = true := by
    rw [key]
    have near : (st.q.withoutSizes.cfg6 cfg).onLink6 req.destination = true := rfl
    simp [sendKey, six, direct, direct6, onLinkTo6, near]
  have hop : FirstHop (st.q.withoutSizes.cfg6 cfg) st.q.withoutSizes.paths (Whole.key6 bytes) req.destination := by
    have first := FirstHop.onLink (st := st.q.withoutSizes.paths) own
    rwa [show (Whole.key6 bytes).destination = req.destination by rw [key]; rfl] at first
  have limit : receives6 (st.hostConfig c₀) st.q =
      st.q.withoutSizes.paths.sendLimit (st.q.withoutSizes.cfg6 cfg) (Whole.key6 bytes) :=
    (sendLimit6_withoutSizes (cfg := cfg) (by rw [key]; exact six) rfl).symm
  refine ⟨aged, fun _ same => (Option.some.inj same).symm, ⟨now, rfl, takes⟩, ⟨_, self, .inl rfl⟩, st.q.withoutSizes, _, [],
      ⟨rfl, rfl⟩,
    .of_taken (StepSend6Facts.step (ch := ipChoices) (paths := st.q.withoutSizes.paths) (sent6Frag' := st.q.sent6Frag) {
      ipv6 := six
      not_local_refused := nofun
      result_up := .inl ⟨by simp, rfl⟩
      df_honored := honored
      nd_no_fragment := neighbor
      frames_sent := .inr (.inl ⟨_, rfl, built, ⟨hop, ⟨rfl, rfl, rfl, fun _ inside => .inl inside, fun away => by
        cases own.symm.trans away⟩,
        .inl (fits.trans_eq limit), fits, class_⟩, rfl⟩)
      state_eq := rfl }), fun _ => rfl, by rw [List.append_nil]; rfl⟩

#print axioms inHost_send6

end IpLayerTop
