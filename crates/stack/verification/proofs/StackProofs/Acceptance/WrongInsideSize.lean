import StackProofs.Acceptance.Inside

/-! # A stack that sends its own host no more than a link takes

The router of a link may name an MTU of 1280 octets, and a path may be known to take no more. A stack that for this refuses a
packet to an address of its own host, though the host receives packets of that length, is refused (`link_sized_refuted`): that
packet crosses no link. This is about one step of IP. `short_fits`: there are such packets for every host. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackAccept.WrongInside

/-- An IPv6 packet without extension headers has a header of 40 octets and its data. -/
private theorem built_length {cfg : HostConfig} {req : Send} {f : StackBoundary.Frame} (built : Ipv6Built cfg req f)
    (bare : req.options = []) :
    f.bytes.length = 40 + req.payload.length := by
  obtain ⟨-, -, -, -, pk, off, encodes, -, tail, -, none_, -, -, -, -, body, -⟩ := built
  obtain ⟨-, size, meaning, -⟩ := encodes
  obtain rfl := (none_ bare).2
  unfold ipv6Meaning at meaning
  split at meaning
  · split at meaning
    · obtain rfl := Option.some.inj meaning
      dsimp only at tail body
      rw [← body, tail, slice, List.length_take, List.length_drop, Ipv6Tail.offset]
      omega
    · cases meaning
  · cases meaning

theorem link_sized_refuted {c₀ : Config} {st st' : IpEvolvedState} {now : Nat} {req : SendRequest} {taken : TakenAddress}
    (bare : req.optionLength = 0) (fits : 40 + req.length ≤ receives6 (st.hostConfig c₀) st.q) :
    ¬ st.InsideStep c₀ now (.send6Refused req .tooLarge) taken st' := by
  rintro ⟨-, -, -, -, q, q', _, ⟨rfl, -⟩, ⟨_, step, -⟩, -⟩
  obtain ⟨refused, -⟩ := step
  let payload : List UInt8 := List.replicate req.length 0
  have long : payload.length = req.length := List.length_replicate
  have none_ : optionsLength req.optionLength payload = 0 := by rw [bare]; exact ite_self 0
  have sends : (req.send payload).options = [] ∧ (req.send payload).payload = payload := by
    simp only [SendRequest.send, none_]
    exact ⟨ite_self [], rfl⟩
  obtain ⟨six, -, ⟨none_, -⟩ | ⟨-, ⟨no, -⟩ | ⟨no, -⟩ | ⟨-, ⟨⟨f, built⟩, longer⟩ | ⟨big, -⟩, -⟩ | no⟩, -⟩ :=
    refused.resolve_left (fun barred => barred.2.1 bare) payload long
  · exact none_ rfl
  · cases no
  · cases no
  · have longer := longer f built
    rw [built_length built sends.1, sends.2, long] at longer
    have finds : (st.hostConfig c₀).discover6 = true := rfl
    simp [State.withoutSizes, State.cfg6, HostConfig.withLinkMtu6, sizesInside, receives6, insideHost, hostConfigTaking,
        HostPaths.sendLimit, discovers,
      HostPaths.estimate, HostPaths.pmtuOf, HostPaths.pathOf, firstHopMtu, sentTo, sendKey, six, finds] at longer
    simp only [receives6] at fits
    omega
  · rw [sends.2, long] at big
    simp only [receives6] at fits
    omega
  · cases no

/-- A host with a device of 1280 octets or more receives each packet of up to 1240 octets of data, so there is something to
refuse. -/
theorem short_fits {cfg : HostConfig} {q : State} {n : Nat} (device : 1280 ≤ cfg.mtu6)
    (short : n ≤ 1240) : 40 + n ≤ receives6 cfg q := by
  simp only [receives6]
  omega

end StackAccept.WrongInside
