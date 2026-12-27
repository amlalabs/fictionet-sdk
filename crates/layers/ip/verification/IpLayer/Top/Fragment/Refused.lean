import IpLayer.Effect.V6.ProblemOf
import IpLayer.Lemmas.V6.ProblemReport
import IpLayer.Lemmas.V6.Silence

/-! An IPv6 packet refused without an answer is no fragment, and a packet that ends at no Fragment header
for the reader of the header chain ends at none for the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

/-- A well-formed packet refused without a Parameter Problem does not reach a Fragment header. -/
theorem no_fragment_of_silent_refusal (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (b : Bytes) (refusal : fictionet_proto_ip.ipv6.Error)
    (herr : match refusal with
      | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 b = some q.val
      | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C b err | none => False)
    (silent : IpEffect.problemOfRefusal refusal = none) (well : WellFormed6 b) (position field : Nat) :
    walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true ≠ .fragment position field := by
  intro hw
  have small : ∀ x : Usize, x.val ≤ 65575 → ¬ (x > UScalar.cast .Usize core.num.U32.MAX) := by
    intro x hx h
    have h' : U32.max < x.val := by rw [← u32_max_usize]; exact h
    have : (65575 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
    omega
  have errors (err) (found : Ipv6HasError Ipv6Walk.C b err) := fragment_error_of_decode c e4 e6 g4 g6 b err found well hw
  cases refusal with
  | OptionLimit _ =>
    exact walkFrom_not_reached_of_optionLimit c e4 e6 g4 g6 b well.2.2 well.1 well.2.1 herr (by rw [hw]; trivial)
  | FirstFragmentIncomplete =>
    simp [IpEffect.problemOfRefusal, IpEffect.problemAt, small 0#usize (Nat.zero_le _)] at silent
  | FragmentMisaligned =>
    simp [IpEffect.problemOfRefusal, IpEffect.problemAt, small 4#usize (by show 4 ≤ 65575; omega)] at silent
  | FragmentTooLong pos => simp [IpEffect.problemOfRefusal, IpEffect.problemAt, small pos (errors _ herr)] at silent
  | _ => exact errors _ herr

/-- The end of a packet's header chain does not depend on the host: none that ends elsewhere than at a
Fragment header is a fragment to it. -/
theorem no_fragment_for_host (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) {b : Bytes}
    (elsewhere : ∀ position, (ipv6Walk Ipv6Walk.C b).result ≠ .ok (.fragmentData position)) (position : Nat) :
    (ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) b).result ≠ .ok (.fragmentData position) := by
  rw [ipv6Walk_hostOf]; unfold withoutIpsec
  split
  · nofun
  · exact elsewhere position

/-- A packet with a malformed IPsec header is no fragment to the host. -/
theorem no_fragment_of_malformed (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    {b : Bytes} {at_ : Nat} (malformed : Ipv6HasError Ipv6Walk.C b (.ipsecMalformed at_)) (position : Nat) :
    (ipv6Walk (protocolConfig6 (hostOf c e4 e6 g4 g6)) b).result ≠ .ok (.fragmentData position) := by
  obtain ⟨_, stop, -⟩ := error_of_walk malformed rfl nofun nofun
  exact no_fragment_for_host c e4 e6 g4 g6 (fun _ => by rw [stop]; nofun) position

end IpLayerV6
