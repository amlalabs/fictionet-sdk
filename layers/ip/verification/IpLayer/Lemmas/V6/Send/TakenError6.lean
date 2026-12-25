import IpLayer.Top.Admission.Taken6AsHeld

/-! # An ICMPv6 error about a packet to an address taken in

The packet was destined for the node, and the error goes from an address the node holds (RFC 4443 2.2 (b)). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerV6

/-- A source allowed to the host as it is configured is allowed for an error about a packet that it
accepted with an address taken in. -/
theorem icmp6SourceAddress_taking {cfg : HostConfig} {taken : TakenAddress}
    (plain : ∀ a, cfg.anycast6 a = false)
    (unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true) {destination source : BitVec 128}
    (allowed : Icmp6SourceAddress (nodeAddresses cfg) destination source) :
    Icmp6SourceAddress (errorAddresses6 (hostConfigTaking cfg taken) cfg) destination source := by
  obtain ⟨some_, single, same, other⟩ := allowed
  have wider (a : BitVec 128) (own : cfg.own6 (natBytes 16 a.toNat) = true) :
      (hostConfigTaking cfg taken).own6 (natBytes 16 a.toNat) = true := by
    simp [hostConfigTaking, own]
  have held (a : BitVec 128) : (errorAddresses6 (hostConfigTaking cfg taken) cfg).unicastDst a ↔
      (nodeAddresses cfg).unicastDst a := by
    unfold Ipv6NodeAddresses.unicastDst errorAddresses6 nodeAddresses
    simp only [plain, Bool.false_eq_true, false_or, not_false_eq_true, true_and]
    constructor
    · rintro ⟨own | loop, notTaken, rest⟩
      · refine ⟨.inl ?_, rest⟩
        cases which : cfg.own6 (natBytes 16 a.toNat) with
        | true => rfl
        | false => exact absurd ⟨own, which⟩ notTaken
      · exact ⟨.inr loop, rest⟩
    · rintro ⟨own | loop, rest⟩
      · exact ⟨.inl (wider a own), (fun ⟨_, no⟩ => by rw [own] at no; cases no), rest⟩
      · refine ⟨.inr loop, ?_, rest⟩
        rintro ⟨wide, no⟩
        have named : taken.names6 (natBytes 16 a.toNat) = true := by
          simpa [hostConfigTaking, no] using wide
        unfold TakenAddress.names6 at named
        cases which : taken.v6 with
        | none => simp [which] at named
        | some d =>
          have single := unicast d which
          unfold unicastSource6 at single
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at single
          have same : natBytes 16 a.toNat = natBytes 16 d.val := by simpa [which] using named
          exact single.1.2 ((natBytes16_inj _ _ (u128_lt d) a.isLt same.symm).trans loop)
  refine ⟨some_, single, fun unicast => same ((held _).1 unicast), fun no => ?_⟩
  obtain ⟨own, _⟩ := other (fun unicast => no ((held _).2 unicast))
  refine ⟨wider source own, ?_⟩
  show ¬ (_ ∨ _)
  rw [plain]
  rintro (no | ⟨_, no⟩)
  · cases no
  · rw [show cfg.own6 (natBytes 16 source.toNat) = true from own] at no; cases no

/-- What the host as it is configured may send, it may send about such a packet. -/
theorem ipv6NodeMaySend_taking {cfg : HostConfig} {taken : TakenAddress} {network : Bool}
    {header : Ipv6Header} (may : Ipv6NodeMaySend (nodeAddresses cfg) network header) :
    Ipv6NodeMaySend (errorAddresses6 (hostConfigTaking cfg taken) cfg) network header := by
  obtain ⟨source, rest⟩ := may
  refine ⟨source.imp (fun own => ?_) id, rest⟩
  show (cfg.own6 _ || taken.names6 _) = true
  rw [show cfg.own6 (natBytes 16 header.src.toNat) = true from own, Bool.true_or]

/-- A packet the host accepts with the address taken in is destined for the node. -/
theorem ipv6DestinedForNode_taking {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    (ok_ : RoutedConfigOk c e4 e6 g4 g6) {taken : TakenAddress}
    (unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true) {p : Bytes} (long : 40 ≤ p.length)
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p) :
    Ipv6DestinedForNode (errorAddresses6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (hostOf c e4 e6 g4 g6)) true
      (BitVec.ofNat 128 (v6Dst p)) :=
  addressed6_destined _ (by
    rw [← own6_withTaken6 taken]
    exact own6_unspecified fun e member => (addrs6_withTaken6 ok_.addrs6_ok unicast e member).2.2.1) p long accepted

#print axioms icmp6SourceAddress_taking
#print axioms ipv6DestinedForNode_taking

end IpLayerV6
