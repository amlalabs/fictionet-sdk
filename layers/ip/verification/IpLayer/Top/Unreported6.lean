import IpLayer.Lemmas.V6.Base.UpperNotIpsec
import IpLayer.Lemmas.V6.Silence
import IpLayer.Top.WrongHeader6

/-! # Silence about an IPv6 packet with an error

The host has no message for some errors. Then the rules ask for none, or the packet is cut short or of
another version. A packet that reads to an upper layer has no error to be silent about, and is for a transport when it is no
ICMPv6. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {taken : TakenAddress}

/-- A packet the native decoder refuses, or reads as far as an AH or ESP, and the host has no message for is one to drop, or
an error that needs no message ends its processing. -/
theorem quiet_error6 {loopback : Bool} {p : Slice U8}
    {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_)
    (silent : v6.problem_of decoded = ok none) :
    Dropped6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) loopback (wire p.val) ∨
      ∃ e, hostError6 decoded = some e ∧ Stops6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) e ∧
        (∀ group, e.AllowedReport group .silent) ∧ ¬ Unrecognized6 e := by
  cases named : hostError6 decoded with
  | none => exact .inl (.inr (.inr (.inr (.inl (overPadded6_of_decode decode named)))))
  | some e =>
    have wrong : Ipv6HasError (protocolConfig6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) (wire p.val) e :=
      (decode6_error (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) decode ipsec named).1
    rcases named6_ends named wrong with rfl | rfl | stops
    · exact .inl (.inl wrong)
    · exact .inl (.inr (.inl wrong))
    · exact .inr ⟨e, rfl, stops, ((named_error_silent ipsec silent named).resolve_left stops.2.2.1).resolve_left stops.2.2.2.1⟩

/-- A packet the native decoder reads to an upper layer has no error that ends its processing. -/
theorem not_stops6_of_upper {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {pr : U8} {at_ : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (tail : header.tail = .Upper pr at_) (e : Ipv6Error) :
    ¬ Stops6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) e := by
  rintro ⟨wrong, acts, whole, version, -⟩
  have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [decode, WP.spec_ok, ← wire_eq] at shown
  have result := shown.1
  rw [tail] at result
  rcases (ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) e).mp wrong with ⟨here, -⟩ | ⟨-, -, -, _, field, -⟩
  · exact refused_not_upper here acts whole version _ _ result
  · simp [ipsecField, result, Ipv6Walk.tailSpec] at field

/-- A packet the native decoder reads to an upper layer, and no ICMPv6, is one for a transport. -/
theorem upper6_for_transport {p : List UInt8} {protocol position : Nat}
    (walk : (ipv6Walk Ipv6Walk.C p).result = .ok (.upper protocol position))
    (accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p protocol position) (other : protocol ≠ 58) :
    ∃ pr pos, Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p pr pos ∧ pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken).upper6 pr = true := by
  obtain ⟨esp, ah⟩ := walk_upper_not_ipsec walk
  exact ⟨protocol, position, accepted, other, esp, ah,
    by simp [hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf, other, esp, ah]⟩

#print axioms quiet_error6
#print axioms not_stops6_of_upper
#print axioms upper6_for_transport

end IpLayerTop
