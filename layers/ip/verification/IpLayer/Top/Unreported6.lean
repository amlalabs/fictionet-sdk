import IpLayer.Lemmas.V6.Base.UpperNotIpsec
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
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

/-- An error the rules let the host be silent about (`may`) ends the processing of its packet, or the packet is cut short,
of another version, or has a malformed AH or ESP header. -/
theorem quiet_error6 {cfg : HostConfig} {p : List UInt8} {refusal : fictionet_proto_ip.ipv6.Error} {e : Ipv6Error}
    (named : Ipv6Walk.spec6 refusal = some e) (wrong : Ipv6HasError (protocolConfig6 cfg) p e)
    (may : e = .truncated ∨ e = .badVersion ∨ (∃ at_, e = .ipsecMalformed at_) ∨ ∀ group, e.AllowedReport group .silent) :
    e = .truncated ∨ e = .badVersion ∨ (∃ at_, e = .ipsecMalformed at_) ∨
      (Stops6 cfg p e ∧ ∀ group, e.AllowedReport group .silent) := by
  rcases named6_ends named wrong with cut | version | ipsec | stops
  · exact .inl cut
  · exact .inr (.inl version)
  · exact .inr (.inr (.inl ipsec))
  · exact may.imp_right (.imp_right (.imp_right fun allowed => ⟨stops, allowed⟩))

/-- A packet the native decoder refuses, for an error the rules let the host be silent about if it names one, is one to
drop, one whose error needs no message, or one with a malformed AH or ESP header. -/
theorem unreported6 {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {taken : TakenAddress} {loopback : Bool} {p : Slice U8} {refusal : fictionet_proto_ip.ipv6.Error}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Err refusal))
    (may : ∀ err, Ipv6Walk.spec6 refusal = some err → err = .truncated ∨ err = .badVersion ∨
      (∃ at_, err = .ipsecMalformed at_) ∨ ∀ group, err.AllowedReport group .silent) :
    Dropped6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) loopback (wire p.val) ∨
      NeedsNoMessage6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) ∨
      ∃ at_, Ipv6HasError Ipv6Walk.C (wire p.val) (.ipsecMalformed at_) := by
  cases named : Ipv6Walk.spec6 refusal with
  | none => exact .inl (.inr (.inr (.inr (.inl (overPadded6_of_decode decode named)))))
  | some e =>
    have wrong := (decode6_error decode named).1
    have here : Ipv6HasError (protocolConfig6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) (wire p.val) e :=
      (ipv6HasError_hostOf c e4 e6 g4 g6 _ _).mpr wrong
    rcases quiet_error6 named here (may e named) with rfl | rfl | ⟨at_, rfl⟩ | ⟨stops, allowed⟩
    · exact .inl (.inl here)
    · exact .inl (.inr (.inl here))
    · exact .inr (.inr ⟨at_, wrong⟩)
    · exact .inr (.inl ⟨e, stops, allowed _⟩)

/-- A packet the native decoder reads to an upper layer has no error that ends its processing. -/
theorem not_stops6_of_upper {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {taken : TakenAddress} {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {pr : U8} {at_ : Usize}
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok header)) (tail : header.tail = .Upper pr at_) (e : Ipv6Error) :
    ¬ Stops6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) e := by
  rintro ⟨wrong, acts, whole, version, -⟩
  obtain ⟨-, -, found⟩ := wrong6_met ((ipv6HasError_hostOf c e4 e6 g4 g6 (wire p.val) e).mp wrong) whole version
  have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper p
  rw [decode, WP.spec_ok] at shown
  obtain ⟨result, -, -, -, -, -, -, early, -⟩ := shown
  rw [tail] at result
  rcases found with first | ⟨-, soft | ⟨es, stop, -⟩⟩
  · rw [show v6EarlyHbhError Ipv6Walk.C (wire p.val) = none from early] at first; cases first
  · rcases soft_of_upper _ _ _ result e soft with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases acts with no | no <;> cases no
  · rw [show (ipv6Walk Ipv6Walk.C (wire p.val)).result = _ from result] at stop; cases stop

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {taken : TakenAddress}
  {p : List UInt8}

/-- A packet the native decoder reads to an upper layer, and no ICMPv6, is one for a transport. -/
theorem upper6_for_transport {protocol position : Nat}
    (walk : (ipv6Walk Ipv6Walk.C p).result = .ok (.upper protocol position))
    (accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p protocol position) (other : protocol ≠ 58) :
    ∃ pr pos, Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p pr pos ∧ pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken).upper6 pr = true := by
  obtain ⟨esp, ah⟩ := walk_upper_not_ipsec walk
  exact ⟨protocol, position, accepted, other, esp, ah,
    by simp [hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf, other, esp, ah]⟩

#print axioms quiet_error6
#print axioms unreported6
#print axioms not_stops6_of_upper
#print axioms upper6_for_transport

end IpLayerTop
