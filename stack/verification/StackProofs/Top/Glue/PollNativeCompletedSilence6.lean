import IpLayer.Top.ErrorRate
import IpLayer.Top.Unreported6
import StackProofs.Top.Glue.PollNativeRefused6

/-! # A completed IPv6 packet that ends in silence

The host says nothing about the packet a reassembly makes when it drops it whatever it is, or when its headers
lead to another Fragment header with an offset or more fragments to come. An error that needs no message is a
refusal without one, and no silence. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- Why the host says nothing about the packet `p` that a reassembly makes. -/
def SilentEnd6 (cfg : HostConfig) (loopback : Bool) (p : List UInt8) : Prop :=
  Dropped6 cfg loopback p ∨ ∃ position field, walked cfg p = .fragment position field

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {taken : TakenAddress}
  {p : List UInt8}

/-- The host has no message for the error of a completed packet that the native decoder refuses, or reads as far as an AH or
ESP: the packet is one to drop, or it is refused for an error that needs no message. -/
theorem quiet_end6 {unit : Slice U8}
    {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error} (loopback : Bool)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes unit = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_)
    (silent : v6.problem_of decoded = ok none)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit.val)) :
    Dropped6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) loopback (wire unit.val) ∨
      ∃ e, Refused6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit.val) e ∧
        e.AllowedReport (v6IsMulticast (v6Dst (wire unit.val))) .silent := by
  by_cases over : OverPadded6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire unit.val)
  · exact .inl (.inr (.inr (.inr (.inl over))))
  exact (quiet_error6 decode ipsec silent).imp_right fun ⟨e, named, stops, allowed⟩ =>
    ⟨e, refused6_of_stops decode ipsec named stops addressed over, allowed _⟩

/-- The rules let the host refuse a packet without a message when its error needs none. -/
theorem reject6_without_message {wide cfg : HostConfig} {now : Nat} {past : List Nat} {group : Bool} {e : Ipv6Error}
    {limit : icmp.Limit} (addressed : Addressed6 wide p) (wrong : Ipv6HasError (protocolConfig6 cfg) p e)
    (quiet : e.AllowedReport (v6IsMulticast (v6Dst p)) .silent) (limited : LimitInv limit past)
    (reached : limit.last.val ≤ now) : Reject6From wide cfg ipChoices now past p group e none := by
  refine ⟨addressed, none, ⟨wrong, by decide, by decide, ?_, limited.rate_limited, .inl (not_not.mpr quiet)⟩, trivial⟩
  intro tick member
  obtain ⟨sent, inside, rfl⟩ := List.mem_map.mp member
  exact (limited.past_le_last sent inside).trans (Nat.div_le_div_right reached)

#print axioms quiet_end6
#print axioms reject6_without_message

end StackGlue.Poll
