import IpLayer.Top.WrongHeader6
import StackProofs.Top.Glue.PollEntryIpTakenAccept

/-! # An IPv6 packet whose processing an error ends

The host does not drop such a packet in silence: it is for this host, there is something in it, and its
options break no limit before the error. One it refuses for a limit it does drop in silence, and also one
that the rules count as over a limit: the error of that one needs no message (`unknownOption6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- The error `e` ends the processing of `p`, a packet for this host with something in it, and no option before
it breaks a limit. -/
structure Refused6 (cfg : HostConfig) (p : List UInt8) (e : Ipv6Error) : Prop where
  stops : Stops6 cfg p e
  addressed : Addressed6 cfg p
  something : walked cfg p ≠ .noNext
  kept : ¬ OverPadded6 cfg p

/-- The packet is not one to drop whatever it is. -/
theorem Refused6.not_dropped {cfg : HostConfig} {loopback : Bool} {p : List UInt8} {e : Ipv6Error}
    (refused : Refused6 cfg p e) (same : loopback = cfg.loopback) :
    ¬ Dropped6 cfg loopback p := by
  obtain ⟨stops, addressed, something, kept⟩ := refused
  obtain ⟨long, version, whole⟩ := wrong6_met stops.1 stops.2.2.1 stops.2.2.2.1
  rintro (truncated | bad | elsewhere | over | none_ | large)
  · rcases truncated with less | ⟨-, quiet, less⟩
    · omega
    · rcases whole with early | ⟨whole, -⟩
      · rw [quiet] at early; cases early
      · omega
  · exact bad.2 version
  · rcases elsewhere with foreign | ⟨off, scope⟩
    · exact foreign addressed
    · have on := addressed.2.2.2.2.2 scope
      rw [← same, off] at on; cases on
  · exact kept over
  · exact something none_
  · exact large.2 e stops

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {taken : TakenAddress}
  {p : Slice U8} {decoded : core.result.Result fictionet_proto_ip.ipv6.Packet fictionet_proto_ip.ipv6.Error} {e : Ipv6Error}

/-- The native decoder refuses a packet for this host, or reads it as far as an AH or ESP, and the error ends its processing. -/
theorem refused6_of_stops (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_)
    (named : hostError6 decoded = some e) (stops : Stops6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) e)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (kept : ¬ OverPadded6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val)) :
    Refused6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) e := by
  refine ⟨stops, addressed, ?_, kept⟩
  rw [walked, walkFrom_taking]
  exact (decode6_error (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) decode ipsec named).2.2 stops.2.2.1 stops.2.2.2.1

/-- The same when the host has a message for the error. -/
theorem refused6_of_decode {code pointer : Nat} (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok decoded)
    (ipsec : ∀ header, decoded = .Ok header → ∃ protocol at_, header.tail = .Ipsec protocol at_)
    (named : hostError6 decoded = some e) (report : e.report = .parameterProblem code pointer)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (kept : ¬ OverPadded6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val)) :
    Refused6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) e :=
  refused6_of_stops decode ipsec named
    (stops6_of_decode named (decode6_error (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) decode ipsec named).1 report) addressed kept

#print axioms Refused6.not_dropped
#print axioms refused6_of_stops
#print axioms refused6_of_decode

end StackGlue.Poll
