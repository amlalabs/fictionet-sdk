import IpLayer.Top.Error4.Refusal
import IpLayer.Top.Routed.RoomFits

/-! # What is left of a host whose memory refused an IPv4 error

`v4.refused` is run here, and the host is rebuilt around its ring: this is about the inside of a call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `v4::refused` leaves of the host for the octets `p` when the memory refused the error about them by `no`: it was due. -/
structure RefusedLost4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (cfg : HostConfig) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (own : Bool) (p : Slice U8) (why : Refused)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (no : Machines.Storage.Refusal) (left drops : List StackBoundary.Frame) : Prop where
  run : v4.refused mem s.host now cast own p why = ok host
  room : RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left False
  has_room : RoomOrFits mem s.host q.owed → drops = []
  /-- The rules allow the one request that the memory refused. -/
  asks : ({ q with owed := left } : Whole.State).Asks (longestError (wire p.val)) ∧
    ({ q with owed := left } : Whole.State).MayAsk (({ q with owed := left } : Whole.State).kept + longestError (wire p.val)) no
  inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } { q with owed := left, refused := q.refused ++ [no] }
  kept : host = { s.host with icmp := host.icmp }
  due : HopsBack4 c e4 e6 r4 r6 s q cfg now own p →
    ¬ NoErrorBack4 cfg r4 r6 { q with owed := left } now.val (wire p.val) (castOf cast) own []

end IpLayerTop
