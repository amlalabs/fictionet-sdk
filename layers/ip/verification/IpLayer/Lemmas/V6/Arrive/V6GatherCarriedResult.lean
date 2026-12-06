import IpLayer.Lemmas.V6.Arrive.V6GatherKeepZero
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.V6.Reasm.V6HeldData

/-! The arrival and reassembly facts returned by the IPv6 gather proof. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- An IPv6 fragment's arrival from `s`, `q`: the expiry `pre` logged ahead of it, the state `s1`, `q0`
it leaves, and what the fragment then does (`FragBody6`). -/
structure GatherArrival6
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (tableOk : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly) → Prop)
    (heldOk : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Whole.State → Prop)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  pre_ok : ArrivalPre6 mem c e4 e6 g4 g6 (if now > s.host.now then now else s.host.now) s s1 q q0 pre zeroOk
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  table : tableOk q0.reasm
  sent4_eq : q0.sent4 = q.sent4
  body : FragBody6 mem c e4 e6 g4 g6 t (if now > s.host.now then now else s.host.now) cast p at_f h.field.val
    s1 q0 a s' tableOk heldOk

/-- What `v6.gather` gives for an IPv6 fragment: the arrival `a`, the state `s'`,
and the expiry logged ahead of it with the state it leaves (carried invariant). -/
structure V6GatherCarriedPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (live : Prop) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  gather_ok : v6.gather mem s now cast p h at_f = ok (a, s')
  arrival : ∃ s1 q0 pre, GatherArrival6 mem c e4 e6 g4 g6 s q now t cast p h at_f a s'
        (V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6))) (ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
        (V6HeldCarried mem c e4 e6 g4 g6 live) s1 q0 pre

end IpLayerV6
