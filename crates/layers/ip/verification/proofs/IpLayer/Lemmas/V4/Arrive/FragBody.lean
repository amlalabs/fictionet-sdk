import IpLayer.Lemmas.V4.QuietStep
import IpLayer.Lemmas.V4.Reasm.Answer4OfReassembled

/-! # What the arrival of an IPv4 fragment does

This file: `FragTaken4`, `FragHeld4`, `FragDiscardedOverlap4`, `FragBody`. The fragment itself draws no Identification,
and the message that a completed datagram may owe draws its own (`QuietStep.ids`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The fragment `p` is taken (`frag4` from `q` to `q1`): either `s'` keeps `IpInv` with `q1`, or a silent step ends the datagram it
completed, after the drops that make room for its reply (`RoomMade`). `i` are the counters of IPv4 Identifications in
between. -/
structure FragTaken4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q1 : Whole.State) (i : Whole.Ids4) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) q1
  idle : (hostIds s.host).Idle i
  after : ((IpInv mem c e4 e6 g4 g6 s' q1 ∧ q1.sent4 = q.sent4 ∧ q1.errors6 = q.errors6 ∧ i = hostIds s'.host) ∨
       (∃ drops left ev2 q2, IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) t c.path_mtu_expiry_ms.2 q1 drops left
           (IpLayerFrontFitting.RingRefuses (hostOf c e4 e6 g4 g6) { q1 with owed := left } ev2) ∧
         QuietStep mem c e4 e6 g4 g6 t q s' i { q1 with owed := left } ev2 q2))

/-- The fragment `p` is taken (`frag4` from `q` to `q1`) and `s'` holds the datagram it completed. -/
structure FragHeld4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q1 : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.frag4 t (wire p.val) (castOf link)) q1
  data : Nonempty (V4HeldData mem c e4 e6 g4 g6 s' q1)
  sent4_eq : q1.sent4 = q.sent4
  errors6_eq : q1.errors6 = q.errors6
  idle : (hostIds s.host).Idle (hostIds s'.host)

/-- A partial overlap discards the stored fragments and leaves nothing to hand up. -/
structure FragDiscardedOverlap4
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q' : Whole.State) : Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.discardOverlap4 t (wire p.val) (castOf link)) q'
  inv : IpInv mem c e4 e6 g4 g6 s' q'
  sent4_eq : q'.sent4 = q.sent4
  errors6_eq : q'.errors6 = q.errors6
  idle : (hostIds s.host).Idle (hostIds s'.host)

/-- What the arrival of an IPv4 fragment does from the state `s`, `q` that remains once the reassembly of its key
past its deadline has ended: it drops the fragment (`recv4` with no output), or takes it (`frag4`) with the datagram
it may complete, or holds the completed datagram, or discards a partial overlap (`discardOverlap4`). -/
abbrev FragBody
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (a : fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up
              (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  (a = .Done ∧ s' = s ∧
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) (castOf link) .none) q) ∨
  (a = .Done ∧ s'.host.now.val = t ∧
    ∃ q1 i, FragTaken4 mem c e4 e6 g4 g6 t link p s q s' q1 i) ∨
  (a = .Held ∧ s'.host.now.val = t ∧
    ∃ q1, FragHeld4 mem c e4 e6 g4 g6 t link p s q s' q1) ∨
  (a = .Done ∧ s'.host.now.val = t ∧
    ∃ q', FragDiscardedOverlap4 mem c e4 e6 g4 g6 t link p s q s' q')

end IpLayerV4
