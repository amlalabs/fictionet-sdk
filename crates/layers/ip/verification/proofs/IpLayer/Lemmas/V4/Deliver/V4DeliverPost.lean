import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V4.Base.Quoted
import IpLayer.Lemmas.SpecFields.HostStep

/-! # IP layer proofs: V4 Deliver result

This file: `V4DeliverSettled`, `V4DeliverPost`, what `v4_deliver_spec` states. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host `h1` the owed frames `ds` settle to (leaving the state `q0`), by name. -/
structure V4DeliverSettledHost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (ds : List StackBoundary.Frame) (q0 : Whole.State)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h1 } q0
  limit_last : h1.limit.last = s.host.limit.last
  ident4_eq : h1.ident4 = s.host.ident4
  none_dropped : (ds = [] → h1 = s.host)
  now_eq : (ds ≠ [] → h1.now.val = max (min now.val (U64.max - 1)) s.host.now.val)

/-- The step `e` from the settled host `h1` and state `q0` to `q'` that delivers the datagram `p`, by name. -/
structure V4DeliverStepped
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h1 h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q0 : Whole.State) (e : Whole.Ev) (q' : Whole.State) :
    Prop where
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 e q'
  ids : IpLayerId4.IdsStep c q0 (IpLayerId4.hostIds h1) e q' (IpLayerId4.hostIds h')
  below : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [.input (.ipv4 (wire p.val) (castOf link))]
  above : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = []
  up : (match (generalizing := false) a with
       | .Done => (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = []
       | .Up u => ∃ u', (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [u'] ∧ ReadUp4 u u' ∧
           (∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
       | _ => False)
  down : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = []
  time : (((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none ∧ h'.now = s.host.now) ∨
       ((Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t ∧
         h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val))
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } q'
  limit_last : h'.limit.last = s.host.limit.last
  sent4 : q'.sent4 = q.sent4
  errors6 : q'.errors6 = q.errors6

/-- The bail-out of `v4.deliver`: an ICMPv4 message left while a message that fits is still
owed, by name. -/
structure V4DeliverBailed
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ds : List StackBoundary.Frame) (q0 : Whole.State) :
    Prop where
  arrival_done : a = .Done
  limit_last : h'.limit.last = s.host.limit.last
  ident4_eq : h'.ident4 = s.host.ident4
  control : ∀ link, Whole.controlOnly (hostOf c e4 e6 g4 g6) [] (.input (.ipv4 (wire p.val) link))
  /-- The owed queue, settled at the arrival's time, still holds a message. -/
  owed_left : IpLayerFrontFitting.LeftOwed mem s.host now
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } q0
  none_dropped : (ds = [] → h' = s.host)

/-- A multicast arrival `v4.deliver` takes: addressed to the host, to a class D destination
the host is a member of, neither local nor a broadcast, by name. -/
structure V4MulticastArrival (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) : Prop where
  addressed : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
  class_d : h.destination.val / 2 ^ 28 = 14
  member : IsGroup4 g4 h.destination
  not_local : ¬ IsLocal4 e4 h.destination
  not_broadcast : ¬ IsBcast4 e4 h.destination

/-- The owed frames `v4.deliver` settles first (`ds`, each an `outTooBig` at `t`, leaving the
state `q0`), the host `h1` after it, and what the delivery of the datagram `p` then does. -/
structure V4DeliverSettled
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ds : List StackBoundary.Frame) (q0 : Whole.State) (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (ds.map (Whole.Ev.outTooBig t)) q0
  q0_eq : q0 = { q with owed := q0.owed }
  now_ticked : ds ≠ [] → h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  host : V4DeliverSettledHost mem c e4 e6 g4 g6 s now ds q0 h1
  outcome : (∃ e q', V4DeliverStepped mem c e4 e6 g4 g6 s q now t link p a h1 h' q0 e q') ∨
   V4DeliverBailed mem c e4 e6 g4 g6 s q now p a h' ds q0

/-- What `v4.deliver` does with a whole IPv4 datagram `p`: its run to the arrival `a` and host
`h'`, never a refusal or a hold, and the settled frames and outcome. -/
structure V4DeliverPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (a, h')
  not_refused : match (generalizing := false) a with | .Refused _ | .Held => False | _ => True
  settle : ∃ (ds : List StackBoundary.Frame) (q0 : Whole.State) (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
    V4DeliverSettled mem c e4 e6 g4 g6 s q now t link p a h' ds q0 h1

end IpLayerV4
