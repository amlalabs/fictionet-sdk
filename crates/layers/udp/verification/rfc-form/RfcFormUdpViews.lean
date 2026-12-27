import RfcFormUdp
import FictionetInterfaceDatagrams
import FictionetLayerUdp

/-! # Named views of the chains `take_rfc` and `send_rfc` spell out

The pinned statements of `take_rfc` and `send_rfc` write some of their facts
as one chain (what IP's record says of an arrival, the room a receive queue
has, a socket holding the bootstrap permission). Each is a structure here,
one named field per fact in the statement's order, with a `<view>_iff` that
says it is the chain, proved from the structure's own chain of fields that
`mk_iff` states (`<view>_fields`), so no proof reads those chains by
position; the pinned statements are unchanged. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- What IP's record says of the arrival `a`, by name: its verdicts on the
source and the destination, how the link frame was addressed, and the
specific destination. -/
@[mk_iff ipFacts_fields]
structure IpFacts (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (a : Udp.Host.Arrival) : Prop where
  /-- The source is a directed broadcast. -/
  source_directed_broadcast :
    a.sourceDirectedBroadcast = (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class dg with
      | fictionet_interface_datagrams.DatagramSource.Broadcast => true
      | _ => false)
  /-- It came from outside. -/
  from_outside : a.fromOutside = fictionet_interface_datagrams.Datagram.from_outside dg
  /-- The source is an anycast address. -/
  source_anycast : a.sourceAnycast = (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class dg with
      | fictionet_interface_datagrams.DatagramSource.Anycast => true
      | _ => false)
  /-- The destination is a directed broadcast. -/
  directed_broadcast : a.directedBroadcast = fictionet_interface_datagrams.Datagram.directed_broadcast dg
  /-- How the link frame was addressed. -/
  link : a.link = (match (generalizing := false) fictionet_interface_datagrams.Datagram.link dg with
    | fictionet_interface_packets.LinkCast.Unicast => StackBoundary.LinkCast.unicast
    | fictionet_interface_packets.LinkCast.Multicast => StackBoundary.LinkCast.multicast
    | fictionet_interface_packets.LinkCast.Broadcast => StackBoundary.LinkCast.broadcast)
  /-- The specific destination. -/
  specific_destination : a.specificDestination =
    (match (generalizing := false) fictionet_interface_datagrams.Datagram.specific dg with
    | fictionet_interface_datagrams.Specific.Destination => some a.destination
    | fictionet_interface_datagrams.Specific.Own4 x => some (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) x.val)
    | fictionet_interface_datagrams.Specific.Unknown => none
    | fictionet_interface_datagrams.Specific.Acquiring => some a.destination)

theorem ipFacts_iff {dg : fictionet_interface_datagrams.Datagram (Slice U8)} {a : Udp.Host.Arrival} :
    (a.sourceDirectedBroadcast = (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class dg with
      | fictionet_interface_datagrams.DatagramSource.Broadcast => true
      | _ => false) ∧
      a.fromOutside = fictionet_interface_datagrams.Datagram.from_outside dg ∧
      a.sourceAnycast = (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class dg with
      | fictionet_interface_datagrams.DatagramSource.Anycast => true
      | _ => false) ∧
      a.directedBroadcast = fictionet_interface_datagrams.Datagram.directed_broadcast dg ∧
      a.link = (match (generalizing := false) fictionet_interface_datagrams.Datagram.link dg with
        | fictionet_interface_packets.LinkCast.Unicast => StackBoundary.LinkCast.unicast
        | fictionet_interface_packets.LinkCast.Multicast => StackBoundary.LinkCast.multicast
        | fictionet_interface_packets.LinkCast.Broadcast => StackBoundary.LinkCast.broadcast) ∧
      a.specificDestination =
        (match (generalizing := false) fictionet_interface_datagrams.Datagram.specific dg with
        | fictionet_interface_datagrams.Specific.Destination => some a.destination
        | fictionet_interface_datagrams.Specific.Own4 x => some (List.map (fun b : U8 => (⟨b.bv⟩ : UInt8)) x.val)
        | fictionet_interface_datagrams.Specific.Unknown => none
        | fictionet_interface_datagrams.Specific.Acquiring => some a.destination)) ↔
      IpFacts dg a := by
  simp only [ipFacts_fields]

variable {M P R : Type}

/-- The room the receive queue of `s` has, its entries `met` and octets
`pay`, by name, for options of `opts` octets. -/
@[mk_iff rxRoom_fields]
structure RxRoom (opts : Nat) (s : Socket M P) (met : Slice Meta) (pay : Slice U8) : Prop where
  /-- At least one entry. -/
  meta_pos : 0 < met.length
  /-- Room for the options and the largest data. -/
  room : opts + (Udp.maxLength - Udp.headerLen) ≤ pay.length
  /-- The octets' positions fit in `usize` twice over. -/
  pay_fit : pay.length + pay.length ≤ Usize.max
  /-- The entries' positions fit in `usize` twice over. -/
  meta_fit : met.length + met.length ≤ Usize.max
  /-- The queue holds at most its entries. -/
  len_le : s.rx.len.val ≤ met.length
  /-- Its tail is within the octets. -/
  tail_le : s.rx.tail.val ≤ pay.length
  /-- An empty queue has tail zero. -/
  empty_tail : s.rx.len.val = 0 → s.rx.tail.val = 0
  /-- A queue that holds a datagram starts within its entries, and each queued
  entry lies within the octets. -/
  front : s.rx.len.val ≠ 0 → s.rx.start.val < met.length ∧
    ∀ j, j < s.rx.len.val → ∀ m ∈ met.val[(s.rx.start.val + j) % met.length]?, m.offset.val ≤ pay.length

theorem rxRoom_iff {opts : Nat} {s : Socket M P} {met : Slice Meta} {pay : Slice U8} :
    (0 < met.length ∧ opts + (Udp.maxLength - Udp.headerLen) ≤ pay.length ∧
      pay.length + pay.length ≤ Usize.max ∧ met.length + met.length ≤ Usize.max ∧
      s.rx.len.val ≤ met.length ∧ s.rx.tail.val ≤ pay.length ∧
      (s.rx.len.val = 0 → s.rx.tail.val = 0) ∧
      (s.rx.len.val ≠ 0 → s.rx.start.val < met.length ∧
        ∀ j, j < s.rx.len.val → ∀ m ∈ met.val[(s.rx.start.val + j) % met.length]?, m.offset.val ≤ pay.length)) ↔
      RxRoom opts s met pay := by
  simp only [rxRoom_fields]

variable (rowsI : fictionet_core.layer.Rows R (Socket M P))

/-- Row `j` of `t`, among the first `n`, holds socket `s`, bound to `port`
(not zero) and holding the bootstrap permission. -/
@[mk_iff acqAt_fields]
structure AcqAt (t : R) (n : Usize) (port : U16) (j : Usize) (s : Socket M P) : Prop where
  /-- Among the first `n` rows. -/
  below : j.val < n.val
  /-- The row holds the socket. -/
  row : rowsI.row t j = ok (some s)
  /-- Bound to `port`. -/
  port_eq : s.port = port
  /-- The port is not zero. -/
  port_ne : port ≠ 0#u16
  /-- It holds the bootstrap permission. -/
  acquiring : s.bootstrap = .Acquiring

theorem acqAt_iff {t : R} {n : Usize} {port : U16} :
    (∃ j s, j.val < n.val ∧ rowsI.row t j = ok (some s) ∧ s.port = port ∧ port ≠ 0#u16 ∧
      s.bootstrap = .Acquiring) ↔ ∃ j s, AcqAt rowsI t n port j s := by
  simp only [acqAt_fields]

/-- Row `i` of `t`, among the first `n`, holds socket `s`, bound (port not
zero) as the receive port `p` names it: its port, the remote it filters on
(read by `rem`) and its local address (read by `loc`). -/
@[mk_iff portRow_fields]
structure PortRow (t : R) (n : Usize) (p : Udp.Host.ReceivePort)
    (rem : Option (fictionet_core.addresses.Address × U16) → Option (Udp.Host.Address × Nat))
    (loc : Option fictionet_core.addresses.Address → Option (List UInt8)) (i : Usize)
    (s : Socket M P) : Prop where
  /-- Among the first `n` rows. -/
  below : i.val < n.val
  /-- The row holds the socket. -/
  row : rowsI.row t i = ok (some s)
  /-- Bound to a port. -/
  port_ne : s.port ≠ 0#u16
  /-- `p`'s port is the socket's. -/
  port : p.port = s.port.val
  /-- `p`'s remote is the one the socket filters on. -/
  remote : p.remote = rem s.remote
  /-- `p`'s address is the socket's local address. -/
  address : p.address.map Udp.Host.Address.octets = loc s.address

theorem portRow_iff {t : R} {n : Usize} {p : Udp.Host.ReceivePort}
    {rem : Option (fictionet_core.addresses.Address × U16) → Option (Udp.Host.Address × Nat)}
    {loc : Option fictionet_core.addresses.Address → Option (List UInt8)} :
    (∃ i s, i.val < n.val ∧ rowsI.row t i = ok (some s) ∧ s.port ≠ 0#u16 ∧ p.port = s.port.val ∧
      p.remote = rem s.remote ∧ p.address.map Udp.Host.Address.octets = loc s.address) ↔
      ∃ i s, PortRow rowsI t n p rem loc i s := by
  simp only [portRow_fields]

end UdpLayerRfc
