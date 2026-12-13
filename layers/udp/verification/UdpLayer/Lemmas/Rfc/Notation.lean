import DatagramsInterface.Effect.DatagramHasIpv6Header
import UdpLayer.Lemmas.Rfc.Find
import UdpLayer.Lemmas.Rfc.Verdict

/-! # Statement notations

Each map between translated values and `rfc/udp`'s is written in the
statements of `take_rfc` and `send_rfc` through these notations, which leave no
constant behind. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

set_option quotPrecheck false in
/-- The arrival's IP header addresses are the translated addresses' octets. -/
scoped notation:max "fromIp " src:max dst:max a:max =>
  match (generalizing := false) src, dst with
  | fictionet_core.addresses.Address.V4 s, fictionet_core.addresses.Address.V4 d =>
      (a).source = octs s.val ∧ (a).destination = octs d.val
  | fictionet_core.addresses.Address.V6 s, fictionet_core.addresses.Address.V6 d =>
      (a).source = octs s.val ∧ (a).destination = octs d.val
  | _, _ => False

set_option quotPrecheck false in
/-- What IP's record says of the arrival is what the arrival says: its
verdicts on the source and destination, how the link frame was addressed,
and the specific destination (the header destination, an own IPv4 address,
or none). -/
scoped notation:max "ipFacts " dg:max a:max =>
  (a).sourceDirectedBroadcast = (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class dg with
      | fictionet_interface_datagrams.DatagramSource.Broadcast => true
      | _ => false) ∧
  (a).fromOutside = fictionet_interface_datagrams.Datagram.from_outside dg ∧
  (a).sourceAnycast = (match (generalizing := false) fictionet_interface_datagrams.Datagram.source_class dg with
      | fictionet_interface_datagrams.DatagramSource.Anycast => true
      | _ => false) ∧
  (a).directedBroadcast = fictionet_interface_datagrams.Datagram.directed_broadcast dg ∧
  (a).link = (match (generalizing := false) fictionet_interface_datagrams.Datagram.link dg with
    | fictionet_interface_packets.LinkCast.Unicast => StackBoundary.LinkCast.unicast
    | fictionet_interface_packets.LinkCast.Multicast => StackBoundary.LinkCast.multicast
    | fictionet_interface_packets.LinkCast.Broadcast => StackBoundary.LinkCast.broadcast) ∧
  (a).specificDestination =
    (match (generalizing := false) fictionet_interface_datagrams.Datagram.specific dg with
    | fictionet_interface_datagrams.Specific.Destination => some (a).destination
    | fictionet_interface_datagrams.Specific.Own4 x => some (octs x.val)
    | fictionet_interface_datagrams.Specific.Unknown => none
    | fictionet_interface_datagrams.Specific.Acquiring => some (a).destination)

set_option quotPrecheck false in
/-- A socket's local address, as octets, or none for every local address. -/
scoped notation:max "localOf " o:max =>
  match (generalizing := false) o with
  | none => (none : Option (List UInt8))
  | some (fictionet_core.addresses.Address.V4 x) => some (octs x.val)
  | some (fictionet_core.addresses.Address.V6 x) => some (octs x.val)

set_option quotPrecheck false in
/-- `as_ref` and `as_mut` give the same slice, and what is written back
through `as_mut` with that length is what `as_ref` then gives. -/
scoped notation:max "lawful " r:max m:max =>
  ∀ x, ∃ s back, core.convert.AsRef.as_ref r x = ok s ∧
    core.convert.AsMut.as_mut m x = ok (s, back) ∧
    ∀ s', Slice.length s' = Slice.length s → core.convert.AsRef.as_ref r (back s') = ok s'

set_option quotPrecheck false in
/-- The remote a socket filters on, as a receive port names it. -/
scoped notation:max "remoteOfN " r:max =>
  Option.map (fun x : fictionet_core.addresses.Address × U16 =>
    ((match (generalizing := false) x.1 with
      | fictionet_core.addresses.Address.V4 y => Udp.Host.Address.v4 (octs y.val) (by simp)
      | fictionet_core.addresses.Address.V6 y => Udp.Host.Address.v6 (octs y.val) (by simp)),
      x.2.val)) r

set_option quotPrecheck false in
/-- The IP options IP handed up with the datagram: the octets of its packet
after the fixed IPv4 (20 octets) or IPv6 (40 octets) header, up to where the
datagram starts (RFC 1122 3.4: "The parameter opt contains all the IP options
received in the datagram"); none when the record's start is not past the
fixed header. -/
scoped notation:max "optionsOf " dg:max =>
  (let fixed := if DatagramsEffect.datagramIsIpv6 dg then 40 else 20
   let start := (fictionet_interface_datagrams.Datagram.start dg).val
   let «end» := (fictionet_interface_datagrams.Datagram.end dg).val
   if fixed ≤ start ∧ start ≤ «end» ∧ «end» ≤ (fictionet_interface_datagrams.Datagram.packet dg).length ∧
       «end» - fixed ≤ 65535 then
     octs (((fictionet_interface_datagrams.Datagram.packet dg).val.drop fixed).take (start - fixed))
   else [])

theorem remoteOf_eq (r : Option (fictionet_core.addresses.Address × U16)) :
    (remoteOfN r) = remoteOf r := by
  rcases r with _ | ⟨_ | _, _⟩ <;> rfl

theorem localOf_eq (o : Option fictionet_core.addresses.Address) : (localOf o) = localOcts o := by
  rcases o with _ | ⟨_⟩ | ⟨_⟩ <;> rfl

theorem fromIp_eq (src dst : fictionet_core.addresses.Address) (a : Udp.Host.Arrival) :
    (fromIp src dst a) = FromIp src dst a := by
  rcases src with ⟨_⟩ | ⟨_⟩ <;> rcases dst with ⟨_⟩ | ⟨_⟩ <;> rfl

end UdpLayerRfc
