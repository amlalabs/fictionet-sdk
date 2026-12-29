import LinkLayer.Effect.Wrap
import LinkLayer.Effect.WrapResolved
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Step.Station

/-! # The destination station of an IPv4 packet on Ethernet

`Station` says which hardware address it is, for a link with the history `LinkTold told s`. The
stack asks `header` and then `wrap`, or `send_to` and then `wrap_resolved`; each frame written has
that address in its first six octets, whatever the time given to the second call. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {told : List (Nat × List U8)} {s ready s_ : lm.State} {request : fictionet_interface_packets.Frame U32}
  {hop : Std.Array U8 4#usize} {now : U64} {out out_ : Slice U8}

/-- A row of the ARP table in date at the time of the link holds a pair that a call of `Link::learn` or
an ARP frame named, and it is of no group and no broadcast address. -/
theorem LinkTold.entry (h : LinkTold told s) {row : Neighbour} (member : row ∈ LinkLearn.rows s)
    (live : LinkLearn.Live row s.now) :
    ¬ LinkLearn.Group s row.address ∧ (row.address.val, row.link.val) ∈ told :=
  h.rows row member live

private theorem prepared_station (h : LinkTold told s) (ethernet : s.medium = .Ethernet) (to_ : request.next_hop = .V4 hop)
    {len least : Usize} {mac : Std.Array U8 6#usize}
    (prepared : Link.prepare_header lm.mem s request = ok (.Now ⟨len, mac, least⟩, ready)) :
    ready.medium = .Ethernet ∧ Link.destination_for_send lm.mem ready request.next_hop = ok (some mac, ready) ∧
      Station told s (core.num.U32.from_be_bytes hop) mac.val := by
  have coherent := h.called.choose_spec.ready.2.1.1
  obtain ⟨_, chosen, medium⟩ := ethernet_header_destination coherent ethernet prepared
  have headed := (send_to_header_now lm.mem s ready request len least mac prepared).2
  have after : LinkTold told ready := h.other (.header headed)
  exact ⟨medium, chosen, station_of_frame (header_preserves_coherent coherent headed).1
    (after.station (to_ ▸ chosen))⟩

private theorem written (ethernet : ready.medium = .Ethernet) (to_ : request.next_hop = .V4 hop)
    {mac : Std.Array U8 6#usize} (room : 14 ≤ out.length)
    (ran : Link.wrap_resolved lm.mem ready now request mac out = ok (s_, out_)) : out_.val.take 6 = mac.val := by
  cases (wrap_resolved_effect lm.mem ready now request mac out (s_, out_)).mp ran with
  | bare ip => rw [ethernet] at ip; cases ip
  | v6 _ other _ _ _ => rw [to_] at other; cases other
  | v4 _ _ _ write =>
    obtain ⟨_, run, octets, _⟩ := LinkLayerNdWire.write_header_spec out mac ready.address _ room
    obtain rfl := Library.ok_inj (run.symm.trans write)
    rw [octets, List.append_assoc, List.append_assoc]
    exact List.take_left' mac.property

/-- **The address `send_to` answers is the station of the next hop.** -/
theorem send_to_station (h : LinkTold told s) (ethernet : s.medium = .Ethernet) (to_ : request.next_hop = .V4 hop)
    {mac : Std.Array U8 6#usize} (sent : Link.send_to lm.mem s request = ok (.Now mac, ready)) :
    Station told s (core.num.U32.from_be_bytes hop) mac.val :=
  (prepared_station h ethernet to_ (ethernet_send_to_prepared ethernet sent)).2.2

/-- **The frame `wrap` writes, after `header` answered that it may go, is for the station of the next hop.** -/
theorem wrap_station (h : LinkTold told s) (ethernet : s.medium = .Ethernet) (to_ : request.next_hop = .V4 hop)
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (answered : lm.layer.header s request = ok (.Now hd, ready)) (room : 14 ≤ out.length)
    (ran : lm.layer.wrap ready now request out = ok (s_, out_)) :
    Station told s (core.num.U32.from_be_bytes hop) (out_.val.take 6) := by
  obtain ⟨mac, prepared, _⟩ := send_to_of_header lm.mem answered
  obtain ⟨medium, chosen, station⟩ := prepared_station h ethernet to_ prepared
  rw [written medium to_ room ((wrap_to_destination lm.mem medium chosen now out).symm.trans ran)]
  exact station

/-- **The frame `wrap_resolved` writes, to the address `send_to` answered, is for the station of the
next hop.** -/
theorem wrap_resolved_station (h : LinkTold told s) (ethernet : s.medium = .Ethernet)
    (to_ : request.next_hop = .V4 hop) {mac : Std.Array U8 6#usize}
    (sent : Link.send_to lm.mem s request = ok (.Now mac, ready)) (room : 14 ≤ out.length)
    (ran : Link.wrap_resolved lm.mem ready now request mac out = ok (s_, out_)) :
    Station told s (core.num.U32.from_be_bytes hop) (out_.val.take 6) := by
  obtain ⟨medium, _, station⟩ := prepared_station h ethernet to_ (ethernet_send_to_prepared ethernet sent)
  rw [written medium to_ room ran]
  exact station

end LinkLayerTop
