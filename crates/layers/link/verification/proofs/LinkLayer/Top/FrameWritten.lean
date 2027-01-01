import LinkLayer.Top.Written

/-! # The frame Link writes

On Ethernet a packet goes behind 14 octets: the neighbour's address, the link's own and the type of the packet, 0800 for
IPv4 (RFC 894) and 86DD for IPv6 (RFC 2464). On bare IP the packet is the frame. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {link after : lm.State} {now : U64}
  {request : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize} {out frame : Slice U8}

private theorem header_octets {source : Std.Array U8 6#usize} {kind : U16} (room : 14 ≤ out.length)
    (write : write_header out mac source kind = ok frame) :
    frame.val = mac.val ++ source.val ++ (core.num.U16.to_be_bytes kind).val ++ out.val.drop 14 := by
  obtain ⟨_, written, octets⟩ := Library.ok_of_spec (LinkStationSend.write_header_spec out mac source kind room)
  cases Library.ok_inj (written.symm.trans write)
  exact octets

/-- The octets of the frame that `wrap_resolved` writes. -/
theorem wrap_resolved_octets (ethernet : link.medium = .Ethernet) (room : 14 ≤ out.length)
    (ran : Link.wrap_resolved lm.mem link now request mac out = ok (after, frame)) :
    frame.val = mac.val ++ link.address.val ++
      (core.num.U16.to_be_bytes (match request.next_hop with | .V4 _ => IPV4 | .V6 _ => IPV6)).val ++
      out.val.drop 14 := by
  have same := (StationLater.wrap_resolved ran).address
  cases wrap_resolved_to_run lm.mem ran with
  | bare ip => rw [ethernet] at ip; cases ip
  | v4 _ hop kind write =>
    rw [hop] at kind ⊢
    cases Library.ok_inj kind
    exact header_octets room write
  | v6 _ hop _ kind write =>
    rw [hop] at kind ⊢
    cases Library.ok_inj kind
    exact same ▸ header_octets room write

/-- To an IPv4 next hop `wrap_resolved` always writes a frame, and leaves the link as it was. -/
theorem wrap_resolved_ipv4 {hop : Std.Array U8 4#usize} (ethernet : link.medium = .Ethernet)
    (to_ : request.next_hop = .V4 hop) (room : 14 ≤ out.length) :
    ∃ frame, Link.wrap_resolved lm.mem link now request mac out = ok (link, frame) := by
  obtain ⟨frame, written, -⟩ :=
    Library.ok_of_spec (LinkStationSend.write_header_spec out mac link.address IPV4 room)
  exact ⟨frame, wrap_resolved_of_run lm.mem (.v4 ethernet to_ (by rw [to_]; rfl) written)⟩

/-- `wrap` writes nothing behind its header. -/
theorem wrap_keeps_packet (ran : lm.layer.wrap link now request out = ok (after, frame)) :
    match link.medium with
    | .Ip => frame = out
    | .Ethernet => 14 ≤ out.length → frame.val.drop 14 = out.val.drop 14 := by
  cases wrap_to_run lm.mem ran with
  | bare bare => rw [bare]
  | unknown ethernet _ => rw [ethernet]; exact fun _ => rfl
  | resolved ethernet asked wrote =>
    rw [ethernet]
    intro room
    rw [wrap_resolved_octets ((StationLater.destination_for_send asked).medium.trans ethernet) room wrote]
    exact List.drop_left' (by simp)

end LinkLayerTop
