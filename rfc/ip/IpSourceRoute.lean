import IpReassemble4

/-!
# A host forwards a source-routed datagram (RFC 791 3.1, RFC 1122 3.3.5)

"a host MAY be able to act as an intermediate hop in a source route,
forwarding a source-routed datagram to the next specified hop"
(RFC 1122 3.3.5). `Ipv4IncompleteRouteAllowed` says how. A datagram from 192.0.2.1 to
this host, 192.0.2.2, carries a Loose Source and Record Route whose next
address is 198.51.100.7. The host forwards it there (`lsrr_forward`): the next
address replaces the destination, its own address replaces that entry of the
route, the pointer grows by four, and the TTL drops by one. Delivering it
locally is not allowed (`lsrr_not_accepted`).
-/

namespace FictionetSpec.Ip
namespace Witness

/-- UDP from 192.0.2.1 to 192.0.2.2, IHL 7: Loose Source and Record Route
(type 131, length 7, pointer 4, route 198.51.100.7), End of Option List, then
eight data octets. -/
def lsrrBytes : Bytes :=
  withChecksum [0x47, 0, 0, 36, 0, 21, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
    131, 7, 4, 198, 51, 100, 7, 0] 10 ++ [0x30, 0x39, 0, 53, 0, 8, 0, 0]

def lsrrDatagram : Ipv4Datagram := meaningOf lsrrBytes

theorem lsrr_options :
    lsrrDatagram.header.options = [.looseSourceRoute 4 [0xC6336407], .endOfList] := by
  unfold lsrrDatagram meaningOf; decide +kernel

/-- The datagram as forwarded: destination 198.51.100.7, the route now holding
192.0.2.2 with pointer 8, TTL 63. -/
def lsrrForwardedHeader : Ipv4Header :=
  { lsrrDatagram.header with
    dst := 0xC6336407
    ttl := 63
    options := [Ipv4Option.looseSourceRoute 8 [0xC0000202], Ipv4Option.endOfList]
    checksum := 0 }

def lsrrForwarded : Ipv4Datagram :=
  { header := lsrrForwardedHeader, payload := lsrrDatagram.payload }

/-- Arrived on interface 0, leaves on interface 0, own address 192.0.2.2. -/
def routeCtx : Ipv4SourceRouteContext :=
  { outgoingAddress := 0xC0000202, timestampTime := none, clockMs := 0, residenceSeconds := none,
    arrivalInterface := 0, outgoingInterface := 0 }

theorem lsrr_forward (onLink : BitVec 32 → Prop) :
    Ipv4IncompleteRouteAllowed false onLink routeCtx lsrrDatagram (.forward lsrrForwarded 0xC6336407) := by
  refine ⟨?_, ⟨_, by rw [lsrr_options]; exact List.mem_cons_self .., by decide⟩, Or.inl rfl,
    0xC6336407, 8, [0xC0000202], ?_, ?_, rfl, rfl⟩
  · unfold lsrrDatagram meaningOf; decide +kernel
  · rw [lsrr_options]
    refine ⟨?_, ?_⟩
    · have dst : lsrrDatagram.header.dst = 0xC0000202 := by unfold lsrrDatagram meaningOf; decide +kernel
      rw [dst]; unfold SourceRouteStep routeLen; decide
    · refine ⟨rfl, fun i op op' h h' => ?_⟩
      match i with
      | 0 => cases h; cases h'; decide
      | 1 => cases h; cases h'; decide
      | _ + 2 => simp at h
  · have ttl : lsrrDatagram.header.ttl = 64 := by unfold lsrrDatagram meaningOf; decide +kernel
    unfold Ipv4TtlForward lsrrForwarded lsrrForwardedHeader; rw [ttl]; decide

/-- The host may not deliver it: it is not at its final destination. -/
theorem lsrr_not_accepted (cfg : Ipv4HostConfig) (arrivedFromNetwork : Bool) :
    ¬ Ipv4HostAccepts cfg arrivedFromNetwork lsrrDatagram := by
  intro h
  exact h.2.2 ⟨_, by rw [lsrr_options]; exact List.mem_cons_self .., by decide⟩

end Witness
end FictionetSpec.Ip
