module

public import DhcpTrace.Decide
import all DhcpTrace.Decide
public import DhcpTrace.BusyBox.Packets

public section

namespace DhcpTrace.BusyBox
open Dhcp

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem wire_of_decoded {d : Datagram}
    (h : (decode d.wire).map Reading.deviations = .ok [])
    (size : DatagramSizeOk d.wire d.destination) : WireConforms d := by
  cases hd : decode d.wire with
  | error e => simp [hd, Except.map] at h
  | ok rd =>
    refine ⟨⟨rd.msg, rd, hd, rfl, ?_⟩, size⟩
    simpa [hd, Except.map] using h

private theorem discover_wire : WireConforms discover := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

private theorem offer_wire : WireConforms offer := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

private theorem selecting_wire : WireConforms selecting := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

private theorem ack_wire : WireConforms ack := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

private theorem renewal_wire : WireConforms renewal := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

private theorem renewed_wire : WireConforms renewed := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

private theorem release_wire : WireConforms release := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

theorem staleRequest_wire : WireConforms staleRequest := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

theorem nak_wire : WireConforms nak := wire_of_decoded (by decide +kernel)
  (by decide +kernel)

theorem captured_wire : ∀ d ∈ lease.datagrams ++ [staleRequest, nak], WireConforms d := by
  simp only [LeaseCapture.datagrams, lease, List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨discover_wire, offer_wire, selecting_wire, ack_wire, renewal_wire, renewed_wire,
    release_wire, staleRequest_wire, nak_wire, List.forall_mem_nil _⟩

def option61 (d : Datagram) : Option Bytes :=
  (decode d.wire).toOption.bind fun rd => rd.msg.opts 61

/-- RFC 6842 §3 requires the three replies to echo their request's
client identifier. The NAK answered a request without option 61. -/
theorem captured_identifiers :
    [discover, selecting, renewal, release, staleRequest].map option61 =
      [some [1, 2, 0, 0, 0, 0, 2], some [1, 2, 0, 0, 0, 0, 2],
       some [1, 2, 0, 0, 0, 0, 2], some [1, 2, 0, 0, 0, 0, 2], none] ∧
    [offer, ack, renewed, nak].map option61 = [none, none, none, none] := by
  decide +kernel

theorem echoedOffer_wire : WireConforms (echoId offer) :=
  wire_of_decoded (by decide +kernel) (by decide +kernel)

theorem echoedAck_wire : WireConforms (echoId ack) :=
  wire_of_decoded (by decide +kernel) (by decide +kernel)

theorem echoedRenewed_wire : WireConforms (echoId renewed) :=
  wire_of_decoded (by decide +kernel) (by decide +kernel)

theorem echoedWires : ∀ d ∈ leaseWithEcho.datagrams, WireConforms d := by
  simp only [LeaseCapture.datagrams, leaseWithEcho, lease, List.forall_mem_cons]
  exact ⟨discover_wire, echoedOffer_wire, selecting_wire, echoedAck_wire, renewal_wire,
    echoedRenewed_wire, release_wire, List.forall_mem_nil _⟩

end DhcpTrace.BusyBox
