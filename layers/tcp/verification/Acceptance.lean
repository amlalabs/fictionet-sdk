import RfcAcceptance
import TcpLayerAcceptable
import TcpLayerUser

/-! # RFC acceptance: the TCP layer

The top theorems of `layers/tcp`, each checked against the TCP spec
(`rfc/tcp`, `TcpProtoSpec`). The mutant answers wrong on a segment Table 6
accepts. See `core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

namespace TcpLayerAcceptance

/-- An empty ACK with sequence number 0: no data, no SYN, no FIN. -/
def emptyAck : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 1, dstPort := 2, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

#rfc_acceptance TcpLayerAcceptable.acceptable_rfc
  (witness := ⟨4294967296#u64, 0#u64, 0#u32, 0#u64, emptyAck, by decide, by decide, by decide,
    by decide, by decide, by decide, trivial⟩)
  (mutant arrive.acceptable := fun _ _ _ _ => ok false)
  (refutes := fun claim => by
    have h := claim 4294967296#u64 0#u64 0#u32 0#u64 emptyAck (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    rw [Result.ok.injEq] at h
    revert h
    decide +kernel)
  (pin := 9164632786231243399)


/-! ## The user calls (`TcpLayerUser`)

Rows for the witnesses and refutations: every field the default of its
type (CLOSED, no FIN), then the state and FIN each case needs. -/

deriving instance Inhabited for fictionet_core.rtt.Interval, fictionet_core.rtt.Estimate,
  fictionet_core.rtt.TcpConfig, fictionet_core.rtt.Tcp, fictionet_proto_tcp.segment.Network,
  conn.State, conn.Opened, conn.Isn, conn.Ends, conn.Bound, conn.Reset, ring.Ring, conn.Fin,
  conn.Sending, assemble.Early, conn.Receiving, conn.Scaling, conn.Stamps, conn.Agreed,
  conn.Timers, congestion.Recovery, congestion.Congestion, conn.Nagle, conn.KeepAlive,
  conn.Answered, conn.Idle, conn.Resend, conn.Conn

/-- A row in ESTABLISHED, no CLOSE. -/
def heldRow : conn.Conn Unit :=
  { (default : conn.Conn Unit) with
    state := .Established, send := { (default : conn.Conn Unit).send with fin := .None } }

/-- A CLOSED row. -/
def closedRow : conn.Conn Unit :=
  { (default : conn.Conn Unit) with
    state := .Closed, send := { (default : conn.Conn Unit).send with fin := .None } }

/-- A row in FIN-WAIT-1 after CLOSE. -/
def closingRow : conn.Conn Unit :=
  { (default : conn.Conn Unit) with
    state := .FinWait1, send := { (default : conn.Conn Unit).send with fin := .Queued } }

/-- An active OPEN to the multicast group 224.0.0.1 (MUST-46's example
class) from 0.0.0.1, port 80. -/
def groupEnds : conn.Ends :=
  { network := .V4 1#u32 3758096385#u32, local_port := 1#u16, remote_port := 80#u16 }

theorem no_refusals (net : TcpProtoSpec.Network) :
    TcpProtoSpec.RefusedOk (Message := Unit) net [] := by
  intro pe h; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at h

#rfc_acceptance TcpLayerUser.calls_sockets
  (witness := ⟨Unit, heldRow, 0, ⟨by simp [heldRow], by simp [heldRow]⟩, by simp [heldRow], trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok (some .ConnectionClosing))
  (refutes := fun claim => by
    have h := (claim heldRow 0 ⟨by simp [heldRow], by simp [heldRow]⟩ (by simp [heldRow])).1
    simp only [heldRow, Sockets.afterCommand] at h
    exact absurd h (by simp))
  (pin := 632710891318009993)

#rfc_acceptance TcpLayerUser.calls_rfc
  (witness := ⟨Unit, Unit, closedRow, .ipv4 0 0, [], 0, no_refusals _, by simp,
    by simp [closedRow], by simp [closedRow], by simp [closedRow], by simp [closedRow],
    by simp [closedRow], [], none, trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok (some .ConnectionClosing))
  (refutes := fun claim => by
    have h := (claim closedRow (.ipv4 0 0) ([] : List (TcpProtoSpec.Entry Unit)) 0 (no_refusals _)
      (by simp) (by simp [closedRow]) (by simp [closedRow]) (by simp [closedRow])
      (by simp [closedRow]) (by simp [closedRow]) [] none).1 .ConnectionClosing rfl
    have := h ([], TcpProtoSpec.Entry.refused 0 (TcpProtoSpec.UserCall.send [] false true)
      TcpProtoSpec.CallError.connectionClosing) (by simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux])
    simp at this)
  (pin := 1691001345469771528)

#rfc_acceptance TcpLayerUser.open_active_rfc
  (witness := ⟨Unit, Unit, closedRow, .ipv4 1 3758096385, [], 0, none, groupEnds, no_refusals _,
    by simp [closedRow], by simp [groupEnds], by simp [groupEnds], rfl, trivial⟩)
  (mutant user.Conn.open_active_refusal := fun _ _ => ok none)
  (refutes := fun claim => by
    have h := (claim closedRow (.ipv4 1 3758096385) ([] : List (TcpProtoSpec.Entry Unit)) 0 none
      groupEnds (no_refusals _) (by simp [closedRow]) (by simp [groupEnds]) (by simp [groupEnds])
      rfl).2 (Or.inl rfl) (by decide)
    simp at h)
  (pin := 3395704396724580614)

#rfc_acceptance TcpLayerUser.send_after_close_rfc
  (witness := ⟨Unit, Unit, heldRow, [], 0, [], by
      intro pe h; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at h,
    by simp, by simp [heldRow, user.Conn.send_refusal], trivial⟩)
  (mutant user.Conn.send_refusal := fun _ => ok none)
  (refutes := fun claim => by
    have h := claim closingRow [TcpProtoSpec.Entry.user (Message := Unit) 0 .close] 0 []
      (by intro pe hpe; simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux] at hpe; subst hpe; trivial)
      (by simp [closingRow]) rfl
    have := h ([TcpProtoSpec.Entry.user 0 .close],
      TcpProtoSpec.Entry.user 0 (TcpProtoSpec.UserCall.send [] false true))
      (by simp [TcpProtoSpec.prefixes, TcpProtoSpec.prefixesAux])
    simp [TcpProtoSpec.Entry.closeCall] at this)
  (pin := 13103234640574530697)

end TcpLayerAcceptance
