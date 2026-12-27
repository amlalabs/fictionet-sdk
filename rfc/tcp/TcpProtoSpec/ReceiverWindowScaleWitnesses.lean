import TcpProtoSpec.TcpSpecFinalWitnesses

/-! # Receiver SWS avoidance with a scaled window: witnesses

RFC 9293 §3.8.6.2.2 keeps RCV.NXT+RCV.WND fixed; RFC 7323 §2.4 says that with a scaled window it
cannot always be. Both SYNs offer a shift of 2, so a window is sent in units of four octets, and
RCV.BUFF is 26 octets. The first ACK offers 26 octets. The peer fills three and the user reads them,
so the window that keeps the edge is 23 octets, which has no encoding. -/

namespace TcpProtoSpec.ReceiverWindowScaleWitnesses

open TcpProtoSpec TcpProtoSpec.TcpAuditR3Witnesses

def cfg : LocalConfig := { exWireConfig with rcvBuff := 26 }

/-- What the handshake agreed on, with the shift `shift` for this side's window. -/
def scaled (shift : Nat) : Agreed := { agreed with rcvShift := shift, sndShift := shift }

/-- The log up to the ACK that offers `window` octets. The user reads the three octets when `read`. -/
def log (read : Bool) (window : UInt16) : List (Entry Unit) :=
  [.sent (mkTx 1 1000 0 fSyn (opts := [.windowScale 2])) sMore,
    .received (mkRx 10 5000 1001 fSynAck 0 (opts := [.windowScale 2])) rMore,
    .sent (mkTx 11 1001 5001 fAck (window := 26)) sMore,
    .received (mkRx 12 5001 1001 fAck 5001 (data := [1, 2, 3])) rMore] ++
  (if read then [.user 13 (.receive [1, 2, 3])] else []) ++
  [.sent (mkTx 14 1001 5004 fAck (window := window)) sMore]

/-- The shift is in force. -/
theorem shift_agreed : rcvShiftNow (scaled 2) (proj (log true 24)) = 2 := by decide +kernel

/-- RFC 7323 §2.4, "advertise a new window that is beyond what it previously advertised": 24 octets are
the smallest window with an encoding that holds the 23, and there is room for them. -/
theorem rfc7323_2_4_next_window_accepted :
    ReceiverSwsOk cfg ecfg net (scaled 2) (log true 24) := by
  intro pe member
  simp only [log, prefixes, prefixesAux, List.cons_append, List.nil_append, ite_true,
    List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals trivial

private theorem last_ack (read : Bool) (window : UInt16) :
    ((log read window).dropLast, .sent (mkTx 14 1001 5004 fAck (window := window)) sMore) ∈
      prefixes (log read window) := by
  cases read <;> simp [log, prefixes, prefixesAux]

/-- The edge moves by less than a unit too, or by a whole one, but the window is not the next one with
an encoding: one octet over the kept window's encoding, the free room, and the encoding after it. -/
theorem other_windows_refused : ¬ ReceiverSwsOk cfg ecfg net (scaled 2) (log true 25) ∧
    ¬ ReceiverSwsOk cfg ecfg net (scaled 2) (log true 26) ∧
    ¬ ReceiverSwsOk cfg ecfg net (scaled 2) (log true 28) := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := h _ (last_ack _ _); revert this; decide +kernel)

/-- "perhaps beyond the buffer" (RFC 7323 §2.4) is not used: with the three octets unread the free room
is 23, and 24 are refused. -/
theorem beyond_the_room_refused : ¬ ReceiverSwsOk cfg ecfg net (scaled 2) (log false 24) := by
  intro h; have := h _ (last_ack _ _); revert this; decide +kernel

/-- A window that is not scaled has an encoding for each size, so the same move is refused. -/
theorem unscaled_refused : ¬ ReceiverSwsOk cfg ecfg net (scaled 0) (log true 24) := by
  intro h; have := h _ (last_ack _ _); revert this; decide +kernel

end TcpProtoSpec.ReceiverWindowScaleWitnesses
