import TcpLayer.Inv.TopInv.SynAckHeldReads

/-! # A segment due again goes, or R2 keeps it back (`ResendKept`)

Two segments are due again, with SND.NXT back at SND.UNA:

* the SYN,ACK, in SYN-RECEIVED, after a retransmission timeout or a repeated SYN of the peer;
* the segment at the front of the retransmission queue, after an expiry that no segment answered yet:
  "If the retransmission timeout expires on a segment in the retransmission queue, send the segment at
  the front of the retransmission queue again" (RFC 9293 section 3.10.8).

Until it goes the row owes it, or the layer below put it off, or the retransmission limit R2 has
passed and it can't go any more (`R2Blocked`, RFC 9293 section 3.8.3). Nothing else keeps it back: the count of
octets for Timestamps starts anew by the time the timer runs out (`StampsBehind`), and a closed window takes one
octet (`ProbeOwed`).

`DueInv.resend_kept` reads this. The user timeout of a listener's half-open connection waits for the
SYN,ACK (`TcpEffect.resendUntil`), and by this clause it waits for nothing else.

* `ResendOwed`: the part that an arriving segment's row shows by itself.
* `ResendKept.of_owed`, `of_ready`, `of_state`, `of_idle`, `of_listen`: rows that keep the clause.
* `ResendKept.of_frame`: a step that keeps what the clause reads keeps it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopStreamResendGate (R2Blocked)
set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type}

/-- The octet that goes into a closed window is owed, or no text waits. The peer's answer to it starts the count of
timeouts anew, and the window may close again after that (`Conn::zwp_acked`): the octet is owed then too. -/
def ProbeOwed (row : conn.Conn Bf Rn) : Prop :=
  row.send.una ≠ row.send.iss → row.send.window = 0#u64 ∨ row.retrans.retransmissions = 0#u8 →
    row.resend = .First ∨ row.send_buffer.len = 0#usize

/-- The segment at the front of the retransmission queue is the next to go: SND.NXT is back at SND.UNA with octets
outstanding, no octet past SND.UNA counts as retransmitted (HighRxt, RFC 6675 section 2), and this millisecond has all its
octets for Timestamps (RFC 7323 section 5.4). -/
structure Rewound (row : conn.Conn Bf Rn) : Prop where
  next : row.send.next = row.send.una
  out : row.send.una.val < row.send.max.val
  rxt : row.send_cold.rxt.val ≤ row.send.una.val
  stamps : row.send_cold.ts_bytes_at.val < row.now.val
  probe : ProbeOwed row

/-- The millisecond whose octets a connection counts for Timestamps has come, and is over when the retransmission timer
of octets in flight runs out. -/
structure StampsBehind (row : conn.Conn Bf Rn) : Prop where
  come : HasFourTuple row.state → row.send_cold.ts_bytes_at.val ≤ row.now.val
  over : row.send.una.val < row.send.max.val → row.timers.retransmit ≠ seq.FAR →
    row.send_cold.ts_bytes_at.val < row.timers.retransmit.val

/-- What a row says of a segment due again: it is owed, or was put off by the layer below, or R2 has passed for it. -/
structure ResendOwed (row : conn.Conn Bf Rn) (inc : Inc Msg) (clock : U64) : Prop where
  synAck : row.state = .SynReceived → row.send.una = row.send.iss → row.send.next = row.send.iss →
    row.send.iss.val < row.send.max.val → RowReadyOrDeferred row ∨ R2Blocked row clock
  front : Rewound row → ¬ RetransmittedOnExpiry inc.agreed (entries inc.log) →
    RowReadyOrDeferred row ∨ R2Blocked row clock

theorem ResendOwed.of_ready {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (ready : RowReadyOrDeferred row) :
    ResendOwed row inc clock :=
  ⟨fun _ _ _ _ => .inl ready, fun _ _ => .inl ready⟩

/-- A row that owes its text, its FIN and its SYN once they wait at SND.NXT owes the segment at the front: SND.MAX is no
further than the end of the text and the FIN. -/
theorem ResendOwed.of_waits {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (other : row.state ≠ .SynReceived)
    (order : row.send.iss.val ≤ row.send.una.val)
    (most : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (syn : row.send.una = row.send.iss → RowReadyOrDeferred row)
    (text : row.send.next = row.send.una → 0 < row.send_buffer.len.val → RowReadyOrDeferred row)
    (fin : ∀ at', row.send.fin = .Sent at' → RowReadyOrDeferred row) : ResendOwed row inc clock where
  synAck state := absurd state other
  front back _ := .inl (by
    by_cases waits : 0 < row.send_buffer.len.val
    · exact text back.next waits
    by_cases start : row.send.una = row.send.iss
    · exact syn start
    have past : row.send.una.val ≠ row.send.iss.val := fun same => start (UScalar.eq_of_val_eq same)
    have out := back.out
    unfold textStart at most
    cases sent : row.send.fin with
    | Sent at' => exact fin at' sent
    | None | Queued => rw [sent] at most; simp only at most; omega)

/-- A segment due again is owed, or was put off by the layer below, or R2 has passed for it. -/
structure ResendKept (row : conn.Conn Bf Rn) (inc : Inc Msg) (clock : U64) : Prop where
  synAck : row.state = .SynReceived → row.send.una = row.send.iss → row.send.next = row.send.iss →
    row.send.iss.val < row.send.max.val → RowReadyOrDeferred row ∨ R2Blocked row clock
  back : RetransmittedOnExpiry inc.agreed (entries inc.log) ∨ Rewound row
  expiry : ¬ RetransmittedOnExpiry inc.agreed (entries inc.log) → RowReadyOrDeferred row ∨ R2Blocked row clock
  stamps : StampsBehind row

/-- The clause from what the row says of a segment due again. -/
theorem ResendKept.of_owed {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (owed : ResendOwed row inc clock)
    (back : RetransmittedOnExpiry inc.agreed (entries inc.log) ∨ Rewound row) (stamps : StampsBehind row) :
    ResendKept row inc clock where
  synAck := owed.synAck
  back := back
  expiry late := owed.front (back.resolve_left late) late
  stamps := stamps

theorem ResendKept.owed {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (kept : ResendKept row inc clock) :
    ResendOwed row inc clock :=
  ⟨kept.synAck, fun _ => kept.expiry⟩

/-- A row that owes a segment, or was put off, keeps the clause. -/
theorem ResendKept.of_ready {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (ready : RowReadyOrDeferred row)
    (back : RetransmittedOnExpiry inc.agreed (entries inc.log) ∨ Rewound row) (stamps : StampsBehind row) :
    ResendKept row inc clock :=
  .of_owed (.of_ready ready) back stamps

/-- A row in any other state, with every expiry answered, keeps the clause. -/
theorem ResendKept.of_state {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (other : row.state ≠ .SynReceived)
    (answered : RetransmittedOnExpiry inc.agreed (entries inc.log)) (stamps : StampsBehind row) :
    ResendKept row inc clock where
  synAck state := absurd state other
  back := .inl answered
  expiry late := absurd answered late
  stamps := stamps

/-- With nothing in flight no segment is due again. -/
theorem ResendKept.of_idle {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (idle : row.send.una = row.send.max)
    (answered : RetransmittedOnExpiry inc.agreed (entries inc.log))
    (come : HasFourTuple row.state → row.send_cold.ts_bytes_at.val ≤ row.now.val) : ResendKept row inc clock where
  synAck _ atIss _ sent := absurd (congrArg UScalar.val (atIss.symm.trans idle)) sent.ne
  back := .inl answered
  expiry late := absurd answered late
  stamps := ⟨come, fun out => absurd (congrArg UScalar.val idle) out.ne⟩

/-- In LISTEN no segment is due again. -/
theorem ResendKept.of_listen {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (listen : row.state = .Listen)
    (stopped : row.timers.retransmit = seq.FAR) (answered : RetransmittedOnExpiry inc.agreed (entries inc.log)) :
    ResendKept row inc clock :=
  .of_state (by rw [listen]; nofun) answered
    ⟨fun four => by rw [listen] at four; exact four.elim, fun _ runs => absurd stopped runs⟩

/-- With nothing in flight every expiry has its answer. -/
theorem ResendKept.answered {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock : U64} (kept : ResendKept row inc clock)
    (idle : row.send.una = row.send.max) : RetransmittedOnExpiry inc.agreed (entries inc.log) :=
  kept.back.resolve_right fun back => back.out.ne (congrArg UScalar.val idle)

/-- Frame: the clause reads the state, the send positions, whether the log's expiries are answered, whether the row
owes a segment, whether R2 keeps it back, HighRxt, the millisecond counted for Timestamps, the retransmission timer, what
a closed window waits for, and the clocks from below. -/
theorem ResendKept.of_frame {before after : conn.Conn Bf Rn} {inc inc' : Inc Msg} {clock later : U64}
    (kept : ResendKept before inc clock)
    (ready : RowReadyOrDeferred before → RowReadyOrDeferred after)
    (le : clock.val ≤ later.val := by first | exact le_rfl | assumption | omega)
    (state : after.state = .SynReceived → before.state = .SynReceived := by first | exact id | assumption)
    (iss : after.send.iss = before.send.iss := by rfl) (una : after.send.una = before.send.una := by rfl)
    (next : after.send.next = before.send.next := by rfl) (max : after.send.max = before.send.max := by rfl)
    (blocked : R2Blocked before later → RowReadyOrDeferred after ∨ R2Blocked after later := by
      exact fun held => .inr (held.frame rfl rfl rfl rfl))
    (answered : RetransmittedOnExpiry inc.agreed (entries inc.log) →
      RetransmittedOnExpiry inc'.agreed (entries inc'.log) := by exact id)
    (over : before.send_cold.ts_bytes_at.val < before.now.val → after.send_cold.ts_bytes_at.val < after.now.val := by
      first | exact id | exact fun early => early.trans_le (by first | assumption | omega))
    (probe : Rewound before → ProbeOwed after := by exact fun back => back.probe)
    (rxt : before.send_cold.rxt.val ≤ before.send.una.val → after.send_cold.rxt.val ≤ after.send.una.val := by exact id)
    (stamps : StampsBehind before → StampsBehind after := by
      exact fun behind => ⟨fun four => (behind.come four).trans (by first | exact Nat.le_refl _ | assumption | omega),
        behind.over⟩) :
    ResendKept after inc' later := by
  have owed (due : RowReadyOrDeferred before ∨ R2Blocked before clock) :
      RowReadyOrDeferred after ∨ R2Blocked after later :=
    due.elim (.inl ∘ ready) fun held => blocked (held.mono le)
  refine ⟨fun received syn back sent => ?_, kept.back.imp answered fun old => ?_,
    fun late => owed (kept.expiry (mt answered late)), stamps kept.stamps⟩
  · rw [iss, una] at syn
    rw [iss, next] at back
    rw [iss, max] at sent
    exact owed (kept.synAck (state received) syn back sent)
  · exact ⟨by rw [next, una]; exact old.next, by rw [una, max]; exact old.out, rxt old.rxt, over old.stamps, probe old⟩

/-- The same row at a later clock. -/
theorem ResendKept.mono {row : conn.Conn Bf Rn} {inc : Inc Msg} {clock later : U64}
    (kept : ResendKept row inc clock) (le : clock.val ≤ later.val) : ResendKept row inc later :=
  kept.of_frame id le

end TcpLayerTopInv
