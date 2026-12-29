import TcpLayer.Effect.Output.Plan
import TcpLayer.Lemmas.Late.TextFrom
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Timers.Waits

/-! # Text that rests behind an open window keeps the time it waits from

`RestKept law old row`: when `row` stands open with nothing in flight and text behind an open window, so did `old`,
and what `old` said of the time its text waits from (`TextCounts`) holds of `row`. The relation is one of rows alone
and goes from step to step, so a call that writes rows many times keeps it when each write does. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {a b c : conn.Conn B E} {since : Nat}

/-- The connection is open with nothing in flight, and text waits behind an open window. -/
structure TextRests (row : conn.Conn B E) : Prop where
  opened : TcpEffect.Opened row.incarnation.state
  acked : row.incarnation.send.iss.val < row.incarnation.send.una.val
  una : row.incarnation.send.una = row.incarnation.send.max
  next : row.incarnation.send.next = row.incarnation.send.una
  text : 0 < row.send_buffer.len.val
  window : row.incarnation.send.window ≠ 0#u64

theorem TextRests.waits {row : conn.Conn B E} (rests : TextRests row) : TcpLayerTopTimersWaits.Waits row :=
  .of_text (by rw [rests.next, Nat.sub_self]; exact rests.text)

/-- The text of the row waits from `since` at the latest, and the row is one whose planner holds text only for the
window or for the octets of this millisecond. -/
structure TextCounts (law : PoolProofs.Lawful eR eM) (row : conn.Conn B E) (since : Nat) : Prop
    extends TextFrom row since where
  counted : row.incarnation.send_cold.ts_bytes_at.val ≤ row.incarnation.retrans.una_since.val
  sack : TcpLayerSackInv.SackBoardInv law row
  mss : row.incarnation.congestion.mss.val ≤ 65535
  retry_end : row.flight.retry_end.val ≤ row.incarnation.send.max.val
  not_fast : row.incarnation.congestion.recovery ≠ .Fast
  smss_pos : 0 < row.incarnation.congestion.mss.val
  cwnd_pos : 0 < row.incarnation.congestion.cwnd.val
  unprobed : row.incarnation.retrans.probe_ms = 0#u64
  unowed : row.incarnation.retrans.probe_owed = .No
  mss_pos : 0 < row.incarnation.agreed.send_mss.val
  initial : row.incarnation.send.max.val ≤ row.incarnation.send.iss.val + 1 → row.incarnation.send_cold.iw_sent = 0#u64

/-- `row` is `old` in all that `TextRests` and `TextCounts` read but the timers, the clock and what is owed. -/
structure RestFrame (old row : conn.Conn B E) : Prop where
  state : row.incarnation.state = old.incarnation.state := by rfl
  send : row.incarnation.send = old.incarnation.send := by rfl
  buffer : row.send_buffer = old.send_buffer := by rfl
  sacked : row.sacked = old.sacked := by rfl
  retry_end : row.flight.retry_end.val ≤ old.flight.retry_end.val := by exact le_rfl
  una_since : row.incarnation.retrans.una_since = old.incarnation.retrans.una_since := by rfl
  first : row.incarnation.retrans.first_handoff = old.incarnation.retrans.first_handoff := by rfl
  retry : row.incarnation.retrans.retry_since = old.incarnation.retrans.retry_since := by rfl
  counted : row.incarnation.send_cold.ts_bytes_at = old.incarnation.send_cold.ts_bytes_at := by rfl
  iw_sent : row.incarnation.send_cold.iw_sent = old.incarnation.send_cold.iw_sent := by rfl
  mss : row.incarnation.congestion.mss = old.incarnation.congestion.mss := by rfl
  recovery : row.incarnation.congestion.recovery = old.incarnation.congestion.recovery := by rfl
  cwnd : 0 < old.incarnation.congestion.mss.val → 0 < old.incarnation.congestion.cwnd.val →
    0 < row.incarnation.congestion.cwnd.val := by exact fun _ => id
  probe_ms : row.incarnation.retrans.probe_ms = old.incarnation.retrans.probe_ms := by rfl
  probe_owed : old.incarnation.send.window ≠ 0#u64 →
    row.incarnation.retrans.probe_owed = old.incarnation.retrans.probe_owed := by exact fun _ => rfl
  send_mss : row.incarnation.agreed.send_mss = old.incarnation.agreed.send_mss := by rfl

theorem RestFrame.trans (first : RestFrame a b) (second : RestFrame b c) : RestFrame a c where
  state := second.state.trans first.state
  send := second.send.trans first.send
  buffer := second.buffer.trans first.buffer
  sacked := second.sacked.trans first.sacked
  retry_end := second.retry_end.trans first.retry_end
  una_since := second.una_since.trans first.una_since
  first := second.first.trans first.first
  retry := second.retry.trans first.retry
  counted := second.counted.trans first.counted
  iw_sent := second.iw_sent.trans first.iw_sent
  mss := second.mss.trans first.mss
  recovery := second.recovery.trans first.recovery
  cwnd smss := second.cwnd (first.mss ▸ smss) ∘ first.cwnd smss
  probe_ms := second.probe_ms.trans first.probe_ms
  probe_owed opens := (second.probe_owed (first.send ▸ opens)).trans (first.probe_owed opens)
  send_mss := second.send_mss.trans first.send_mss

/-- The row is past the handshake with nothing in flight. -/
structure Stands (law : PoolProofs.Lawful eR eM) (row : conn.Conn B E) : Prop where
  open_ : TcpEffect.Opened row.incarnation.state ∨ row.incarnation.state = .TimeWait
  acked : row.incarnation.send.iss.val < row.incarnation.send.una.val
  una : row.incarnation.send.una = row.incarnation.send.max
  board : TcpLayerSackInv.SackBoardInv law row

theorem TextRests.some_text (rests : TextRests a) : a.send_buffer.len ≠ 0#usize := fun none_ => by
  have text := rests.text
  simp [none_] at text

private theorem not_opening {state : conn.State} (open_ : TcpEffect.Opened state ∨ state = .TimeWait) :
    state ≠ .Closed ∧ state ≠ .Listen ∧ state ≠ .SynSent ∧ state ≠ .SynReceived := by
  rcases open_ with (is | is | is | is | is | is) | is <;> simp [is]

theorem Stands.not_opening {law : PoolProofs.Lawful eR eM} (stands : Stands law a) : a.incarnation.state ≠ .Closed ∧
    a.incarnation.state ≠ .Listen ∧ a.incarnation.state ≠ .SynSent ∧ a.incarnation.state ≠ .SynReceived :=
  TcpLayerLate.not_opening stands.open_

theorem Stands.of_same {law : PoolProofs.Lawful eR eM} (stands : Stands law a)
    (state : b.incarnation.state = a.incarnation.state) (send : b.incarnation.send = a.incarnation.send)
    (sacked : b.sacked = a.sacked) : Stands law b where
  open_ := state ▸ stands.open_
  acked := send ▸ stands.acked
  una := send ▸ stands.una
  board := by simpa only [TcpLayerSackInv.SackBoardInv, send, sacked] using stands.board

theorem TextRests.not_opening (rests : TextRests a) : a.incarnation.state ≠ .Closed ∧ a.incarnation.state ≠ .Listen ∧
    a.incarnation.state ≠ .SynSent ∧ a.incarnation.state ≠ .SynReceived :=
  TcpLayerLate.not_opening (.inl rests.opened)

theorem TextRests.of_same (rests : TextRests a) (state : b.incarnation.state = a.incarnation.state)
    (send : b.incarnation.send = a.incarnation.send) (buffer : b.send_buffer = a.send_buffer) : TextRests b where
  opened := state ▸ rests.opened
  acked := send ▸ rests.acked
  una := send ▸ rests.una
  next := send ▸ rests.next
  text := buffer ▸ rests.text
  window := send ▸ rests.window

theorem RestFrame.rests (frame : RestFrame a b) (rests : TextRests b) : TextRests a :=
  rests.of_same frame.state.symm frame.send.symm frame.buffer.symm

theorem RestFrame.counts {law : PoolProofs.Lawful eR eM} (frame : RestFrame a b) (counts : TextCounts law a since)
    (opens : a.incarnation.send.window ≠ 0#u64) (waits : TextWaitsFrom b since) : TextCounts law b since where
  waits
  una_since := frame.una_since ▸ counts.una_since
  counted := by rw [frame.counted, frame.una_since]; exact counts.counted
  sack := by simpa only [TcpLayerSackInv.SackBoardInv, frame.send, frame.sacked] using counts.sack
  mss := frame.mss ▸ counts.mss
  retry_end := by rw [frame.send]; exact frame.retry_end.trans counts.retry_end
  not_fast := frame.recovery ▸ counts.not_fast
  smss_pos := frame.mss ▸ counts.smss_pos
  cwnd_pos := frame.cwnd counts.smss_pos counts.cwnd_pos
  unprobed := frame.probe_ms.trans counts.unprobed
  unowed := (frame.probe_owed opens).trans counts.unowed
  mss_pos := frame.send_mss ▸ counts.mss_pos
  initial := by rw [frame.send, frame.iw_sent]; exact counts.initial

/-- When text rests in `row` it rested in `old`, and it still waits from the same time. -/
def RestKept (law : PoolProofs.Lawful eR eM) (old row : conn.Conn B E) : Prop :=
  TextRests row → TextRests old ∧ ∀ since, TextCounts law old since → TextCounts law row since

variable {law : PoolProofs.Lawful eR eM}

theorem RestKept.refl (row : conn.Conn B E) : RestKept law row row := fun rests => ⟨rests, fun _ => id⟩

theorem RestKept.trans (first : RestKept law a b) (second : RestKept law b c) : RestKept law a c := fun rests =>
  have ⟨mid, late⟩ := second rests
  have ⟨old, early⟩ := first mid
  ⟨old, fun since counts => late since (early since counts)⟩

theorem RestKept.of_frame (frame : RestFrame a b)
    (waits : TextRests b → ∀ since, TextWaitsFrom a since → TextWaitsFrom b since) : RestKept law a b := fun rests =>
  ⟨frame.rests rests, fun since counts => frame.counts counts (frame.rests rests).window (waits rests since counts.waits)⟩

/-- No text rests in a row that is not open. -/
theorem RestKept.of_ended (ended : ¬ TcpEffect.Opened b.incarnation.state) : RestKept law a b :=
  fun rests => (ended rests.opened).elim

end TcpLayerLate
