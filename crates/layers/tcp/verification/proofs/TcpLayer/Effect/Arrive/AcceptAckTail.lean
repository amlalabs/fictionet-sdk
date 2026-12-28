import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.ZwpAcked
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.Arrive.RecordWindow
import TcpLayer.Effect.Arrive.TakeWindow
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # What `Conn::accept_ack` writes after the SACK entry

After the entry into recovery `accept_ack` takes the window, marks the first octet to go again when
the window closed after an expiry, answers a zero-window probe, arms the idle timer and runs
`after_ack`. `accept_ack_tail` reads all of it up to `after_ack` at once: the row `after_ack` gets is
the row before with the fields of `TailWrites` written over, and the retransmission timer kept. Every
other field is the old one by definition, so a proof about another field ends with `rfl`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The fields these steps may write. -/
structure TailWrites where
  window : U64
  wl1 : U64
  wl2 : U64
  taken : U64
  edge : U64
  owes : Bool
  resend : conn.Resend
  cold_mask : U8
  probe_answered : conn.Answered
  probe_seen : Bool
  probe_ms : U64
  probe_owed : conn.Probe
  una_since : U64
  retry_since : U64
  probe_since : U64
  retransmissions : U8
  r1_advised : Bool
  timers : conn.Timers
  has_rx_ack_window : Bool
  last_rx_ack_window : U16
  keep_alive_at : U64
  user_timeout_at : U64

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `row` with these fields written over. -/
def TailWrites.on (writes : TailWrites) (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    owes := writes.owes
    incarnation := { row.incarnation with
      send := { row.incarnation.send with
        window := writes.window, wl1 := writes.wl1, wl2 := writes.wl2, taken := writes.taken,
        edge := writes.edge }
      resend := writes.resend, cold_mask := writes.cold_mask
      probe_answered := writes.probe_answered
      retrans := { row.incarnation.retrans with
        una_since := writes.una_since, retry_since := writes.retry_since
        probe_since := writes.probe_since, retransmissions := writes.retransmissions
        r1_advised := writes.r1_advised, probe_seen := writes.probe_seen, probe_ms := writes.probe_ms
        probe_owed := writes.probe_owed }
      timers := writes.timers
      has_rx_ack_window := writes.has_rx_ack_window, last_rx_ack_window := writes.last_rx_ack_window
      keep_alive_at := writes.keep_alive_at, user_timeout_at := writes.user_timeout_at } }

/-- The fields as they stand in `row`. -/
def TailWrites.of (row : conn.Conn B E) : TailWrites where
  window := row.incarnation.send.window
  wl1 := row.incarnation.send.wl1
  wl2 := row.incarnation.send.wl2
  taken := row.incarnation.send.taken
  edge := row.incarnation.send.edge
  owes := row.owes
  resend := row.incarnation.resend
  cold_mask := row.incarnation.cold_mask
  probe_answered := row.incarnation.probe_answered
  probe_seen := row.incarnation.retrans.probe_seen
  probe_ms := row.incarnation.retrans.probe_ms
  probe_owed := row.incarnation.retrans.probe_owed
  una_since := row.incarnation.retrans.una_since
  retry_since := row.incarnation.retrans.retry_since
  probe_since := row.incarnation.retrans.probe_since
  retransmissions := row.incarnation.retrans.retransmissions
  r1_advised := row.incarnation.retrans.r1_advised
  timers := row.incarnation.timers
  has_rx_ack_window := row.incarnation.has_rx_ack_window
  last_rx_ack_window := row.incarnation.last_rx_ack_window
  keep_alive_at := row.incarnation.keep_alive_at
  user_timeout_at := row.incarnation.user_timeout_at

/-- `later` is `row` with fields of `TailWrites` written over and the retransmission timer kept. -/
def TailStep (row later : conn.Conn B E) : Prop :=
  later = (TailWrites.of later).on row ∧
    later.incarnation.timers.retransmit = row.incarnation.timers.retransmit

theorem TailStep.trans {row mid later : conn.Conn B E} (first : TailStep row mid)
    (second : TailStep mid later) : TailStep row later := by
  refine ⟨second.1.trans ?_, second.2.trans first.2⟩
  rw [first.1]
  rfl

private theorem refresh_tail {row later : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM row = ok later) : TailStep row later := by
  obtain ⟨mask, refreshed⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM row
  cases Library.ok_inj (refreshed.symm.trans run)
  exact ⟨rfl, rfl⟩

private theorem zwp_acked_tail {row later : conn.Conn B E}
    (run : alive.Conn.zwp_acked iR iM eR eM row = ok later) : TailStep row later := by
  cases (zwp_acked_effect iR iM eR eM row later).mp run with
  | beforeSyn _ refresh => exact .trans (mid := zwpAckedBeforeSyn row) ⟨rfl, rfl⟩ (refresh_tail refresh)
  | afterSyn _ refresh =>
    refine .trans (mid := zwpAckedAfterSyn row) ⟨rfl, ?_⟩ (refresh_tail refresh)
    unfold zwpAckedAfterSyn
    dsimp only
    split <;> rfl

private theorem record_window_tail {row later : conn.Conn B E} {position ack window : U64}
    (run : arrive.Conn.record_window iR iM eR eM row position ack window = ok later) :
    TailStep row later := by
  rw [record_window_eq] at run
  cases Library.ok_inj run
  unfold recordWindow
  split <;> exact ⟨rfl, rfl⟩

private theorem window_tail (row : conn.Conn B E) (window : U64) :
    TailStep row (takeWindowWithWindow row window) := ⟨rfl, rfl⟩

private theorem closed_since_tail (una ack : U64) (before taken : conn.Conn B E) :
    TailStep taken (closedSince una ack before taken) := by
  unfold closedSince
  split <;> exact ⟨rfl, rfl⟩

/-- Starting the wait for the window writes only `TailWrites`. -/
theorem waited_tail (row : conn.Conn B E) : TailStep row (waitedRow row) := by
  unfold waitedRow
  rcases waitTimers_cases row with same | ⟨-, -, -, moved⟩
  · rw [same]
    exact ⟨rfl, rfl⟩
  · rw [moved]
    exact ⟨rfl, rfl⟩

private theorem take_window_tail {row later : conn.Conn B E} {position una ack window : U64}
    (run : arrive.Conn.take_window iR iM eR eM row position una ack window = ok later) :
    TailStep row later := by
  obtain @⟨taken, windowRun, rfl⟩ := (take_window_effect iR iM eR eM _ _ _ _ _ _).mp run
  have first : TailStep row taken := by
    cases windowRun with
    | matched update => exact record_window_tail update
    | shrunk_zero update _ _ _ zwp =>
      exact ((record_window_tail update).trans (window_tail _ _)).trans (zwp_acked_tail zwp)
    | shrunk_nonzero update => exact (record_window_tail update).trans (window_tail _ _)
  exact (first.trans (closed_since_tail _ _ row taken)).trans (waited_tail _)

/-- The window update writes only `TailWrites`. -/
theorem TailStep.of_window {before entered windowed : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    (window : AcceptAckWindow iR iM eR eM before entered seg ack offered windowed) :
    TailStep entered windowed := by
  cases window with
  | take _ _ _ taken =>
    exact .trans (mid := acceptAckRxWindow entered seg.window) ⟨rfl, rfl⟩ (take_window_tail taken)
  | keep => exact ⟨rfl, rfl⟩

/-- The steps between the entry into recovery and `after_ack` write only `TailWrites`. -/
theorem TailStep.of_steps {before entered windowed probed last : conn.Conn B E} {seg : arrive.Seg}
    {ack offered : U64}
    (window : AcceptAckWindow iR iM eR eM before entered seg ack offered windowed)
    (probe : AcceptAckZwp iR iM eR eM entered (resendIntoClosed windowed) probed)
    (idle : AcceptAckIdle iR iM eR eM probed last) : TailStep entered last := by
  have first : TailStep entered (resendIntoClosed windowed) :=
    (TailStep.of_window window).trans ⟨rfl, rfl⟩
  have second : TailStep entered probed := by
    cases probe with
    | acked _ zwp => exact first.trans (zwp_acked_tail zwp)
    | keep => exact first
  cases idle with
  | on _ arm =>
    rw [arm_idle_eq] at arm
    cases Library.ok_inj arm
    exact second.trans ⟨rfl, rfl⟩
  | off => exact second

/-- The rest of `accept_ack` after the entry into recovery, read back: `after_ack` ran on a row that
differs from `entered` in `TailWrites` alone. -/
theorem accept_ack_tail {before entered : conn.Conn B E} {seg : arrive.Seg} {ack offered : U64}
    {out : arrive.Step × conn.Conn B E}
    (run : AcceptAckRest iR iM eR eM before entered seg ack offered = ok out) :
    ∃ last, TailStep entered last ∧ arrive.Conn.after_ack iR iM eR eM last = ok out := by
  obtain ⟨_, _, last, window, probe, idle, after⟩ := accept_ack_rest_inv iR iM eR eM run
  exact ⟨last, .of_steps window probe idle, after⟩

end TcpEffect
