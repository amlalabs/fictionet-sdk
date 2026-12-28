import TcpLayer.Effect.Output.PlanEcnHold
import TcpLayer.Lemmas.Timers.Plan.ClosedOctet

/-! # The segment at the front of the retransmission queue is never held

With SND.NXT back at SND.UNA and octets outstanding the planner has a segment (`plan_sends`): text sent before waits
for neither the Nagle rule nor the sender's SWS avoidance nor an ECN hold nor the count of the initial window, one
octet goes into a closed window, and the FIN alone fits at SND.UNA. Only Timestamps could hold it, and a new
millisecond has 2^31 - 1 octets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj sub0_val)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- SND.NXT is back at SND.UNA with octets outstanding, and nothing but the window and cwnd limits what goes. -/
structure ResendGoes (row : conn.Conn B E) : Prop where
  next : row.incarnation.send.next = row.incarnation.send.una
  out : row.incarnation.send.una.val < row.incarnation.send.max.val
  stamps : row.incarnation.send_cold.ts_bytes_at.val < row.now.val
  slow : row.incarnation.congestion.recovery ≠ .Fast
  found : row.incarnation.resend ≠ .Lost
  mss : 0 < row.incarnation.agreed.send_mss.val ∧ row.incarnation.agreed.send_mss.val ≤ 65535
  cwnd : 0 < row.incarnation.congestion.cwnd.val
  edge : 0 < row.incarnation.send.window.val → row.incarnation.send.una.val < row.incarnation.send.edge.val
  probe : row.incarnation.send.window = 0#u64 → row.incarnation.resend = .First ∨ row.send_buffer.len = 0#usize
  fin : row.send_buffer.len = 0#usize → row.incarnation.send.fin = .Sent row.incarnation.send.una

section
variable {row : conn.Conn B E}

theorem ResendGoes.unsent (goes : ResendGoes row) {unsent : U64}
    (run : conn.Conn.unsent iR iM eR eM row = ok unsent) : unsent.val = row.send_buffer.len.val := by
  obtain ⟨u, read, value⟩ := unsent_total iR iM eR eM row
  obtain rfl := ok_inj (read.symm.trans run)
  have := congrArg UScalar.val goes.next
  omega

/-- A new millisecond has room for 2^31 - 1 octets. -/
theorem ResendGoes.room (goes : ResendGoes row) {room : U64}
    (run : output.Conn.ts_byte_room iR iM eR eM row = ok room) : 2147483647 ≤ room.val := by
  cases (TcpEffect.ts_byte_room_effect iR iM eR eM row room).mp run with
  | stamps_off _ => rw [seq.FAR_val]; decide
  | stamps_on _ left_ =>
    have used : TcpEffect.tsByteUsed row = 0#u64 := ite_eq_left (show _ < _ from goes.stamps)
    rw [used] at left_
    have value := TcpEffect.sub0_val left_
    have limit : (2147483647#u64 : U64).val = 2147483647 := rfl
    have none_ : (0#u64 : U64).val = 0 := rfl
    omega

theorem ResendGoes.not_held (goes : ResendGoes row) {plan : output.Plan} (short : plan.text.val ≤ 65535)
    (held : output.Conn.stamp_held iR iM eR eM row plan = ok true) : False := by
  generalize answer : true = out at held
  cases (TcpEffect.stamp_held_effect iR iM eR eM row plan out).mp held with
  | mk room =>
    have := goes.room room
    simp only [Eq.comm (a := true), Bool.and_eq_true, decide_eq_true_eq] at answer
    have over : _ < plan.text.val := answer.2
    omega

/-- The window and cwnd leave at least one octet of the text sent before. -/
theorem ResendGoes.sendable (goes : ResendGoes row) {unsent mss text : U64}
    (open_ : 0 < row.incarnation.send.window.val) (waits : 0 < unsent.val) (positive : 0 < mss.val)
    (run : output.Conn.sendable_unsent iR iM eR eM row unsent mss = ok text) : 0 < text.val := by
  have cwnd := goes.cwnd
  have edge := goes.edge open_
  have next := congrArg UScalar.val goes.next
  have out := goes.out
  have opens : TcpEffect.sendOpen row = row.incarnation.send.window :=
    ite_eq_right fun same => by have := congrArg UScalar.val same; omega
  cases (TcpEffect.sendable_unsent_effect iR iM eR eM row unsent mss text).mp run with
  | fast _ c m =>
    have := TcpEffect.min64_val c
    have := TcpEffect.min64_val m
    omega
  | allowed _ w right usable both _ _ m left_ out =>
    rw [opens] at w
    have := TcpEffect.min64_val w
    have := TcpLayerCongestion.add_ok_val right
    have := sub0_val usable
    have := TcpEffect.min64_val both
    have := TcpEffect.min64_val m
    have := sub0_val left_
    have := TcpEffect.min64_val out
    omega
  | held _ _ _ _ _ _ deny =>
    unfold TcpEffect.sendableAllowGuard at deny
    have before : row.incarnation.send.next < row.incarnation.send.max := by
      show row.incarnation.send.next.val < _
      omega
    simp [before] at deny

theorem ResendGoes.counted (goes : ResendGoes row) {unsent mss text : U64}
    (open_ : 0 < row.incarnation.send.window.val) (waits : 0 < unsent.val) (positive : 0 < mss.val)
    (run : output.Conn.sendable_counted iR iM eR eM row unsent mss = ok text) : 0 < text.val := by
  cases (TcpEffect.sendable_counted_effect iR iM eR eM row unsent mss text).mp run with
  | uncapped read _ _ _ => exact goes.sendable open_ waits positive read
  | capped read _ _ _ rest least =>
    have := goes.sendable open_ waits positive read
    have := sub0_val rest
    have := TcpEffect.min64_val least
    have := goes.out
    have := congrArg UScalar.val goes.next
    omega

/-- With no text left the FIN goes again at SND.UNA. -/
theorem ResendGoes.fin_goes (goes : ResendGoes row) (empty : row.send_buffer.len = 0#usize) {answer : Bool}
    (run : output.Conn.fin_goes iR iM eR eM row 0#u64 0#u64 = ok answer) : answer = true := by
  rw [TcpEffect.fin_goes_eq] at run
  rw [← ok_inj run]
  have at_ : core.num.U64.saturating_add row.incarnation.send.una 0#u64 = row.incarnation.send.una := by
    apply UScalar.eq_of_val_eq
    rw [core.num.U64.saturating_add_val_eq]
    scalar_tac
  simp only [TcpEffect.finGoesValue, goes.fin empty, goes.next, TcpEffect.finFits, at_]
  simp

/-- What the planner finds to send: text the window lets go, or the FIN alone. -/
theorem text_or_fin {unsent : U64} (waits : unsent.val = row.send_buffer.len.val)
    (open_ : row.send_buffer.len ≠ 0#usize → 0 < row.incarnation.send.window.val) :
    (0 < unsent.val ∧ 0 < row.incarnation.send.window.val) ∨ (unsent = 0#u64 ∧ row.send_buffer.len = 0#usize) := by
  by_cases empty : row.send_buffer.len = 0#usize
  · exact .inr ⟨UScalar.eq_of_val_eq (by rw [waits, empty]; rfl), empty⟩
  · have : row.send_buffer.len.val ≠ (0#usize : Usize).val := fun same => empty (UScalar.eq_of_val_eq same)
    have zero : (0#usize : Usize).val = 0 := rfl
    exact .inl ⟨by omega, open_ empty⟩

/-- The planner has a segment. -/
abbrev Sends (planned : output.Planned) : Prop := ∃ plan, planned = .Segment plan

theorem new_text_sends {unsent text : U64} {out : output.Planned}
    (work : 0 < text.val ∨ ∀ answer, output.Conn.fin_goes iR iM eR eM row text unsent = ok answer → answer = true)
    (run : output.Conn.plan_new_text iR iM eR eM row unsent text = ok out) : Sends out := by
  match (TcpEffect.plan_new_text_effect iR iM eR eM row unsent text _).mp run with
  | .segment .. | .persist .. | .keep_alive .. | .ack .. => exact ⟨_, rfl⟩
  | .no_ack (fin_ok := fin) (no_seg := none_) .. =>
    obtain ⟨noText, noFin⟩ := Bool.or_eq_false_iff.mp none_
    rcases work with some_ | goes
    · exact absurd some_ (of_decide_eq_false noText)
    · exact nomatch noFin.symm.trans (goes _ fin)

theorem ResendGoes.ecn_hold (goes : ResendGoes row) {unsent : U64} {out : output.Planned}
    (waits : unsent.val = row.send_buffer.len.val)
    (open_ : row.send_buffer.len ≠ 0#usize → 0 < row.incarnation.send.window.val)
    (run : output.Conn.plan_ecn_hold iR iM eR eM row unsent = ok out) : Sends out := by
  have tail (empty : unsent = 0#u64 ∧ row.send_buffer.len = 0#usize)
      (tail : TcpEffect.PlanEcnHoldTail iR iM eR eM row unsent out) : Sends out := by
    obtain ⟨rfl, empty⟩ := empty
    match tail with
    | .bare_fin .. | .keep_alive .. | .ack .. => exact ⟨_, rfl⟩
    | .no_ack (fin_ok := fin) (no_fin := none_) .. =>
      rw [goes.fin_goes empty fin, goes.fin empty] at none_
      cases none_
  match (TcpEffect.plan_ecn_hold_effect iR iM eR eM row unsent _).mp run with
  | .data .. => exact ⟨_, rfl⟩
  | .zero_text (mss_ok := mss) (ts_ok := room) (room_ok := rest) (avail_ok := sendable) (min1_ok := first)
      (min2_ok := second) (text_zero := none_) (tail_run := run) .. =>
    rcases text_or_fin waits open_ with ⟨some_, open_⟩ | empty
    · have positive := (data_mss_cold_bounds mss).2 goes.mss.1
      have := goes.sendable open_ some_ positive sendable
      have := goes.room room
      have := sub0_val rest
      have := TcpEffect.min64_val first
      have := TcpEffect.min64_val second
      have := goes.out
      have := congrArg UScalar.val goes.next
      exact absurd (show (0#u64 : U64).val < _ by have zero : (0#u64 : U64).val = 0 := rfl; omega) none_
    · exact tail empty run
  | .no_room (mss_ok := mss) (ts_ok := room) (room_ok := rest) (cannot_send := none_) (tail_run := run) .. =>
    rcases text_or_fin waits open_ with ⟨some_, _⟩ | empty
    · have positive := (data_mss_cold_bounds mss).2 goes.mss.1
      have := goes.room room
      have := sub0_val rest
      have := goes.out
      have := congrArg UScalar.val goes.next
      have zero : (0#u64 : U64).val = 0 := rfl
      unfold TcpEffect.ecnHoldCanSend at none_
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, UScalar.lt_equiv] at none_
      omega
    · exact tail empty run

theorem ResendGoes.new_tx (goes : ResendGoes row) {unsent : U64} {counted : Bool} {out : output.Planned}
    (waits : unsent.val = row.send_buffer.len.val)
    (open_ : row.send_buffer.len ≠ 0#usize → 0 < row.incarnation.send.window.val)
    (run : output.Conn.plan_new_tx iR iM eR eM row unsent counted = ok out) : Sends out := by
  have slow : TcpEffect.planNewTxInFast row = false := by
    have := goes.slow
    unfold TcpEffect.planNewTxInFast
    split <;> simp_all
  match (TcpEffect.plan_new_tx_effect iR iM eR eM row unsent counted _).mp run with
  | .ecn_hold _ run => exact goes.ecn_hold waits open_ run
  | .send .. => exact ⟨_, rfl⟩
  | .held_by_ep (cannot_send := cannot) .. => simp [TcpEffect.planNewTxCanSend, slow] at cannot
  | .zero_text (mss_ok := mss) (ts_ok := room) (text_run := sized) (fin_ok := fin) (text_zero := none_) .. =>
    exfalso
    have zero : (0#u64 : U64).val = 0 := rfl
    have room := goes.room room
    rcases text_or_fin waits open_ with ⟨some_, open_⟩ | ⟨rfl, empty⟩
    · have positive := (data_mss_cold_bounds mss).2 goes.mss.1
      cases sized with
      | no_room noRoom =>
        simp only [TcpEffect.planNewTxHasRoom, Bool.and_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt,
          UScalar.lt_equiv] at noRoom
        omega
      | direct _ sendable raw _ =>
        have raw := TcpEffect.min64_val raw
        refine none_ (show (0#u64 : U64).val < _ from ?_)
        split at sendable
        · have := goes.counted open_ some_ positive sendable
          omega
        · have := goes.sendable open_ some_ positive sendable
          omega
      | sack_cwnd_full _ _ _ fast => simp [slow] at fast
      | sack_capped _ _ _ fast => simp [slow] at fast
    · cases sized with
      | no_room _ => cases goes.fin_goes empty fin
      | direct hasRoom => simp [TcpEffect.planNewTxHasRoom] at hasRoom
      | sack_cwnd_full _ _ _ fast => simp [slow] at fast
      | sack_capped _ _ _ fast => simp [slow] at fast

theorem ResendGoes.new_ (goes : ResendGoes row) {out : output.Planned}
    (open_ : row.send_buffer.len ≠ 0#usize → 0 < row.incarnation.send.window.val)
    (run : output.Conn.plan_no_resend iR iM eR eM row = ok out) : Sends out := by
  have fin (empty : row.send_buffer.len = 0#usize) :
      0 < (0#u64 : U64).val ∨ ∀ answer, output.Conn.fin_goes iR iM eR eM row 0#u64 0#u64 = ok answer → answer = true :=
    .inr fun _ => goes.fin_goes empty
  have empty (none_ : conn.Conn.unsent iR iM eR eM row = ok 0#u64) : row.send_buffer.len = 0#usize :=
    UScalar.eq_of_val_eq (goes.unsent none_).symm
  match (TcpEffect.plan_no_resend_effect iR iM eR eM row _).mp run with
  | .ack_only (unsent_zero := none_) (no_fin := noFin) .. =>
    exact nomatch noFin.symm.trans (goes.fin (empty none_))
  | .warm_zero (unsent_zero := none_) (text_ok := planned) .. => exact new_text_sends (fin (empty none_)) planned
  | .warm_pos (unsent_ok := read) (unsent_pos := some_) (sendable_ok := sendable) (text_ok := planned) .. =>
    rcases text_or_fin (goes.unsent read) open_ with ⟨_, open_⟩ | ⟨rfl, _⟩
    · exact new_text_sends (.inl (goes.sendable open_ some_ goes.mss.1 sendable)) planned
    · exact absurd some_ (Nat.lt_irrefl _)
  | .cold (unsent_ok := read) (cold_ok := cold) .. =>
    have waits := goes.unsent read
    match (TcpEffect.plan_new_cold_effect iR iM eR eM row _ _).mp cold with
    | .limited_transmit .. => exact ⟨_, rfl⟩
    | .tx (tx_ok := tx) .. => exact goes.new_tx waits open_ tx
    | .initial (initial_ok := initial) .. =>
      match (TcpEffect.plan_new_initial_effect iR iM eR eM row _ _).mp initial with
      | .cold_tx (tx_ok := tx) .. => exact goes.new_tx waits open_ tx
      | .hot_pos (pos := some_) (counted_ok := counted) (text_ok := planned) .. =>
        rcases text_or_fin waits open_ with ⟨some_, open_⟩ | ⟨rfl, _⟩
        · exact new_text_sends (.inl (goes.counted open_ some_ goes.mss.1 counted)) planned
        · exact absurd some_ (Nat.lt_irrefl _)
      | .hot_zero (zero := none_) (text_ok := planned) .. =>
        subst none_
        exact new_text_sends (fin (UScalar.eq_of_val_eq waits.symm)) planned

/-- One segment owed again is at most an SMSS long. -/
theorem ResendGoes.short (goes : ResendGoes row) {plan : output.Plan}
    (run : output.Conn.plan_first iR iM eR eM row = ok (some plan)) : plan.text.val ≤ 65535 := by
  match (TcpEffect.plan_first_effect iR iM eR eM row _).mp run with
  | .probe .. => exact (show (1#u64 : U64).val ≤ 65535 by decide)
  | .planned (mss := size) (mss_ok := mss) (min1_ok := first) (min2_ok := second) (again_ok := again) .. =>
    rw [(TcpEffect.plan_again_fields iR iM eR eM again).2]
    have most : size.val ≤ row.incarnation.agreed.send_mss.val := by
      cases (TcpEffect.data_mss_effect iR iM eR eM row _).mp mss with
      | hot _ => exact le_rfl
      | cold _ cold => exact (data_mss_cold_bounds cold).1
    have := goes.mss.2
    have := TcpEffect.min64_val first
    have := TcpEffect.min64_val second
    omega

/-- **The segment at the front of the retransmission queue goes.** -/
theorem ResendGoes.open_ (goes : ResendGoes row) {out : output.Planned}
    (run : output.Conn.plan_open iR iM eR eM row = ok out) : Sends out := by
  have open_ (kept : row.incarnation.resend = .First → output.Conn.plan_first iR iM eR eM row = ok none)
      (text : row.send_buffer.len ≠ 0#usize) : 0 < row.incarnation.send.window.val := by
    by_contra shut
    have closed : row.incarnation.send.window = 0#u64 := UScalar.eq_of_val_eq (Nat.eq_zero_of_not_pos shut)
    cases ok_inj ((plan_first_closed iR iM eR eM ⟨goes.next, goes.out, closed, goes.slow, text, goes.mss.1⟩).symm.trans
      (kept ((goes.probe closed).resolve_right text)))
  have rewound : output.Conn.plan_path_retry iR iM eR eM row = ok none :=
    (TcpEffect.plan_path_retry_effect iR iM eR eM row _).mpr (.rewound fun same => by
      have := congrArg UScalar.val (goes.next.symm.trans same)
      have := goes.out
      omega)
  match (TcpEffect.plan_open_effect iR iM eR eM row _).mp run with
  | .syn at_ syn seg =>
    rw [(TcpEffect.plan_syn_effect iR iM eR eM row _ _).mpr (.syn at_)] at syn
    rw [← ok_inj syn, TcpEffect.segment_or_nothing_eq] at seg
    exact ⟨_, (ok_inj seg).symm⟩
  | .fresh _ no _ run => exact goes.new_ (open_ fun first => nomatch no.symm.trans first) run
  | .pathRetry .. | .pathRetryAck .. => exact ⟨_, rfl⟩
  | .pathRetryHeld _ _ _ retry _ _ => cases ok_inj (rewound.symm.trans retry)
  | .owed _ _ run =>
    match (TcpEffect.plan_owed_effect iR iM eR eM row _).mp run with
    | .direct .. | .held_ack .. => exact ⟨_, rfl⟩
    | .none (resend_none := none_) (new_ok := run) =>
      refine goes.new_ (open_ fun _ => ?_) run
      cases (TcpEffect.plan_resend_effect iR iM eR eM row _).mp none_ with
      | lost lost _ => exact absurd lost goes.found
      | first _ first => exact first
    | .held (resend_some := selected) (held_true := held) .. =>
      cases (TcpEffect.plan_resend_effect iR iM eR eM row _).mp selected with
      | lost lost _ => exact absurd lost goes.found
      | first _ first => exact (goes.not_held (goes.short first) held).elim

/-- With SND.NXT at the ISS the SYN goes. -/
theorem syn_sends {out : output.Planned} (atIss : row.incarnation.send.next = row.incarnation.send.iss)
    (open_ : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .TimeWait)
    (run : output.Conn.plan iR iM eR eM row = ok out) : Sends out := by
  have sends {flags o} (planned : output.Conn.plan_syn iR iM eR eM row flags = ok o)
      (seg : output.segment_or_nothing o = ok out) : Sends out := by
    rw [(TcpEffect.plan_syn_effect iR iM eR eM row _ _).mpr (.syn atIss)] at planned
    rw [← ok_inj planned, TcpEffect.segment_or_nothing_eq] at seg
    exact ⟨_, (ok_inj seg).symm⟩
  match (TcpEffect.plan_effect iR iM eR eM row _).mp run with
  | .ack state _ _ =>
    rcases state with state | state | state
    · exact absurd state open_.1
    · exact absurd state open_.2.1
    · exact absurd state open_.2.2
  | .syn _ planned seg => exact sends planned seg
  | .synReceived _ planned =>
    match (TcpEffect.plan_syn_received_effect _ _ _ _ _ _).mp planned with
    | .syn _ planned seg => exact sends planned seg
    | .fin .. => exact ⟨_, rfl⟩
    | .ack past _ _ _ => exact absurd atIss past
  | .opened _ run =>
    match (TcpEffect.plan_open_effect iR iM eR eM row _).mp run with
    | .syn _ planned seg => exact sends planned seg
    | .owed past .. | .pathRetry past .. | .pathRetryAck past .. | .pathRetryHeld past .. | .fresh past .. =>
      exact absurd atIss past

/-- A row past its SYN that has gone back to SND.UNA has a segment to send. -/
theorem ResendGoes.plan_sends (goes : ResendGoes row) {out : output.Planned}
    (open_ : row.incarnation.state ≠ .Closed ∧ row.incarnation.state ≠ .Listen ∧ row.incarnation.state ≠ .TimeWait)
    (syn : row.incarnation.state ≠ .SynSent ∧ row.incarnation.state ≠ .SynReceived)
    (run : output.Conn.plan iR iM eR eM row = ok out) : Sends out := by
  match (TcpEffect.plan_effect iR iM eR eM row _).mp run with
  | .ack state _ _ =>
    rcases state with state | state | state
    · exact absurd state open_.1
    · exact absurd state open_.2.1
    · exact absurd state open_.2.2
  | .syn state _ _ => exact absurd state syn.1
  | .synReceived state _ => exact absurd state syn.2
  | .opened _ run => exact goes.open_ run

end

end TcpLayerTopTimersPlan
