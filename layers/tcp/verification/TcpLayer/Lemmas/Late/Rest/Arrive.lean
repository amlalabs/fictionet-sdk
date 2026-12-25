import TcpLayer.Effect.Arrive.TextTaken
import TcpLayer.Effect.Arrive.UpdateWindow
import TcpLayer.Lemmas.Late.HostText
import TcpLayer.Lemmas.Late.Rest.Tick
import TcpLayer.Lemmas.Late.Window.Arrival

/-! # Text that rests before and after a segment

A segment can close the window and can move SND.UNA, so text that rests after it need not have rested before it. The
steps that come before the segment (`Readied`) leave a row with nothing in flight as it stands, or close it. The segment
itself (`Received`) brings no text into the send buffer, and keeps the time of text that rests on both sides of it. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpEffect

set_option autoImplicit false

namespace TcpLayerLate

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {a b c row next : conn.Conn B E} {now : U64}

/-- A row's clock takes a later time only. -/
theorem clock_later {clock : U64} (stepped : (if now > row.now then ok now else ok row.now) = ok clock) :
    row.now.val ≤ clock.val := by
  split at stepped <;> obtain rfl := Library.ok_inj stepped
  · exact (show row.now.val < now.val by assumption).le
  · exact le_rfl

/-- The send buffer is the old one, and text counts from the same time. -/
def Held (old row : conn.Conn B E) : Prop := row.send_buffer = old.send_buffer ∧ TextKept old row

theorem Held.trans (first : Held a b) (second : Held b c) : Held a c :=
  ⟨second.1.trans first.1, first.2.trans second.2⟩

/-- A step of the row before the segment. -/
def Readied (old row : conn.Conn B E) : Prop :=
  (old.incarnation.state = .Closed → row.incarnation.state = .Closed) ∧
    (Stands old → row.incarnation.state = .Closed ∨
      (Stands row ∧ row.send_buffer = old.send_buffer ∧ (TextRests old → TextRests row ∧ TextKept old row)))

/-- The segment. -/
def Received (old row : conn.Conn B E) : Prop :=
  Stands old → TextRests row → old.send_buffer.len ≠ 0#usize ∧ (TextRests old → TextKept old row)

theorem Readied.of_same (state : row.incarnation.state = a.incarnation.state) (send : row.incarnation.send = a.incarnation.send)
    (buffer : row.send_buffer = a.send_buffer) (kept : TextRests row → TextKept a row) : Readied a row :=
  ⟨state.trans, fun stands => .inr ⟨⟨state ▸ stands.open_, send ▸ stands.acked, send ▸ stands.una⟩, buffer, fun rests =>
    have rests := rests.of_same state send buffer
    ⟨rests, kept rests⟩⟩⟩

theorem Readied.refl (row : conn.Conn B E) : Readied row row := .of_same rfl rfl rfl fun _ => .refl row

/-- A row that is not past the handshake. -/
theorem Readied.of_not (opening : ¬ Stands row) (closed : row.incarnation.state = .Closed → next.incarnation.state = .Closed) :
    Readied row next := ⟨closed, fun stands => (opening stands).elim⟩

theorem Readied.trans (first : Readied a b) (second : Readied b c) : Readied a c :=
  ⟨second.1 ∘ first.1, fun stands => (first.2 stands).elim (.inl ∘ second.1) fun ⟨mid, buffer, early⟩ =>
    (second.2 mid).imp_right fun ⟨last, buffer', late⟩ => ⟨last, buffer'.trans buffer, fun rests =>
      have early := early rests
      have late := late early.1
      ⟨late.1, early.2.trans late.2⟩⟩⟩

/-- A tick before the segment. -/
theorem Readied.of_tick (run : output.Conn.tick iR iM eR eM row now = ok next) : Readied row next := by
  refine ⟨(tick_waiter run).closed, fun stands => (tick_rests run (.inl stands.una)).imp (fun ended => ?_) fun step => ?_⟩
  · exact ended.resolve_right fun back => stands.not_opening.2.2.2 back.1
  · obtain ⟨frame, waits⟩ := step
    exact ((Readied.of_same frame.state frame.send frame.buffer fun rests since from_ =>
      ⟨frame.una_since ▸ from_.una_since, waits rests since from_.waits⟩).2 stands).resolve_left fun closed =>
        stands.not_opening.1 (frame.state.symm.trans closed)

theorem Readied.received (first : Readied a b) (closed : b.incarnation.state = .Closed → c.incarnation.state = .Closed)
    (second : Received b c) : Received a c := fun before after =>
  (first.2 before).elim (fun gone => (after.stands.not_opening.1 (closed gone)).elim) fun ⟨mid, buffer, early⟩ =>
    have late := second mid after
    ⟨buffer ▸ late.1, fun rests => (early rests).2.trans (late.2 (early rests).1)⟩

theorem Readied.toReceived (ready : Readied row next) : Received row next :=
  ready.received id fun _ rests => ⟨rests.some_text, fun _ => .refl next⟩

theorem Received.of_not (moved : ¬ Stands row) : Received row next := fun stands => (moved stands).elim

theorem Received.of_held (held : Held row next) : Received row next := fun _ rests =>
  ⟨held.1 ▸ rests.some_text, fun _ => held.2⟩

/-- `b` is `a` but for what neither the send side nor the wait reads. -/
structure SameSend (a b : conn.Conn B E) : Prop where
  state : b.incarnation.state = a.incarnation.state := by rfl
  send : b.incarnation.send = a.incarnation.send := by rfl
  buffer : b.send_buffer = a.send_buffer := by rfl
  kept : TextKept a b

theorem SameSend.received (same : SameSend a b) (second : Received b c) : Received a c := fun stands after =>
  have ⟨text, kept⟩ := second ⟨same.state ▸ stands.open_, same.send ▸ stands.acked, same.send ▸ stands.una⟩ after
  ⟨same.buffer ▸ text, fun rests => same.kept.trans (kept (rests.of_same same.state same.send same.buffer))⟩

/-- An acknowledgment of something in flight finds no row with nothing in flight. -/
theorem Received.of_ack {ack : U64} (new : row.incarnation.send.una < ack ∧ ack ≤ row.incarnation.send.max) :
    Received row next := .of_not fun stands => by
  have := congrArg UScalar.val stands.una
  have : row.incarnation.send.una.val < ack.val := new.1
  have : ack.val ≤ row.incarnation.send.max.val := new.2
  omega

/-- An arrival by the general path. -/
theorem Received.of_timer (step : Stands row → TimerStep next row) : Received row next := fun stands after => by
  have step := step stands
  have stay : next.send.una = row.send.una := after.una.trans (step.max.trans stands.una.symm)
  have live : Live next.state := by
    rcases after.opened with is | is | is | is | is | is <;> simp [Live, conn.Conn.state, is]
  have kept := step.kept stay stands.acked live
  refine ⟨after.some_text ∘ kept.drained, fun before since from_ => ?_⟩
  obtain ⟨una_since, retry⟩ := step.origins stay stands.acked stands.una
  have una_since : next.retrans.una_since = row.retrans.una_since :=
    una_since ⟨fun closed => absurd closed after.window, fun closed => absurd closed before.window⟩
  exact ⟨una_since ▸ from_.una_since,
    from_.waits.kept (step.at_now.kept stay stands.acked live) (congrArg UScalar.val step.now).ge
      (retry before.window after.window)⟩

/-- `start_wait`. -/
theorem Held.of_waited (row : conn.Conn B E) : Held row (waitedRow row) :=
  ⟨rfl, fun _ from_ => from_.of_frame id
    (retransmit := (congrArg UScalar.val (TimersWaited.of_waited row).retransmit).ge)
    (persist := (TimersWaited.of_waited row).persist.le)⟩

/-- `start_wait`, after the segment. -/
theorem Received.waited (arrived : Received row next) : Received row (waitedRow next) := fun stands after =>
  (arrived stands (after.of_same rfl rfl rfl)).imp_right fun kept before => (kept before).trans (Held.of_waited next).2

theorem Held.of_window {position ack window : U64}
    (run : arrive.Conn.update_window_scaled iR iM eR eM row position ack window = ok next) : Held row next := by
  rw [update_window_scaled_eq] at run
  obtain rfl := Library.ok_inj run
  refine .trans (b := recordWindow row position ack window) ?_ (.of_waited _)
  unfold recordWindow
  split
  · exact ⟨rfl, fun _ from_ => from_.of_frame (.imp_left fun owes => by simp [owes])⟩
  · exact ⟨rfl, fun _ from_ => from_.of_frame id⟩

theorem Held.of_taken (run : arrive.Conn.text_taken iR iM eR eM row = ok next) : Held row next := by
  rw [text_taken_eq] at run
  obtain rfl := Library.ok_inj run
  unfold textTaken
  dsimp only
  split <;> (try split) <;> exact ⟨rfl, fun _ from_ => from_.of_frame id⟩

/-- New text of the peer: a row takes the window, and then the text. -/
theorem Received.of_text {entered windowed noted taken : conn.Conn B E} {position ack window : U64}
    (update : arrive.Conn.update_window_scaled iR iM eR eM entered position ack window = ok windowed)
    (take : arrive.Conn.text_taken iR iM eR eM noted = ok taken)
    (enter : Held row entered) (note : Held windowed noted) (leave : Held taken next) : Received row next :=
  .of_held (enter.trans ((Held.of_window update).trans (note.trans ((Held.of_taken take).trans leave))))

end TcpLayerLate
