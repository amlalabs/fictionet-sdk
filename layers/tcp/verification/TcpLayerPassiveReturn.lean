import FictionetLayerTcp

/-! # The passive return and the flushed close

`passive_back_to_listen` (RFC 9293 §3.10.7.4): a passively opened
SYN-RECEIVED row goes back to LISTEN, adding the octets SEND queued to the
abandoned report, unless the application has called CLOSE, in which case it
reports the abort and closes with its buffers flushed (`close_flushed`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerPassiveReturn

private theorem ok_ne_vis {α : Type} (y : α) (e) (k) :
    (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem ok_ne_div {α : Type} (y : α) :
    (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem ok_inj {α : Type} {a b : α} (h : (Result.ok a : Result α) = Result.ok b) : a = b := by
  have := congrArg Result.match h
  simpa using this

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = Result.ok b) : ∃ a, x = Result.ok a ∧ f a = Result.ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok b := h
    rw [bind_vis] at h'; exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok b := h
    rw [bind_div] at h'; exact absurd h'.symm (ok_ne_div _)

/-- A passive return adds the discarded SEND octets to the pending report. -/
def abandoned_send_report (reports : conn.Reports) (queued : Usize) : conn.Reports :=
  if UScalar.cast .U64 queued > 0#u64 then
    { reports with
      abandoned := core.num.U64.saturating_add reports.abandoned (UScalar.cast .U64 queued),
      pending := true }
  else reports

/-- Whether the application has closed its side: a FIN is queued or sent. -/
def userClosed (fin : conn.Fin) : Bool :=
  match fin with
  | .None => false
  | .Queued => true
  | .Sent _ => true

theorem userClosed_of_open {fin : conn.Fin} (h : fin = .None) : userClosed fin = false := by
  rw [h]; rfl

theorem userClosed_of_closed {fin : conn.Fin} (h : fin ≠ .None) : userClosed fin = true := by
  cases fin with
  | None => exact absurd rfl h
  | Queued => rfl
  | Sent _ => rfl

/-- `closed_by_user` reads `userClosed` of the row's FIN. -/
theorem closed_by_user_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    arrive.Conn.closed_by_user iR iM eR eM c = ok (userClosed c.incarnation.send.fin) := by
  unfold arrive.Conn.closed_by_user
  cases c.incarnation.send.fin <;> simp [userClosed, bind_ok]

/-- A passive opening after CLOSE bypasses LISTEN and reports the abort
before discarding its buffers. -/
theorem passive_after_user_close {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c d : conn.Conn B E) (run : arrive.Conn.passive_back_to_listen iR iM eR eM c = ok d)
    (closed : c.incarnation.send.fin ≠ .None) :
    arrive.Conn.close_flushed iR iM eR eM
      { c with reports := { c.reports with close := .Aborted, pending := true } } = ok d := by
  unfold arrive.Conn.passive_back_to_listen at run
  rw [closed_by_user_spec, userClosed_of_closed closed, bind_ok, ite_eq_left rfl] at run
  exact run

/-- A passive return of a row whose application kept its socket open keeps
the listener row and adds its abandoned SEND report. -/
theorem passive_back_to_listen_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c d : conn.Conn B E) (run : arrive.Conn.passive_back_to_listen iR iM eR eM c = ok d)
    (openSocket : c.incarnation.send.fin = .None) :
    ∃ listener, arrive.Conn.listen_again iR iM eR eM c = ok listener ∧
      d = { listener with reports := abandoned_send_report listener.reports c.send_buffer.len } := by
  unfold arrive.Conn.passive_back_to_listen at run
  rw [closed_by_user_spec, userClosed_of_open openSocket, bind_ok] at run
  simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok] at run
  obtain ⟨listener, listenRun, run⟩ := bind_ok_inv run
  refine ⟨listener, listenRun, ?_⟩
  unfold abandoned_send_report
  split at run <;> rename_i positive
  · rw [ite_eq_left positive]
    exact (ok_inj run).symm
  · rw [ite_eq_right positive]
    exact (ok_inj run).symm

/-- `close_row` closes the row, clears the first hand-off and keeps the reports. -/
theorem close_row_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : arrive.Conn.close_row iR iM eR eM c = ok c') :
    c'.incarnation.state = .Closed ∧
    c'.incarnation.retrans = { c.incarnation.retrans with first_handoff := .None } ∧
    c'.reports = c.reports := by
  unfold arrive.Conn.close_row at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_inv h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl⟩

/-- Flushing the closed row changes its stored bytes alone. -/
theorem close_flushed_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (run : arrive.Conn.close_flushed iR iM eR eM row = ok after) :
    after.incarnation.state = .Closed ∧
    after.incarnation.retrans = { row.incarnation.retrans with first_handoff := .None } ∧
    after.reports = row.reports ∧
    after.send_buffer.len = 0#usize ∧ after.recv_buffer.len = 0#usize ∧
    after.early.len = 0#usize ∧ after.sacked.len = 0#usize := by
  unfold arrive.Conn.close_flushed at run
  obtain ⟨closed, closeRun, run⟩ := bind_ok_inv run
  simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok] at run
  rw [← ok_inj run]
  obtain ⟨s, r, p⟩ := close_row_fields iR iM eR eM row closed closeRun
  exact ⟨s, r, p, rfl, rfl, rfl, rfl⟩

/-- Deleting a row for a timeout (`delete_timed_out`) closes it, reports the
abort, and keeps its retransmission limits but the first hand-off. -/
theorem delete_timed_out_fields {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (run : alive.Conn.delete_timed_out iR iM eR eM row = ok after) :
    after.incarnation.state = .Closed ∧
    after.incarnation.retrans = { row.incarnation.retrans with first_handoff := .None } ∧
    after.reports = { row.reports with close := .Aborted, pending := true } := by
  unfold alive.Conn.delete_timed_out at run
  simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok] at run
  exact close_row_fields iR iM eR eM _ after run

end TcpLayerPassiveReturn
