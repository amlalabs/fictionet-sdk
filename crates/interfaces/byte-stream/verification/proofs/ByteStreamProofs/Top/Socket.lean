module

public import ByteStreamProofs.Lemmas.SocketStorage

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers byte_stream.octets
open SocketEffect

set_option autoImplicit false

namespace SocketProofs

variable {B S M : Type} {N : Usize}

/-! ## Admission, control, and event ordering laws -/

/-- Whenever `State.room` reports `true`, any span fitting the configured
segment and backing limits is accepted and appended to the send queue. -/
theorem room_accepts (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {s : State B N} {send_xs recv_xs : List (Octets B)}
    (hst : Storage view limits s send_xs recv_xs)
    (hroom : State.room inst s = ok true)
    (span : Octets B) (hfit : (BuffersProofs.footprint view span).Fits limits) :
    ∃ s', State.take inst s (.Write span) = ok (.Ok (), s') ∧
      Storage view limits s' (send_xs ++ [span]) recv_xs := by
  obtain ⟨r, hbr, _⟩ := BuffersProofs.room_spec inst hst.send_rep
  rw [state_room_eq inst s hbr] at hroom
  simp only [ok.injEq, Bool.and_eq_true, Bool.not_eq_true'] at hroom
  obtain ⟨⟨⟨hopen, hnf⟩, hns⟩, hrTrue⟩ := hroom
  have hallow : ((s.notices.closed || s.send.failed) || s.send.sealed) = false := by
    simp [hopen, hnf, hns]
  have hfitB : (BuffersProofs.footprint view span).Fits (BuffersProofs.limits s.send.buffers) :=
    hst.send_lim.symm ▸ hfit
  have hrm : Buffers.room inst s.send.buffers = ok true := hrTrue ▸ hbr
  obtain ⟨b', hpush, hrep'⟩ :=
    BuffersProofs.room_accepts inst view law hst.send_rep span hrm hfitB
  obtain ⟨r0, b0, hps⟩ := BuffersProofs.push_spec inst view law hst.send_rep span
  obtain ⟨hp0, hlim0, _⟩ := hps
  rw [hp0] at hpush; simp only [ok.injEq, Prod.mk.injEq] at hpush
  obtain ⟨hr0, hb0⟩ := hpush; subst hr0; subst hb0
  exact ⟨{ s with send := { s.send with buffers := b0 } },
    (state_take_effect inst s (.Write span) (.Ok ()) _).mpr (.writeAccepted hallow hp0),
    { send_rep := hrep', recv_rep := hst.recv_rep,
      send_lim := hlim0.trans hst.send_lim, recv_lim := hst.recv_lim }⟩

/-- A refused write returns its span unchanged and leaves state unchanged, whatever the reason. -/
theorem refused_write_unchanged (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {s s' : State B N} {span returned : Octets B}
    {why : refused.Refusal} (hst : HasStorage view limits s)
    (ht : State.take inst s (.Write span) = ok (.Err ⟨.Write returned, why⟩, s')) :
    returned = span ∧ s' = s := by
  obtain ⟨send_xs, recv_xs, h⟩ := hst
  cases (state_take_effect inst s (.Write span) (.Err ⟨.Write returned, why⟩) s').mp ht with
  | writeBlocked _ => exact ⟨rfl, rfl⟩
  | writeRefused _ hpush _ =>
    obtain ⟨r0, b0, hps⟩ := BuffersProofs.push_spec inst view law h.send_rep span
    obtain ⟨hp0, _, hspec0⟩ := hps
    rw [hp0] at hpush; simp only [ok.injEq, Prod.mk.injEq] at hpush
    obtain ⟨hr0, hb0⟩ := hpush; subst hr0; subst hb0
    obtain ⟨hret, hbEq, _⟩ := hspec0
    refine ⟨hret, ?_⟩
    cases s with
    | mk sw rw nt off seg bak ab =>
      cases sw; dsimp only at hbEq ⊢; subst hbEq; rfl

/-- `FinishWrite` leaves the receive half and notices completely unchanged. -/
theorem finish_write_independent (inst : core.convert.AsRef B (Slice U8))
    {s s' : State B N} {r : core.result.Result Unit (refused.Refused B)}
    (ht : State.take inst s .FinishWrite = ok (r, s')) :
    r = .Ok () ∧ s'.recv = s.recv ∧ s'.notices = s.notices := by
  cases (state_take_effect inst s .FinishWrite r s').mp ht with
  | finishClosed _ => exact ⟨rfl, rfl, rfl⟩
  | finishOpen _ => exact ⟨rfl, rfl, rfl⟩

/-- Effects of `Command.Abort` on an open stream. -/
structure AbortEffect (view : B → Slice U8) (limits : ByteStream.Ownership.Limits)
    (s s' : State B N) : Prop where
  storage : Storage view limits s' [] []
  failed_both : s'.send.failed = true ∧ s'.recv.failed = true
  closing_abort : s'.notices.closing = true ∧ s'.abort_pending = true
  failure_unchanged : s'.notices.failure = s.notices.failure ∧ s'.send_offset = 0#usize

theorem abort_clears_without_spurious_failure (inst : core.convert.AsRef B (Slice U8))
    {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {r : core.result.Result Unit (refused.Refused B)}
    (hst : HasStorage view limits s) (hopen : s.notices.closed = false)
    (ht : State.take inst s .Abort = ok (r, s')) :
    AbortEffect view limits s s' := by
  obtain ⟨send_xs, recv_xs, h⟩ := hst
  cases (state_take_effect inst s .Abort r s').mp ht with
  | abortClosed hc => rw [hopen] at hc; cases hc
  | abortOpen _ hws hwr =>
    have ⟨hwsEq, hrepS, hlimS⟩ :=
      way_clear_eq_of_represents inst view (way := { s.send with failed := true }) h.send_rep hws
    have ⟨hwrEq, hrepR, hlimR⟩ :=
      way_clear_eq_of_represents inst view (way := { s.recv with failed := true }) h.recv_rep hwr
    exact {
      storage := {
        send_rep := hrepS, recv_rep := hrepR
        send_lim := hlimS.trans h.send_lim, recv_lim := hlimR.trans h.recv_lim
      }
      failed_both := ⟨by rw [hwsEq], by rw [hwrEq]⟩
      closing_abort := ⟨rfl, rfl⟩
      failure_unchanged := ⟨rfl, rfl⟩
    }

/-- Once `Closed` has been delivered, no further event is ever emitted. -/
theorem closed_terminal (inst : core.convert.AsRef B (Slice U8)) {s : State B N}
    (hc : s.notices.closed = true) :
    State.give inst s = ok (none, s) ∧ State.holds inst s = ok false := by
  have hch : ChooseRun inst s .Nothing := .closed hc
  exact ⟨(state_give_effect inst s none s).mpr ⟨.Nothing, hch, .nothing⟩,
    state_holds_eq inst s ((state_choose_effect inst s .Nothing).mpr hch)⟩

/-- A recorded failure preempts `WriteFinished`, `Closed`, `Data`, and `Ended`. -/
theorem failure_preempts (inst : core.convert.AsRef B (Slice U8)) {s : State B N} {f : Failure}
    (hopen : s.notices.closed = false) (hf : s.notices.failure = some f) :
    State.give inst s =
      ok (some (.Failed f), { s with notices := { s.notices with failure := none } }) :=
  (state_give_effect inst s (some (.Failed f)) _).mpr ⟨.Failure f, .failure hopen hf, .failure⟩

/-- `WriteFinished` never fires when the send half has failed. -/
theorem write_finished_never_when_failed (inst : core.convert.AsRef B (Slice U8)) {s : State B N}
    (hfail : s.send.failed = true) {s' : State B N} :
    State.give inst s ≠ ok (some .WriteFinished, s') := by
  intro hg
  obtain ⟨g, hch, hap⟩ := (state_give_effect inst s (some .WriteFinished) s').mp hg
  cases hap
  cases hch with
  | finish _ _ hfin => simp [hfail] at hfin

/-- Outcome of draining graceful `Close` in two pulls (`WriteFinished` then `Closed`). -/
structure CloseTwoPulls (inst : core.convert.AsRef B (Slice U8))
    (view : B → Slice U8) (limits : ByteStream.Ownership.Limits)
    (s s1 s2 : State B N) (send_xs : List (Octets B)) : Prop where
  give_finish : State.give inst s = ok (some .WriteFinished, s1)
  give_close : State.give inst s1 = ok (some .Closed, s2)
  is_closed : s2.notices.closed = true
  storage : Storage view limits s2 send_xs []

/-- Graceful `Close` after the send half has ended emits `WriteFinished`
followed by `Closed`, which clears abandoned receive data and becomes terminal. -/
theorem close_two_pulls (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {s : State B N} {send_xs recv_xs : List (Octets B)}
    (hst : Storage view limits s send_xs recv_xs)
    (hopen : s.notices.closed = false) (hnf : s.notices.failure = none)
    (hclosing : s.notices.closing = true) (hended : s.send.ended = true)
    (hsnf : s.send.failed = false) (hnrep : s.notices.write_reported = false) :
    ∃ s1 s2, CloseTwoPulls inst view limits s s1 s2 send_xs := by
  have hfinCond : ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = true := by
    simp [hended, hsnf, hnrep]
  let s1 := { s with notices := { s.notices with write_reported := true } }
  have hg1 : State.give inst s = ok (some .WriteFinished, s1) :=
    (state_give_effect inst s (some .WriteFinished) s1).mpr
      ⟨.Finish, .finish hopen hnf hfinCond, .finish⟩
  have hfin1 : ((s1.send.ended && !s1.send.failed) && !s1.notices.write_reported) = false := by
    simp [s1]
  have hcl1 : (s1.notices.closing && (s1.send.ended || s1.send.failed)) = true := by
    simp [s1, hclosing, hended]
  let r1 := { s1.recv with failed := true }
  obtain ⟨br, hwr, hrepR, hlimR⟩ := way_clear_of_represents inst view r1 recv_xs hst.recv_rep
  let s2 := { s1 with recv := { r1 with buffers := br }, notices := { s1.notices with closed := true } }
  have hg2 : State.give inst s1 = ok (some .Closed, s2) :=
    (state_give_effect inst s1 (some .Closed) s2).mpr
      ⟨.Close, .close hopen hnf hfin1 hcl1, .close hwr⟩
  exact ⟨s1, s2, {
    give_finish := hg1, give_close := hg2, is_closed := rfl
    storage := {
      send_rep := hst.send_rep, recv_rep := hrepR
      send_lim := hst.send_lim, recv_lim := hlimR.trans hst.recv_lim
    }
  }⟩

/-- After `Abort` (with no prior failure), pulling immediately yields `Closed`
without emitting `WriteFinished`. -/
theorem abort_pull_closed (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {s : State B N} {send_xs recv_xs : List (Octets B)}
    (hst : Storage view limits s send_xs recv_xs)
    (hopen : s.notices.closed = false) (hnf : s.notices.failure = none)
    (hclosing : s.notices.closing = true) (hsf : s.send.failed = true) :
    ∃ s', State.give inst s = ok (some .Closed, s') ∧ s'.notices.closed = true := by
  have hfin : ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = false := by
    simp [hsf]
  have hcl : (s.notices.closing && (s.send.ended || s.send.failed)) = true := by
    simp [hclosing, hsf]
  obtain ⟨br, hwr, _, _⟩ :=
    way_clear_of_represents inst view { s.recv with failed := true } recv_xs hst.recv_rep
  exact ⟨_, (state_give_effect inst s (some .Closed) _).mpr
    ⟨.Close, .close hopen hnf hfin hcl, .close hwr⟩, rfl⟩

/-- Predicate stating that `State.give` is ready to pop receive data (open, no
pending failure, write-finished, or close notice, and receive has not failed). -/
structure RecvDeliverable (s : State B N) : Prop where
  open_stream : s.notices.closed = false
  no_failure : s.notices.failure = none
  no_finish : ((s.send.ended && !s.send.failed) && !s.notices.write_reported) = false
  no_close : (s.notices.closing && (s.send.ended || s.send.failed)) = false
  recv_ok : s.recv.failed = false

/-- Buffered received ranges are delivered in FIFO order before `Ended(Normal)`. -/
theorem data_before_ended (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {s : State B N}
    {send_xs : List (Octets B)} {x : Octets B} {rest : List (Octets B)}
    (hst : Storage view limits s send_xs (x :: rest))
    (hdel : RecvDeliverable s) :
    ∃ s', State.give inst s = ok (some (.Data x), s') ∧
      Storage view limits s' send_xs rest ∧ RecvDeliverable s' := by
  have hne : Buffers.is_empty inst s.recv.buffers = ok false :=
    BuffersProofs.is_empty_spec inst hst.recv_rep
  obtain ⟨b', hpop, hrep', hlim'⟩ := BuffersProofs.pop_spec inst hst.recv_rep
  refine ⟨{ s with recv := { s.recv with buffers := b' } },
    (state_give_effect inst s (some (.Data x)) _).mpr
      ⟨.Data, .data hdel.open_stream hdel.no_failure hdel.no_finish hdel.no_close hdel.recv_ok hne,
        .dataSome hpop⟩,
    { send_rep := hst.send_rep, recv_rep := hrep',
      send_lim := hst.send_lim, recv_lim := hlim'.trans hst.recv_lim },
    { open_stream := hdel.open_stream, no_failure := hdel.no_failure,
      no_finish := hdel.no_finish, no_close := hdel.no_close, recv_ok := hdel.recv_ok }⟩

/-- Once all buffered received ranges are drained and `recv.sealed = true`,
pulling delivers `Ended(Normal)` and marks `recv.ended = true`. -/
theorem ended_after_drain (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {s : State B N} {send_xs : List (Octets B)}
    (hst : Storage view limits s send_xs [])
    (hdel : RecvDeliverable s)
    (hsealed : s.recv.sealed = true) (hne : s.recv.ended = false) :
    State.give inst s =
      ok (some (.Ended .Normal), { s with recv := { s.recv with ended := true } }) := by
  have hemp : Buffers.is_empty inst s.recv.buffers = ok true :=
    BuffersProofs.is_empty_spec inst hst.recv_rep
  have hend : (s.recv.sealed && !s.recv.ended) = true := by simp [hsealed, hne]
  exact (state_give_effect inst s (some (.Ended .Normal)) _).mpr
    ⟨.End, .recvEnd hdel.open_stream hdel.no_failure hdel.no_finish hdel.no_close hdel.recv_ok
      hemp hend, .recvEnd⟩

/-- `State.holds` reports `true` if and only if `State.give` yields an event. -/
theorem holds_iff_give_some (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {s : State B N} {send_xs recv_xs : List (Octets B)}
    (hst : Storage view limits s send_xs recv_xs) :
    State.holds inst s = ok true ↔ ∃ ev s', State.give inst s = ok (some ev, s') := by
  have hexChoose : ∃ g, ChooseRun inst s g := by
    cases hc : s.notices.closed
    · cases hf : s.notices.failure with
      | some f => exact ⟨.Failure f, .failure hc hf⟩
      | none =>
        cases hfin : ((s.send.ended && !s.send.failed) && !s.notices.write_reported)
        · cases hcl : (s.notices.closing && (s.send.ended || s.send.failed))
          · cases hrf : s.recv.failed
            · cases recv_xs with
              | nil =>
                have hemp : Buffers.is_empty inst s.recv.buffers = ok true :=
                  BuffersProofs.is_empty_spec inst hst.recv_rep
                cases hend : (s.recv.sealed && !s.recv.ended)
                · exact ⟨.Nothing, .idle hc hf hfin hcl hrf hemp hend⟩
                · exact ⟨.End, .recvEnd hc hf hfin hcl hrf hemp hend⟩
              | cons x rest =>
                have hne : Buffers.is_empty inst s.recv.buffers = ok false :=
                  BuffersProofs.is_empty_spec inst hst.recv_rep
                exact ⟨.Data, .data hc hf hfin hcl hrf hne⟩
            · exact ⟨.Nothing, .recvFailed hc hf hfin hcl hrf⟩
          · exact ⟨.Close, .close hc hf hfin hcl⟩
        · exact ⟨.Finish, .finish hc hf hfin⟩
    · exact ⟨.Nothing, .closed hc⟩
  obtain ⟨g, hch⟩ := hexChoose
  have hcho := (state_choose_effect inst s g).mpr hch
  rw [state_holds_eq inst s hcho]
  constructor
  · intro hh
    cases hch with
    | closed _ | recvFailed _ _ _ _ _ | idle _ _ _ _ _ _ _ =>
      simp only [ok.injEq, Bool.false_eq_true] at hh
    | failure ho hf =>
      exact ⟨_, _, (state_give_effect inst s _ _).mpr ⟨_, .failure ho hf, .failure⟩⟩
    | finish ho hf hfin =>
      exact ⟨_, _, (state_give_effect inst s _ _).mpr ⟨_, .finish ho hf hfin, .finish⟩⟩
    | close ho hf hnfin hcl =>
      obtain ⟨br, hwr, _, _⟩ :=
        way_clear_of_represents inst view { s.recv with failed := true } recv_xs hst.recv_rep
      exact ⟨_, _, (state_give_effect inst s _ _).mpr ⟨_, .close ho hf hnfin hcl, .close hwr⟩⟩
    | data ho hf hnfin hncl hnrf hne =>
      cases recv_xs with
      | nil =>
        have hemp : Buffers.is_empty inst s.recv.buffers = ok true :=
          BuffersProofs.is_empty_spec inst hst.recv_rep
        rw [hemp] at hne; simp only [ok.injEq, Bool.true_eq_false] at hne
      | cons x rest =>
        obtain ⟨b', hpop, _, _⟩ := BuffersProofs.pop_spec inst hst.recv_rep
        exact ⟨_, _, (state_give_effect inst s _ _).mpr
          ⟨_, .data ho hf hnfin hncl hnrf hne, .dataSome hpop⟩⟩
    | recvEnd ho hf hnfin hncl hnrf hemp hend =>
      exact ⟨_, _, (state_give_effect inst s _ _).mpr
        ⟨_, .recvEnd ho hf hnfin hncl hnrf hemp hend, .recvEnd⟩⟩
  · intro ⟨ev, s', hg⟩
    obtain ⟨g', hch', hap'⟩ := (state_give_effect inst s (some ev) s').mp hg
    have hcho' := (state_choose_effect inst s g').mpr hch'
    rw [hcho] at hcho'
    have hgeq : g = g' := ok.injEq.mp hcho'
    subst hgeq
    cases hap' <;> rfl

/-- Pending abort disposal is forwarded to `facade.abort` even after
`notices.closed` is already `true`. -/
theorem drive_abort_forwards_even_when_closed (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {s : State B N} {tcp tcp1 : S}
    (hp : s.abort_pending = true) (hab : facade.abort tcp = ok tcp1) :
    State.drive_abort inst facade s tcp = ok (true, { s with abort_pending := false }, tcp1) :=
  (state_drive_abort_effect inst facade s tcp true { s with abort_pending := false } tcp1).mpr
    (.pending hp hab)

private theorem send_one_preserves_not_ended (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {tcp tcp' : S} {out : StepOutcome}
    (hst : HasStorage view limits s) (hne : s.send.ended = false)
    (hrun : SendOneRun inst facade s tcp out s' tcp') :
    s'.send.ended = false := by
  cases hrun with
  | empty _ | oob _ _ _ _ | emptyTail _ _ _ _ _ | sentZero _ _ _ _ _
  | sentFull _ _ _ _ _ _ _ _ | sentPartial _ _ _ _ _ _ _ _ | full _ _ _ _ _ => exact hne
  | closed _ _ _ _ _ _ hf =>
    obtain ⟨sxs, rxs, h⟩ := hst
    cases (state_fail_effect inst s _ s').mp hf with
    | closed _ => exact hne
    | alreadyFailed _ _ _ hws _ =>
      have ⟨hwsEq, _, _⟩ :=
        way_clear_eq_of_represents inst view (way := { s.send with failed := true }) h.send_rep hws
      exact (congrArg Way.ended hwsEq).trans hne
    | recorded _ _ hws _ =>
      have ⟨hwsEq, _, _⟩ :=
        way_clear_eq_of_represents inst view (way := { s.send with failed := true }) h.send_rep hws
      exact (congrArg Way.ended hwsEq).trans hne

/-- `drive_send` sets `send.ended = true` (after calling `tcp.close`) only
when the send half has not failed, was sealed, and its send queue is empty. -/
theorem drive_send_close_requires_drained (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {tcp tcp' : S} {moved : Bool}
    (hst : HasStorage view limits s)
    (hne : s.send.ended = false)
    (hcall : State.drive_send inst facade s tcp = ok (moved, s', tcp'))
    (hended : s'.send.ended = true) :
    s'.send.failed = false ∧ s'.send.sealed = true ∧
      Buffers.is_empty inst s'.send.buffers = ok true := by
  have hloop_ne : ∀ {s0 s1 : State B N} {tcp0 tcp1 : S} {m0 m1 : Bool} {rem0 : Usize},
      HasStorage view limits s0 → s0.send.ended = false →
      DriveSendLoopRun inst facade s0 tcp0 m0 rem0 s1 tcp1 m1 →
      s1.send.ended = false := by
    intro s0 s1 tcp0 tcp1 m0 m1 rem0 hp0 ha0 hrun
    induction hrun with
    | zero => exact ha0
    | more _ hone _ _ ih =>
      have hr := (state_send_one_effect inst facade _ _ _ _ _).mp hone
      exact ih (send_one_storage inst facade hp0 hr) (send_one_preserves_not_ended inst facade hp0 ha0 hr)
    | stopChanged _ hone =>
      exact send_one_preserves_not_ended inst facade hp0 ha0
        ((state_send_one_effect inst facade _ _ _ _ _).mp hone)
    | stopIdle _ hone =>
      exact send_one_preserves_not_ended inst facade hp0 ha0
        ((state_send_one_effect inst facade _ _ _ _ _).mp hone)
  cases (state_drive_send_effect inst facade s tcp moved s' tcp').mp hcall with
  | skipped _ => rw [hne] at hended; cases hended
  | closedSend _ _ hemp hnf hseal _ _ => exact ⟨hnf, hseal, hemp⟩
  | openSend _ hloop _ _ => rw [hloop_ne hst hne hloop] at hended; cases hended

/-- A socket reaching `Closed` after graceful completion (`send.ended` and
either `recv.sealed` or `closing`) does not trigger a transport failure. -/
theorem drive_reset_no_fail_when_done (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {s : State B N} {tcp : S} {closedSock : Bool}
    {ready : Usize}
    (hopen : s.notices.closed = false) (hic : facade.is_closed tcp = ok closedSock)
    (hrdy : facade.recv_ready tcp = ok ready)
    (hdone : (s.send.ended && (s.recv.sealed || s.notices.closing)) = true) :
    State.drive_reset inst facade s tcp = ok (false, s) :=
  (state_drive_reset_effect inst facade s tcp false s).mpr
    (.okOpen hopen hic hrdy (by simp [hdone]))

/-- A `Closed` socket that still has octets to read does not fail the stream:
its state, the octets it already queued included, stays as it was. -/
theorem drive_reset_no_fail_while_unread (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {s : State B N} {tcp : S} {ready : Usize}
    (hopen : s.notices.closed = false) (hic : facade.is_closed tcp = ok true)
    (hrdy : facade.recv_ready tcp = ok ready) (hunread : ready ≠ 0#usize) :
    State.drive_reset inst facade s tcp = ok (false, s) :=
  (state_drive_reset_effect inst facade s tcp false s).mpr
    (.okOpen hopen hic hrdy (by simp [hunread]))

/-! ## Receive-side byte transfer -/

/-- A `TcpSocketFacade` whose `recv_data` preserves the length of the mutable
destination slice it fills. -/
def RecvPreservesLen (facade : TcpSocketFacade S) : Prop :=
  ∀ tcp dst ro tcp1 dst1, facade.recv_data tcp dst = ok (ro, tcp1, dst1) →
    dst1.val.length = dst.val.length

/-- Witness that one successful `State.recv_one` step read bytes from
`facade.recv_data` and appended a span carrying those exact bytes. -/
structure RecvChunkWitness (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits)
    (s s' : State B N) (tcp tcp' : S)
    (send_xs recv_xs : List (Octets B)) where
  dst : Slice U8
  dst1 : Slice U8
  n : Usize
  span : Octets B
  recv_call : facade.recv_data tcp dst = ok (.Data n, tcp', dst1)
  nonzero : n ≠ 0#usize
  storage : Storage view limits s' send_xs (recv_xs ++ [span])
  bytes_eq : OctetsProofs.contents view span = dst1.val.take (min n.val dst.val.length)

/-- When `State.recv_one` pushes a chunk (`.More`), the span appended to
`s'.recv.buffers` carries the exact bytes returned by `facade.recv_data`. -/
theorem recv_one_bytes (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    (clLaw : ClonePreservesView cl view)
    (mutLaw : AsMutUpdatesView asMut view)
    (lenLaw : RecvPreservesLen facade)
    {limits : ByteStream.Ownership.Limits} {s s' : State B N}
    {send_xs recv_xs : List (Octets B)} {tcp tcp' : S} {make make' : M} {ready : Usize}
    (hst : Storage view limits s send_xs recv_xs)
    (hcall : State.recv_one inst asMut cl facade mk s tcp make ready = ok (.More, s', tcp', make')) :
    Nonempty (RecvChunkWitness inst facade view limits s s' tcp tcp' send_xs recv_xs) := by
  cases (state_recv_one_effect inst asMut cl facade mk s tcp make ready .More s' tcp' make').mp hcall with
  | @pushed _ cap dst n _ dst1 _ span _ p hrecv hz ho2 hpart hpush =>
    obtain ⟨r0, b0, hps⟩ := BuffersProofs.push_spec inst view law hst.recv_rep span
    obtain ⟨hp0, hlim0, hspec0⟩ := hps
    rw [hp0] at hpush; simp only [ok.injEq, Prod.mk.injEq] at hpush
    obtain ⟨hr0, hb0⟩ := hpush; subst hr0; subst hb0
    have hdstLen : dst.val.length = cap.val := slice_get_mut_len p.get_mut_eq
    have hdst1Len : dst1.val.length = cap.val := (lenLaw tcp dst _ tcp' dst1 hrecv).trans hdstLen
    have hpref := slice_get_mut_prefix p.get_mut_eq hdst1Len
    have hview := mutLaw p.buf1 p.sMut1 p.asMutBack1 (p.getMutBack (some dst1)) p.as_mut1_eq
    have hcont := octets_prefix_effect inst cl view law clLaw ho2 hpart
    have htaken : (if n > cap then cap else n).val = min n.val cap.val := by
      split
      · rename_i hgt
        have hlt : cap.val < n.val := hgt
        omega
      · rename_i hng
        have hle : ¬ (cap.val < n.val) := hng
        omega
    refine ⟨{
      dst := dst, dst1 := dst1, n := n, span := span
      recv_call := hrecv
      nonzero := hz
      storage := {
        send_rep := hst.send_rep, recv_rep := hspec0.1
        send_lim := hst.send_lim, recv_lim := hlim0.trans hst.recv_lim
      }
      bytes_eq := ?_
    }⟩
    rw [hcont, RecvPrep.rebuild, hview, hpref, List.take_append_of_le_length]
    · rw [htaken, hdstLen]
    · rw [htaken, hdst1Len]; exact Nat.min_le_right _ _

/-- Multi-pull delivery of `Data` events through `State.give`. -/
inductive GiveDataRun (inst : core.convert.AsRef B (Slice U8)) :
    State B N → List (Octets B) → State B N → Prop
  | nil {s} : GiveDataRun inst s [] s
  | cons {s x s1 rest sf} :
      State.give inst s = ok (some (.Data x), s1) →
      GiveDataRun inst s1 rest sf →
      GiveDataRun inst s (x :: rest) sf

/-- Draining `State.give` on a deliverable state emits every queued receive
span in exact FIFO order without altering any byte. -/
theorem give_drains_recv_in_order (inst : core.convert.AsRef B (Slice U8))
    {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s : State B N} {send_xs recv_xs : List (Octets B)}
    (hst : Storage view limits s send_xs recv_xs)
    (hdel : RecvDeliverable s) :
    ∃ sf, GiveDataRun inst s recv_xs sf ∧ Storage view limits sf send_xs [] := by
  induction recv_xs generalizing s with
  | nil => exact ⟨s, .nil, hst⟩
  | cons x rest ih =>
    obtain ⟨s1, hg, hst1, hdel1⟩ := data_before_ended inst hst hdel
    obtain ⟨sf, hrun, hstf⟩ := ih hst1 hdel1
    exact ⟨sf, .cons hg hrun, hstf⟩

/-- Trace of byte slices returned by `facade.recv_data` across a receive loop. -/
inductive SocketRecvTrace (facade : TcpSocketFacade S) :
    S → List (List U8) → S → Prop
  | nil {tcp} : SocketRecvTrace facade tcp [] tcp
  | step {tcp dst n tcp1 dst1 rest tcpf} :
      facade.recv_data tcp dst = ok (.Data n, tcp1, dst1) →
      n ≠ 0#usize →
      SocketRecvTrace facade tcp1 rest tcpf →
      SocketRecvTrace facade tcp (dst1.val.take (min n.val dst.val.length) :: rest) tcpf

/-- Outcome of `State.drive_recv_loop` with respect to received byte transfer. -/
inductive LoopBytesOutcome (facade : TcpSocketFacade S) (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits)
    (s' : State B N) (tcp tcp' : S) (send_xs recv_xs : List (Octets B)) : Prop
  | transferred {added chunks} :
      Storage view limits s' send_xs (recv_xs ++ added) →
      SocketRecvTrace facade tcp chunks tcp' →
      added.flatMap (OctetsProofs.contents view) = chunks.flatten →
      LoopBytesOutcome facade view limits s' tcp tcp' send_xs recv_xs
  | stopped :
      HasStorage view limits s' →
      LoopBytesOutcome facade view limits s' tcp tcp' send_xs recv_xs

/-- Every receive loop run that does not hit a probe/stop/reset appends spans
whose concatenated bytes match the exact sequence of bytes returned by
`facade.recv_data`, unchanged and in order. -/
theorem drive_recv_loop_bytes (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    (clLaw : ClonePreservesView cl view)
    (mutLaw : AsMutUpdatesView asMut view)
    (lenLaw : RecvPreservesLen facade)
    {limits : ByteStream.Ownership.Limits} {s s' : State B N}
    {send_xs recv_xs : List (Octets B)} {tcp tcp' : S} {make make' : M}
    {moved moved' : Bool} {rem : Usize}
    (hst : Storage view limits s send_xs recv_xs)
    (hrun : DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s' tcp' make' moved') :
    LoopBytesOutcome facade view limits s' tcp tcp' send_xs recv_xs := by
  induction hrun generalizing recv_xs with
  | zero =>
    exact .transferred (added := []) (chunks := []) (by simpa using hst) .nil rfl
  | probeMoved _ _ hpr =>
    exact .stopped (probe_recv_end_storage inst facade ⟨send_xs, recv_xs, hst⟩ hpr)
  | probeIdle _ _ hpr =>
    exact .stopped (probe_recv_end_storage inst facade ⟨send_xs, recv_xs, hst⟩ hpr)
  | noRoom _ _ _ _ =>
    exact .transferred (added := []) (chunks := []) (by simpa using hst) .nil rfl
  | recvMore _ _ _ _ hone _ _ ih =>
    obtain ⟨w⟩ := recv_one_bytes inst asMut cl facade mk view law clLaw mutLaw lenLaw hst hone
    cases ih w.storage with
    | transferred hst' htr hflat =>
      refine .transferred (by simpa [List.append_assoc] using hst')
        (.step w.recv_call w.nonzero htr) ?_
      simp [List.flatMap_cons, List.flatten_cons, w.bytes_eq, hflat]
    | stopped hst' => exact .stopped hst'
  | recvStopChanged _ _ _ _ hone =>
    exact .stopped (recv_one_storage inst asMut cl facade mk view law ⟨send_xs, recv_xs, hst⟩ hone)
  | recvStopIdle _ _ _ _ hone =>
    exact .stopped (recv_one_storage inst asMut cl facade mk view law ⟨send_xs, recv_xs, hst⟩ hone)

/-- Witness that a chunk read from `facade.recv_data` by `State.recv_one` is
delivered unchanged by `State.give` as a `Data` event. -/
structure RecvDeliveredWitness (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (view : B → Slice U8)
    (s1 : State B N) (tcp tcp1 : S) where
  dst : Slice U8
  dst1 : Slice U8
  n : Usize
  span : Octets B
  s2 : State B N
  recv_call : facade.recv_data tcp dst = ok (.Data n, tcp1, dst1)
  give_call : State.give inst s1 = ok (some (.Data span), s2)
  bytes_eq : OctetsProofs.contents view span = dst1.val.take (min n.val dst.val.length)

/-- End-to-end single-chunk receive transfer: bytes accepted from
`facade.recv_data` by `State.recv_one` and pulled via `State.give` arrive in a
`Data` event carrying the exact bytes returned by the socket, unchanged. -/
theorem recv_one_then_give_bytes (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    (clLaw : ClonePreservesView cl view)
    (mutLaw : AsMutUpdatesView asMut view)
    (lenLaw : RecvPreservesLen facade)
    {limits : ByteStream.Ownership.Limits} {s s1 : State B N}
    {send_xs : List (Octets B)} {tcp tcp1 : S} {make make1 : M} {ready : Usize}
    (hst : Storage view limits s send_xs [])
    (hdel : RecvDeliverable s1)
    (hrecv : State.recv_one inst asMut cl facade mk s tcp make ready = ok (.More, s1, tcp1, make1)) :
    Nonempty (RecvDeliveredWitness inst facade view s1 tcp tcp1) := by
  obtain ⟨w⟩ := recv_one_bytes inst asMut cl facade mk view law clLaw mutLaw lenLaw hst hrecv
  have hst1 : Storage view limits s1 send_xs [w.span] := by simpa using w.storage
  obtain ⟨s2, hg, _, _⟩ := data_before_ended inst hst1 hdel
  exact ⟨{
    dst := w.dst, dst1 := w.dst1, n := w.n, span := w.span, s2 := s2
    recv_call := w.recv_call, give_call := hg, bytes_eq := w.bytes_eq
  }⟩

/-- Witness that multi-chunk bytes transferred by `State.drive_recv_loop` and
drained via `State.give` arrive as `Data` events carrying the exact bytes
returned by `facade.recv_data`, unchanged and in order. -/
structure DriveRecvDrainWitness (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) (view : B → Slice U8)
    (limits : ByteStream.Ownership.Limits)
    (s1 : State B N) (tcp tcp1 : S) (send_xs : List (Octets B)) where
  spans : List (Octets B)
  chunks : List (List U8)
  sf : State B N
  recv_trace : SocketRecvTrace facade tcp chunks tcp1
  give_run : GiveDataRun inst s1 spans sf
  drained_storage : Storage view limits sf send_xs []
  bytes_in_order : spans.flatMap (OctetsProofs.contents view) = chunks.flatten

/-- End-to-end multi-chunk receive transfer: when `State.drive_recv` transfers
bytes from `facade.recv_data` into an empty receive queue without stopping on a
reset or end-of-stream probe, draining `State.give` delivers `Data` events whose
concatenated bytes match the socket's returned bytes in exact order. -/
theorem drive_recv_then_give_bytes (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    (clLaw : ClonePreservesView cl view)
    (mutLaw : AsMutUpdatesView asMut view)
    (lenLaw : RecvPreservesLen facade)
    {limits : ByteStream.Ownership.Limits} {s s1 : State B N}
    {send_xs : List (Octets B)} {tcp tcp1 : S} {make make1 : M} {moved : Bool}
    (hst : Storage view limits s send_xs [])
    (hdel : RecvDeliverable s1)
    (hdrive : State.drive_recv inst asMut cl facade mk s tcp make =
      ok (moved, s1, tcp1, make1)) :
    Nonempty (DriveRecvDrainWitness inst facade view limits s1 tcp tcp1 send_xs) ∨
      HasStorage view limits s1 := by
  cases (state_drive_recv_effect inst asMut cl facade mk s tcp make moved s1 tcp1 make1).mp hdrive with
  | skipped _ =>
    exact Or.inl ⟨{
      spans := [], chunks := [], sf := s
      recv_trace := .nil
      give_run := .nil
      drained_storage := hst
      bytes_in_order := rfl
    }⟩
  | probedMoved _ hloop _ _ _ _ hpr =>
    exact Or.inr (probe_recv_end_storage inst facade
      (drive_recv_loop_storage inst asMut cl facade mk view law ⟨send_xs, [], hst⟩ hloop) hpr)
  | probedIdle _ hloop _ _ _ _ hpr =>
    exact Or.inr (probe_recv_end_storage inst facade
      (drive_recv_loop_storage inst asMut cl facade mk view law ⟨send_xs, [], hst⟩ hloop) hpr)
  | done _ hloop _ _ =>
    cases drive_recv_loop_bytes inst asMut cl facade mk view law clLaw mutLaw lenLaw hst hloop with
    | @transferred added chunks hst1 htr hflat =>
      have hst1' : Storage view limits s1 send_xs added := by simpa using hst1
      obtain ⟨sf, hgive, hstf⟩ := give_drains_recv_in_order inst hst1' hdel
      exact Or.inl ⟨{
        spans := added, chunks := chunks, sf := sf
        recv_trace := htr
        give_run := hgive
        drained_storage := hstf
        bytes_in_order := hflat
      }⟩
    | stopped hst1 => exact Or.inr hst1

#print axioms room_accepts
#print axioms refused_write_unchanged
#print axioms finish_write_independent
#print axioms abort_clears_without_spurious_failure
#print axioms closed_terminal
#print axioms failure_preempts
#print axioms write_finished_never_when_failed
#print axioms close_two_pulls
#print axioms abort_pull_closed
#print axioms data_before_ended
#print axioms ended_after_drain
#print axioms holds_iff_give_some
#print axioms drive_abort_forwards_even_when_closed
#print axioms drive_send_close_requires_drained
#print axioms drive_reset_no_fail_when_done
#print axioms drive_reset_no_fail_while_unread
#print axioms recv_one_bytes
#print axioms give_drains_recv_in_order
#print axioms drive_recv_loop_bytes
#print axioms recv_one_then_give_bytes
#print axioms drive_recv_then_give_bytes

end SocketProofs
