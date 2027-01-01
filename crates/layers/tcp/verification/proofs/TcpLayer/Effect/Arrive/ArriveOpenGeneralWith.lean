import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith.Run
import FictionetLayerTcp
import Library
import TcpLayer.Effect.Arrive.RetryPassiveSyn
import TcpLayer.Effect.Conn.InvalidAckPaced

/-! # `Conn::arrive_open_general_with`, the one place proofs read it

`arrive_open_general_with` runs the checks of RFC 9293 §3.10.7.4 on a
segment for a synchronized row (or SYN-RECEIVED), in the Rust's order:

1. An `<RST>` goes to `arrive_reset` (`reset`).
2. Every other segment is read (`OpenChecks`): its length, the PAWS
   verdict, the receive window, the acceptance test, its sequence number
   lifted to 64 bits and its SYN, ACK and URG flags.
3. A segment PAWS rejects, or one that is not acceptable and has no
   zero-window allowance, owes an ACK and is dropped; one that PAWS kept
   may still be a crossing SYN,ACK and goes to `time_wait_again`
   (`unacceptable`, with `ackOwed` and `Unacceptable`).
4. A SYN goes to `arrive_open_syn` (`syn`), except an old one that a SYN-RECEIVED row
   trims (`OpenReads.synEnds`), which goes on; a segment without `<ACK>` is
   dropped (`noAck`); an ACK before this end's SYN,ACK has gone goes to
   `ack_before_syn_ack` (`beforeSynAck`).
5. Any other ACK goes to `arrive_ack_with`. A `Step` other than `Go` ends
   the run, with `owes` raised by `ack_owed` (`stopped`); `Go` runs the
   rest (`go`, with `GoTail`): `heard`, the TSopt note, the ECN marks, the ECN
   setting of an old SYN,ACK, the text, then what the row owes.

`arrive_open_general_with_effect` states a run as `ArriveOpenGeneralWithRun`.
It is the only proof that unfolds `arrive.Conn.arrive_open_general_with`.
A proof that has a run reads it with
`cases (arrive_open_general_with_effect …).mp run`; a proof that needs one
builds it with `(arrive_open_general_with_effect …).mpr (.go checks …)`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## The translation's matches and tests -/

private theorem stamps_read (row : conn.Conn B E) (s : conn.Stamps) (b : Bool)
    (h : (match row.incarnation.agreed.stamps with
          | conn.Stamps.Off => (ok (conn.Stamps.Off, false) : Result (conn.Stamps × Bool))
          | conn.Stamps.On => ok (conn.Stamps.On, true)) = ok (s, b)) :
    s = row.incarnation.agreed.stamps ∧ b = stampsOn row := by
  revert h
  unfold stampsOn
  cases row.incarnation.agreed.stamps <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem ecn_read (row : conn.Conn B E) (e : conn.Ecn) (b : Bool)
    (h : (match row.incarnation.agreed.ecn with
          | conn.Ecn.Off => (ok (conn.Ecn.Off, false) : Result (conn.Ecn × Bool))
          | conn.Ecn.On => ok (conn.Ecn.On, true)) = ok (e, b)) :
    e = row.incarnation.agreed.ecn ∧ b = ecnOn row := by
  revert h
  unfold ecnOn
  cases row.incarnation.agreed.ecn <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem ecn_on_read (row : conn.Conn B E) (b : Bool)
    (h : (match row.incarnation.agreed.ecn with
          | conn.Ecn.Off => (ok false : Result Bool)
          | conn.Ecn.On => ok true) = ok b) :
    b = ecnOn row := by
  revert h
  unfold ecnOn
  cases row.incarnation.agreed.ecn <;> intro h <;> exact (Result.ok_injective h).symm

private theorem state_read (row : conn.Conn B E) (s : conn.State) (b : Bool)
    (h : (match row.incarnation.state with
          | conn.State.Closed => (ok (conn.State.Closed, true) : Result (conn.State × Bool))
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, false)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b)) :
    s = row.incarnation.state ∧ b = isClosed row := by
  revert h
  unfold isClosed
  cases row.incarnation.state <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

/-- The reply outside the window as the translation writes it. -/
private theorem paced_answer_step (row : conn.Conn B E) (length : U64) :
    (do
      let (s, b9) ←
        match row.incarnation.state with
        | conn.State.Closed => ok (conn.State.Closed, true)
        | conn.State.Listen => ok (conn.State.Listen, false)
        | conn.State.SynSent => ok (conn.State.SynSent, false)
        | conn.State.SynReceived => ok (conn.State.SynReceived, false)
        | conn.State.Established => ok (conn.State.Established, false)
        | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
        | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
        | conn.State.CloseWait => ok (conn.State.CloseWait, false)
        | conn.State.Closing => ok (conn.State.Closing, false)
        | conn.State.LastAck => ok (conn.State.LastAck, false)
        | conn.State.TimeWait => ok (conn.State.TimeWait, false)
      if b9 then ok { row with incarnation := { row.incarnation with state := s } }
      else
        let (b10, self7) ← conn.Conn.invalid_ack_paced iR iM eR eM
          { row with incarnation := { row.incarnation with state := s } } length
        if b10 then ok self7
        else ok { self7 with incarnation := { self7.incarnation with ack_owed := true } }) =
      ok (pacedAnswer row (invalidAckPacedRow row length)) := by
  have read : (match row.incarnation.state with
        | conn.State.Closed => (ok (conn.State.Closed, true) : Result (conn.State × Bool))
        | conn.State.Listen => ok (conn.State.Listen, false)
        | conn.State.SynSent => ok (conn.State.SynSent, false)
        | conn.State.SynReceived => ok (conn.State.SynReceived, false)
        | conn.State.Established => ok (conn.State.Established, false)
        | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
        | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
        | conn.State.CloseWait => ok (conn.State.CloseWait, false)
        | conn.State.Closing => ok (conn.State.Closing, false)
        | conn.State.LastAck => ok (conn.State.LastAck, false)
        | conn.State.TimeWait => ok (conn.State.TimeWait, false)) =
      ok (row.incarnation.state, isClosed row) := by
    unfold isClosed
    cases row.incarnation.state <;> rfl
  have eta : ({ row with incarnation := { row.incarnation with state := row.incarnation.state } } :
    conn.Conn B E) = row := rfl
  refine (congrArg (fun x => Std.bind x _) read).trans ?_
  rw [bind_ok]
  simp only [uncurry_apply_pair]
  rw [eta, invalid_ack_paced_eq, bind_ok]
  generalize invalidAckPacedRow row length = paced
  obtain ⟨b, row7⟩ := paced
  unfold pacedAnswer isClosed
  cases row.incarnation.state <;> cases b <;> rfl

private theorem fin_read (row : conn.Conn B E) (f : conn.Fin) (b : Bool)
    (h : (match row.incarnation.send.fin with
          | conn.Fin.None => (ok (conn.Fin.None, true) : Result (conn.Fin × Bool))
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (row.incarnation.send.fin, false)) = ok (f, b)) :
    f = row.incarnation.send.fin ∧ b = !finPending row := by
  revert h
  unfold finPending
  cases row.incarnation.send.fin <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem resend_read (row : conn.Conn B E) (r : conn.Resend) (b : Bool)
    (h : (match row.incarnation.resend with
          | conn.Resend.No => (ok (conn.Resend.No, true) : Result (conn.Resend × Bool))
          | conn.Resend.First => ok (conn.Resend.First, false)
          | conn.Resend.Lost => ok (conn.Resend.Lost, false)) = ok (r, b)) :
    r = row.incarnation.resend ∧ b = !resendOwed row := by
  revert h
  unfold resendOwed
  cases row.incarnation.resend <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem keep_alive_read (row : conn.Conn B E) (k : conn.KeepAlive) (b : Bool)
    (h : (match row.incarnation.keep_alive_owed with
          | conn.KeepAlive.No => (ok (conn.KeepAlive.No, false) : Result (conn.KeepAlive × Bool))
          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (k, b)) :
    k = row.incarnation.keep_alive_owed ∧ b = keepAliveOwed row := by
  revert h
  unfold keepAliveOwed
  cases row.incarnation.keep_alive_owed <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem step_read (step : arrive.Step) (b : Bool)
    (h : (match step with
          | arrive.Step.Go => (ok true : Result Bool)
          | arrive.Step.Drop => ok false
          | arrive.Step.Reset _ => ok false) = ok b) :
    b = true ↔ step = .Go := by
  revert h
  cases step <;> intro h <;> rw [← Result.ok_injective h] <;> simp

private theorem ite_ok {α : Type} {c : Prop} [Decidable c] {a b : Result α} {x : α}
    (h : (if c then a else b) = ok x) : (c ∧ a = ok x) ∨ (¬ c ∧ b = ok x) := by
  by_cases hc : c
  · exact Or.inl ⟨hc, by rwa [ite_eq_left hc] at h⟩
  · exact Or.inr ⟨hc, by rwa [ite_eq_right hc] at h⟩

private theorem time_wait_read (row : conn.Conn B E) (s : conn.State) (b : Bool)
    (h : (match row.incarnation.state with
          | conn.State.Closed => (ok (conn.State.Closed, false) : Result (conn.State × Bool))
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, false)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, true)) = ok (s, b)) :
    s = row.incarnation.state ∧ b = !synPaced row.incarnation.state := by
  revert h
  unfold synPaced
  cases row.incarnation.state <;> intro h <;>
    exact Prod.mk.inj (Result.ok_injective h) |>.imp Eq.symm Eq.symm

private theorem state_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with
        state := row.incarnation.state } } :
      conn.Conn B E) = row := rfl

private theorem stamps_eta (row : conn.Conn B E) :
    ({ row with incarnation := { row.incarnation with
        agreed := { row.incarnation.agreed with stamps := row.incarnation.agreed.stamps } } } :
      conn.Conn B E) = row := rfl

private theorem ecn_agreed_eta (row : conn.Conn B E) (es : conn.EcnState) :
    ({ row with incarnation := { row.incarnation with
        agreed := { row.incarnation.agreed with ecn := row.incarnation.agreed.ecn }, ecn := es } } :
      conn.Conn B E) = { row with incarnation.ecn := es } := rfl

/-- The test of the unacceptable branch as the translation writes it. -/
private theorem rejected_eq (row : conn.Conn B E) (r : OpenReads) :
    (r.pawsHit ||
      (decide (¬ r.acceptable = true) &&
        decide (¬ (((decide (r.window = 0#u64) && decide (¬ r.syn = true)) &&
          ((decide (r.lifted = row.incarnation.recv.next) && (r.ack || r.urg)) ||
            (decide (r.lifted = core.num.U64.saturating_add row.incarnation.recv.next 1#u64) &&
              r.ack))) = true)))) =
      r.rejected row.incarnation.recv.next := by
  simp only [OpenReads.rejected, OpenReads.zeroWindow, decide_not,
    Bool.decide_eq_true]

/-- The fourth check's test as the translation writes it. -/
private theorem syn_ends_eq (row : conn.Conn B E) (r : OpenReads) :
    (r.syn && decide (¬ ((decide (r.lifted < row.incarnation.recv.next) &&
      TcpLayerStateRead.synReceived row.incarnation.state) &&
        TcpLayerReturnsToListen.returnsToListen row) = true)) = r.synEnds row := by
  simp only [OpenReads.synEnds, decide_not, Bool.decide_eq_true]

private theorem paws_hit_eq (r : OpenReads) :
    (r.paws && decide (¬ r.unsent = true)) = r.pawsHit := by
  simp only [OpenReads.pawsHit, decide_not, Bool.decide_eq_true]

/-- The owed-segment test at the end of the `Go` tail as the translation
writes it. -/
private theorem more_owed_eq (row : conn.Conn B E) (u : U64) :
    (((((row.incarnation.ack_owed || decide (u > 0#u64)) || decide (¬ (!finPending row) = true)) ||
        decide (¬ (!resendOwed row) = true)) || keepAliveOwed row) ||
        decide (row.incarnation.send.next = row.incarnation.send.iss)) = moreOwed row u := by
  unfold moreOwed
  cases finPending row <;> cases resendOwed row <;> rfl

/-! ## From a run to `ArriveOpenGeneralWithRun` -/

/-- A run of `arrive_open_general_with` is an `ArriveOpenGeneralWithRun`. -/
theorem arrive_open_general_with_to_run {row row' : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply}
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
      ok (reply, row')) :
    ArriveOpenGeneralWithRun iR iM eR eM row seg bytes sack sackLen ce reply row' := by
  unfold arrive.Conn.arrive_open_general_with at h
  obtain ⟨rst, readRst, h⟩ := Library.bind_ok_inv h
  rcases ite_ok h with ⟨isRst, h⟩ | ⟨notRst, h⟩
  · obtain ⟨row1, reset, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [isRst] at readRst
    exact .reset readRst reset
  have readRst : arrive.has seg.flags arrive.RST = ok false := by
    rw [readRst]; simpa using notRst
  obtain ⟨unsent, synAckUnsent, h⟩ := Library.bind_ok_inv h
  obtain ⟨length, segmentLength, h⟩ := Library.bind_ok_inv h
  obtain ⟨paws, pawsRejects, h⟩ := Library.bind_ok_inv h
  obtain ⟨window, receiveWindow, h⟩ := Library.bind_ok_inv h
  obtain ⟨acc, acceptable, h⟩ := Library.bind_ok_inv h
  obtain ⟨lifted, liftSeq, h⟩ := Library.bind_ok_inv h
  obtain ⟨syn, readSyn, h⟩ := Library.bind_ok_inv h
  obtain ⟨ack, readAck, h⟩ := Library.bind_ok_inv h
  obtain ⟨urg, readUrg, h⟩ := Library.bind_ok_inv h
  obtain ⟨sat, satRun, h⟩ := Library.bind_ok_inv h
  have satEq : sat = core.num.U64.saturating_add row.incarnation.recv.next 1#u64 := by
    simp only [lift] at satRun; exact (Result.ok_injective satRun).symm
  subst satEq
  let r : OpenReads := ⟨unsent, length, paws, window, acc, lifted, syn, ack, urg⟩
  have checks : OpenChecks iR iM eR eM row seg r :=
    ⟨readRst, synAckUnsent, segmentLength, pawsRejects, receiveWindow, acceptable,
      liftSeq, readSyn, readAck, readUrg⟩
  have test := rejected_eq row r
  obtain ⟨⟨retried, retryRow⟩, retry, h⟩ := Library.bind_ok_inv h
  rw [paws_hit_eq r] at retry h
  simp only [uncurry_apply_pair] at h
  cases retried
  case some answered =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
    exact .passiveRetry checks retry
  have unchanged := retry_passive_syn_declined iR iM eR eM retry
  subst retryRow
  rcases ite_ok h with ⟨turned, h⟩ | ⟨passed, h⟩
  · have rejected : r.rejected row.incarnation.recv.next = true := by rw [← test]; exact turned
    obtain ⟨⟨s1, timeWait⟩, readTimeWait, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := time_wait_read row s1 timeWait readTimeWait
    simp only [uncurry_apply_pair, state_eta] at h
    obtain ⟨pl, readPl, h⟩ := Library.bind_ok_inv h
    have plEq : pl = r.pacedLength row.incarnation.state := by
      unfold OpenReads.pacedLength
      dsimp only [r]
      revert readPl
      cases syn <;> cases synPaced row.incarnation.state <;>
        exact fun read => (Result.ok_injective read).symm
    subst plEq
    obtain ⟨⟨paced, row0⟩, pacing, h⟩ := Library.bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨row1, answerStep, h⟩ := Library.bind_ok_inv h
    have answer : row1 = if paced then row0 else ackOwed row0 := by
      cases paced <;> simp only [Bool.false_eq_true, ↓reduceIte] at answerStep ⊢ <;>
        exact (Result.ok_injective answerStep).symm
    rcases ite_ok h with ⟨hit, h⟩ | ⟨miss, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hit' : r.pawsHit = true := by exact hit
      exact .unacceptable checks rejected retry pacing answer (.paws hit')
    · have miss' : r.pawsHit = false := by
        exact Bool.eq_false_iff.mpr miss
      simp only [lift, bind_ok] at h
      obtain ⟨row2, crossStep, h⟩ := Library.bind_ok_inv h
      obtain ⟨row3, timeWait, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      split at crossStep
      · rename_i synAck
        exact .unacceptable checks rejected retry pacing answer (.crossing miss' (by simpa using synAck) crossStep timeWait)
      · rename_i notSynAck
        rw [← Result.ok_injective crossStep] at timeWait
        exact .unacceptable checks rejected retry pacing answer (.outside miss' (by simpa using notSynAck) timeWait)
  have accepted : r.rejected row.incarnation.recv.next = false := by
    rw [← test]; exact Bool.eq_false_iff.mpr passed
  obtain ⟨⟨s, b5⟩, readState, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := TcpLayerStateRead.state_read_inv
    ((TcpLayerStateRead.state_read row).symm.trans readState)
  simp only [uncurry_apply_pair, state_eta] at h
  rw [TcpLayerReturnsToListen.returns_to_listen_eq, bind_ok, syn_ends_eq row r] at h
  rcases ite_ok h with ⟨isSyn, h⟩ | ⟨notSyn, h⟩
  · obtain ⟨row1, openSyn, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .syn checks accepted isSyn retry openSyn
  have goesOn : r.synEnds row = false := Bool.eq_false_iff.mpr notSyn
  rcases ite_ok h with ⟨isAck, h⟩ | ⟨notAck, h⟩
  swap
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .noAck checks accepted goesOn retry (Bool.eq_false_iff.mpr notAck)
  rcases ite_ok h with ⟨isUnsent, h⟩ | ⟨notUnsent, h⟩
  · exact .beforeSynAck checks accepted goesOn isAck isUnsent h
  have sent : r.unsent = false := Bool.eq_false_iff.mpr notUnsent
  obtain ⟨⟨step, row1⟩, ackWith, h⟩ := Library.bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b7, readStep, h⟩ := Library.bind_ok_inv h
  have goIff := step_read step b7 readStep
  rcases ite_ok h with ⟨isGo, h⟩ | ⟨notGo, h⟩
  swap
  · have notGo' : step ≠ .Go := fun go => notGo (goIff.mpr go)
    obtain ⟨b8, owed, h⟩ := Library.bind_ok_inv h
    have b8Eq : b8 = (row1.incarnation.ack_owed || row1.owes) := by
      cases hx : row1.incarnation.ack_owed <;>
        simp only [hx, Bool.false_eq_true, ↓reduceIte] at owed <;>
        rw [← Result.ok_injective owed] <;> simp
    subst b8Eq
    cases step with
    | Go => exact absurd rfl notGo'
    | Drop =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .stopped checks accepted goesOn isAck sent ackWith notGo'
    | Reset reset =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact .stopped checks accepted goesOn isAck sent ackWith notGo'
  rw [goIff.mp isGo] at ackWith
  -- The `Go` tail.
  obtain ⟨row2, heard, h⟩ := Library.bind_ok_inv h
  obtain ⟨row3, stampStep, h⟩ := Library.bind_ok_inv h
  have stamp : GoStamp iR iM eR eM row2 seg acc row3 := by
    split at stampStep
    · rename_i accepted
      obtain ⟨⟨s1, b8⟩, readStamps, stampStep⟩ := Library.bind_ok_inv stampStep
      obtain ⟨rfl, rfl⟩ := stamps_read row2 s1 b8 readStamps
      simp only [uncurry_apply_pair, stamps_eta] at stampStep
      unfold stampsOn at stampStep
      cases hs : row2.incarnation.agreed.stamps
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at stampStep
        rw [← Result.ok_injective stampStep]
        exact .kept (Or.inr hs)
      · simp only [hs, ↓reduceIte] at stampStep
        exact .noted accepted hs stampStep
    · rename_i rejected
      rw [← Result.ok_injective stampStep]
      exact .kept (Or.inl (Bool.eq_false_iff.mpr rejected))
  obtain ⟨⟨e, b8⟩, readEcn, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := ecn_read row3 e b8 readEcn
  simp only [uncurry_apply_pair] at h
  obtain ⟨cwr, readCwr, h⟩ := Library.bind_ok_inv h
  obtain ⟨es, clear, h⟩ := Library.bind_ok_inv h
  have cleared : es = ecnCleared row3 cwr := by
    revert clear
    unfold ecnCleared ecnOn
    cases row3.incarnation.agreed.ecn <;> cases cwr <;> intro clear <;>
      simp only [Bool.false_and, Bool.and_self, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte] at clear ⊢ <;>
      exact (Result.ok_injective clear).symm
  subst cleared
  obtain ⟨b10, readOn, h⟩ := Library.bind_ok_inv h
  obtain rfl := ecn_on_read row3 b10 readOn
  obtain ⟨row4, markStep, h⟩ := Library.bind_ok_inv h
  have mark : GoMark iR iM eR eM row3 ce acc cwr row4 := by
    simp only [ecn_agreed_eta] at markStep
    rcases ite_ok markStep with ⟨go, markStep⟩ | ⟨stay, markStep⟩
    · simp only [Bool.and_eq_true] at go
      obtain ⟨⟨ce_, accepted⟩, on⟩ := go
      have on' : row3.incarnation.agreed.ecn = .On := by
        revert on; unfold ecnOn; cases row3.incarnation.agreed.ecn <;> simp
      refine .marked ce_ accepted on' ?_
      unfold ecnCleared at markStep
      rw [on'] at markStep
      cases cwr <;> exact markStep
    · rw [← Result.ok_injective markStep]
      refine .unmarked ?_
      cases ce
      · exact Or.inl rfl
      · cases acc
        · exact Or.inr (Or.inl rfl)
        · right; right
          revert stay; unfold ecnOn
          cases row3.incarnation.agreed.ecn <;> simp
  obtain ⟨entered, synStep, h⟩ := Library.bind_ok_inv h
  have synAck : GoSynAckEcn iR iM eR eM row4 seg syn entered := by
    rcases ite_ok synStep with ⟨isSyn, synStep⟩ | ⟨noSyn, synStep⟩
    · obtain ⟨ecnRow, settle, refresh⟩ := Library.bind_ok_inv synStep
      rw [isSyn]
      exact ⟨ecnRow, settle, refresh⟩
    · rw [Bool.eq_false_iff.mpr noSyn]
      exact (Result.ok_injective synStep).symm
  obtain ⟨row5, text, h⟩ := Library.bind_ok_inv h
  obtain ⟨row6, answerStep, h⟩ := Library.bind_ok_inv h
  have answered : row6 = answerOutside acc length row5 := by
    unfold answerOutside
    split at answerStep
    · rename_i accepted
      simp only [accepted, ↓reduceIte]
      exact (Result.ok_injective answerStep).symm
    · rename_i rejected
      simp only [Bool.eq_false_iff.mpr rejected, Bool.false_eq_true, ↓reduceIte]
      exact (Result.ok_injective
        ((paced_answer_step iR iM eR eM row5 length).symm.trans answerStep)).symm
  subst answered
  obtain ⟨⟨s1, b11⟩, readState, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := state_read (answerOutside acc length row5) s1 b11 readState
  simp only [uncurry_apply_pair] at h
  rcases ite_ok h with ⟨closed, h⟩ | ⟨open_, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have closed' : (answerOutside acc length row5).incarnation.state = .Closed := by
      unfold isClosed at closed
      revert closed
      cases (answerOutside acc length row5).incarnation.state <;> simp
    exact .go checks accepted goesOn isAck sent ackWith
      (.run heard stamp readCwr mark readSyn synAck text (.closed closed'))
  have live : (answerOutside acc length row5).incarnation.state ≠ .Closed := by
    intro closed
    apply open_
    unfold isClosed
    rw [closed]
  obtain ⟨u, unsent, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨f, b12⟩, readFin, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := fin_read (answerOutside acc length row5) f b12 readFin
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨rs, b13⟩, readResend, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := resend_read (answerOutside acc length row5) rs b13 readResend
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨ka, b14⟩, readKa, h⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := keep_alive_read (answerOutside acc length row5) ka b14 readKa
  simp only [uncurry_apply_pair] at h
  rw [more_owed_eq] at h
  have tail := GoTail.run (iR := iR) (iM := iM) (eR := eR) (eM := eM) (bytes := bytes)
    (length := length) heard stamp readCwr mark readSyn synAck text (.live live unsent)
  rcases ite_ok h with ⟨more, h⟩ | ⟨quiet, h⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [more, ↓reduceIte] at tail
    exact .go checks accepted goesOn isAck sent ackWith tail
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp only [quiet, Bool.false_eq_true, ↓reduceIte] at tail
    exact .go checks accepted goesOn isAck sent ackWith tail

/-! ## From `ArriveOpenGeneralWithRun` to a run -/

/-- The translation past the reads of `OpenChecks`, up to the passive retry,
rewritten with what the checks answered. -/
local macro "open_checked " r:ident checks:ident :
    tactic => `(tactic| (
  unfold arrive.Conn.arrive_open_general_with
  rw [($checks).readRst, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [($checks).synAckUnsent, bind_ok, ($checks).segmentLength, bind_ok, ($checks).pawsRejects,
    bind_ok, ($checks).receiveWindow, bind_ok, ($checks).acceptable, bind_ok, ($checks).liftSeq,
    bind_ok, ($checks).readSyn, bind_ok, ($checks).readAck, bind_ok, ($checks).readUrg, bind_ok]
  simp only [lift, bind_ok]
  rw [paws_hit_eq $r]))

/-- `open_checked` past a declined passive retry, up to the unacceptable test. -/
local macro "open_declined " row:ident r:ident checks:ident retry:ident :
    tactic => `(tactic| (
  open_checked $r $checks
  rw [$retry:ident, bind_ok]
  simp only [uncurry_apply_pair]
  rw [rejected_eq $row $r]))

/-- `open_declined` past the unacceptable test, up to the fourth check. -/
local macro "fourth_check " row:ident r:ident accepted:ident : tactic => `(tactic| (
  rw [ite_eq_right (Bool.eq_false_iff.mp $accepted)]
  refine (congrArg (fun x => Std.bind x _) (TcpLayerStateRead.state_read $row)).trans ?_
  rw [bind_ok]
  simp only [uncurry_apply_pair, state_eta]
  rw [TcpLayerReturnsToListen.returns_to_listen_eq, bind_ok, syn_ends_eq $row $r]))

/-- An `ArriveOpenGeneralWithRun` is a run of `arrive_open_general_with`. -/
theorem arrive_open_general_with_of_run {row row' : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {reply : arrive.Reply}
    (run : ArriveOpenGeneralWithRun iR iM eR eM row seg bytes sack sackLen ce reply row') :
    arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
      ok (reply, row') := by
  match run with
  | .reset (readRst := readRst) (reset := reset) .. =>
    unfold arrive.Conn.arrive_open_general_with
    rw [readRst, bind_ok]
    simp only [↓reduceIte, reset, bind_ok]
  | .passiveRetry (r := r) (checks := checks) (retry := retry) =>
    open_checked r checks
    rw [retry, bind_ok]
    rfl
  | .unacceptable (r := r) (paced := paced) (row0 := row0) (row1 := row1) (row' := row')
      (checks := checks) (rejected := rejected) (retry := retry) (pacing := pacing) (answer := answer)
      (after := after) .. =>
    open_declined row r checks retry
    rw [ite_eq_left rejected]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (row.incarnation.state, !synPaced row.incarnation.state))).trans ?_
    · unfold synPaced; cases row.incarnation.state <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair, state_eta]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (r.pacedLength row.incarnation.state))).trans ?_
    · unfold OpenReads.pacedLength
      cases r.syn <;> cases synPaced row.incarnation.state <;> rfl
    rw [bind_ok, pacing, bind_ok]
    simp only [uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row1)).trans ?_
    · rw [answer]
      cases paced <;> rfl
    rw [bind_ok]
    match after with
    | .paws (hit := hit) .. =>
      rw [ite_eq_left hit]
    | .crossing (row2 := row2) (row' := row') (miss := miss) (synAck := synAck)
        (crossed := crossed) (timeWait := timeWait) .. =>
      have answered : (decide (¬ paced = true) &&
          decide (seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN ||| arrive.ACK)) = true := by
        simpa using synAck
      rw [ite_eq_right (Bool.eq_false_iff.mp miss), ite_eq_left answered]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row2)).trans ?_
      · exact crossed
      rw [bind_ok, timeWait, bind_ok]
    | .outside (miss := miss) (notSynAck := notSynAck) (timeWait := timeWait) .. =>
      have passed : ¬ (decide (¬ paced = true) &&
          decide (seg.flags &&& (arrive.SYN ||| arrive.ACK) = arrive.SYN ||| arrive.ACK)) = true := by
        simpa using notSynAck
      rw [ite_eq_right (Bool.eq_false_iff.mp miss), ite_eq_right passed, bind_ok]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row')).trans ?_
      · exact timeWait
      rw [bind_ok]
  | .syn (r := r) (checks := checks) (accepted := accepted) (syn := syn) (retry := retry) (openSyn := openSyn) .. =>
    open_declined row r checks retry
    fourth_check row r accepted
    rw [ite_eq_left syn, openSyn, bind_ok]
  | .noAck (r := r) (checks := checks) (accepted := accepted) (goesOn := goesOn) (retry := retry)
      (noAck := noAck) .. =>
    open_declined row r checks retry
    fourth_check row r accepted
    rw [ite_eq_right (Bool.eq_false_iff.mp goesOn),
      ite_eq_right (Bool.eq_false_iff.mp noAck)]
  | .beforeSynAck (r := r) (checks := checks) (accepted := accepted) (goesOn := goesOn) (ack := ack)
      (unsent := unsent) (answer := answer) .. =>
    have retry := retry_passive_syn_of_ack iR iM eR eM row seg r.lifted r.pawsHit r.unsent
      (checks.readAck.trans (congrArg ok ack))
    open_declined row r checks retry
    fourth_check row r accepted
    rw [ite_eq_right (Bool.eq_false_iff.mp goesOn), ite_eq_left ack,
      ite_eq_left unsent]
    exact answer
  | .stopped (r := r) (step := step) (row1 := row1) (checks := checks) (accepted := accepted)
      (goesOn := goesOn) (ack := ack) (sent := sent) (ackWith := ackWith) (notGo := notGo) .. =>
    have retry := retry_passive_syn_of_ack iR iM eR eM row seg r.lifted r.pawsHit r.unsent
      (checks.readAck.trans (congrArg ok ack))
    open_declined row r checks retry
    fourth_check row r accepted
    rw [ite_eq_right (Bool.eq_false_iff.mp goesOn), ite_eq_left ack,
      ite_eq_right (Bool.eq_false_iff.mp sent), ackWith, bind_ok]
    simp only [uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok false)).trans ?_
    · cases step with
      | Go => exact absurd rfl notGo
      | Drop => rfl
      | Reset _ => rfl
    rw [bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (row1.incarnation.ack_owed || row1.owes))).trans ?_
    · cases row1.incarnation.ack_owed <;> simp
    rw [bind_ok]
    cases step with
    | Go => exact absurd rfl notGo
    | Drop => rfl
    | Reset _ => rfl
  | .go (r := r) (checks := checks) (accepted := accepted) (goesOn := goesOn) (ack := ack)
      (sent := sent) (ackWith := ackWith) (tail := tail) .. =>
    have retry := retry_passive_syn_of_ack iR iM eR eM row seg r.lifted r.pawsHit r.unsent
      (checks.readAck.trans (congrArg ok ack))
    open_declined row r checks retry
    fourth_check row r accepted
    rw [ite_eq_right (Bool.eq_false_iff.mp goesOn), ite_eq_left ack,
      ite_eq_right (Bool.eq_false_iff.mp sent), ackWith, bind_ok]
    simp only [uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok true)).trans ?_
    · rfl
    rw [bind_ok]
    simp only [↓reduceIte]
    match tail with
    | .run (cwr := cwr) (syn := syn) (row2 := row2) (row3 := row3) (row4 := row4) (entered := entered)
        (row5 := row5) (heard := heard) (stamp := stamp) (readCwr := readCwr) (mark := mark)
        (readSyn := readSyn) (synAck := synAck) (text := text) (owes := owes) .. =>
    rw [heard, bind_ok]
    -- The TSopt step.
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row3)).trans ?_
    · match stamp with
      | .noted (accepted := accepted) (on := on) (note := note) .. =>
        rw [ite_eq_left accepted]
        refine (congrArg (fun x => Std.bind x _)
          (?_ : _ = ok (row2.incarnation.agreed.stamps, true))).trans ?_
        · rw [on]
        rw [bind_ok]
        simp only [uncurry_apply_pair, stamps_eta, ↓reduceIte]
        exact note
      | .kept (skip := skip) .. =>
        cases hacc : r.acceptable
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · have off : row2.incarnation.agreed.stamps = .Off := by
            rcases skip with notAcc | off
            · rw [hacc] at notAcc; cases notAcc
            · exact off
          simp only [↓reduceIte]
          refine (congrArg (fun x => Std.bind x _)
            (?_ : _ = ok (row2.incarnation.agreed.stamps, false))).trans ?_
          · rw [off]
          rw [bind_ok]
          simp only [uncurry_apply_pair, stamps_eta, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok]
    -- The ECN step.
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (row3.incarnation.agreed.ecn, ecnOn row3))).trans ?_
    · unfold ecnOn; cases row3.incarnation.agreed.ecn <;> rfl
    rw [bind_ok]
    simp only [uncurry_apply_pair]
    rw [readCwr, bind_ok]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (ecnCleared row3 cwr))).trans ?_
    · unfold ecnCleared ecnOn
      cases row3.incarnation.agreed.ecn <;> cases cwr <;> rfl
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (ecnOn row3))).trans ?_
    · unfold ecnOn; cases row3.incarnation.agreed.ecn <;> rfl
    rw [bind_ok, ecn_agreed_eta, ecn_agreed_eta]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok row4)).trans ?_
    · match mark with
      | .marked (ce_ := ce_) (accepted := accepted) (on := on) (refresh := refresh) .. =>
        have go : (ce && r.acceptable && ecnOn row3) = true := by
          simp only [ce_, accepted, ecnOn, on, Bool.and_self]
        rw [ite_eq_left go]
        unfold ecnCleared
        rw [on]
        cases cwr <;> exact refresh
      | .unmarked (skip := skip) .. =>
        have stay : (ce && r.acceptable && ecnOn row3) = false := by
          unfold ecnOn
          rcases skip with off | off | off <;> simp only [off, Bool.false_and, Bool.and_false]
        rw [ite_eq_right (Bool.eq_false_iff.mp stay)]
    rw [bind_ok]
    -- The ECN setting of an old SYN,ACK.
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok entered)).trans ?_
    · have same := Result.ok_injective (checks.readSyn.symm.trans readSyn)
      cases syn
      · obtain rfl : entered = row4 := synAck
        rw [ite_eq_right (Bool.eq_false_iff.mp same)]
      · obtain ⟨_, settle, refresh⟩ := synAck
        rw [ite_eq_left same, settle, bind_ok, refresh]
    rw [bind_ok, text, bind_ok]
    -- The ACK owed outside the window.
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (answerOutside r.acceptable r.length row5))).trans ?_
    · unfold answerOutside
      cases r.acceptable
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact paced_answer_step iR iM eR eM row5 r.length
      · simp only [↓reduceIte]
    rw [bind_ok]
    -- What the row owes.
    match owes with
    | .closed (closed := closed) .. =>
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable r.length row5).incarnation.state, true))).trans ?_
      · rw [closed]
      rw [bind_ok]
      simp only [uncurry_apply_pair, ↓reduceIte]
    | .live (u := u) (live := live) (unsent := unsent) .. =>
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable r.length row5).incarnation.state, false))).trans ?_
      · cases hs : (answerOutside r.acceptable r.length row5).incarnation.state <;>
          first | exact absurd hs live | rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok u)).trans ?_
      · exact unsent
      rw [bind_ok]
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable r.length row5).incarnation.send.fin,
          !finPending (answerOutside r.acceptable r.length row5)))).trans ?_
      · unfold finPending
        cases (answerOutside r.acceptable r.length row5).incarnation.send.fin <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable r.length row5).incarnation.resend,
          !resendOwed (answerOutside r.acceptable r.length row5)))).trans ?_
      · unfold resendOwed
        cases (answerOutside r.acceptable r.length row5).incarnation.resend <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok ((answerOutside r.acceptable r.length row5).incarnation.keep_alive_owed,
          keepAliveOwed (answerOutside r.acceptable r.length row5)))).trans ?_
      · unfold keepAliveOwed
        cases (answerOutside r.acceptable r.length row5).incarnation.keep_alive_owed <;> rfl
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      rw [more_owed_eq]
      by_cases more : moreOwed (answerOutside r.acceptable r.length row5) u = true
      · rw [ite_eq_left more, ite_eq_left more]
      · rw [ite_eq_right more, ite_eq_right more]

/-- The effect lemma of `Conn::arrive_open_general_with`. -/
theorem arrive_open_general_with_effect (row : conn.Conn B E) (seg : arrive.Seg)
    (bytes : Slice U8) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (ce : Bool) (reply : arrive.Reply) (row' : conn.Conn B E) :
    arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
        ok (reply, row') ↔
      ArriveOpenGeneralWithRun iR iM eR eM row seg bytes sack sackLen ce reply row' :=
  ⟨arrive_open_general_with_to_run iR iM eR eM, arrive_open_general_with_of_run iR iM eR eM⟩

/-- On a segment the acceptance test refuses, the IP CE mark changes nothing:
the run reads `ce` only for an acceptable segment (RFC 3168 §6.1.5). An
equation over the whole `Result`, failures included, which the iff over `ok`
cannot give. -/
theorem arrive_open_general_with_ce_unaccepted {row : conn.Conn B E} {seg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ce : Bool} {length window : U64}
    (segmentLength : arrive.segment_length seg = ok length)
    (receiveWindow : conn.Conn.receive_window iR iM eR eM row = ok window)
    (unaccepted : arrive.acceptable row.incarnation.recv.next window seg.seq length = ok false) :
    arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen ce =
      arrive.Conn.arrive_open_general_with iR iM eR eM row seg bytes sack sackLen false := by
  unfold arrive.Conn.arrive_open_general_with
  simp only [segmentLength, receiveWindow, unaccepted, bind_ok, Bool.and_false, Bool.false_and]

end TcpEffect
