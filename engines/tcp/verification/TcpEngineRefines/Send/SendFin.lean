import TcpEngineRefines.Send.Extend
import TcpEngineRefines.Send.Render
import TcpEngineRefines.Send.Ring
import TcpEngineRefines.Send.Lookup
import TcpEngineRefines.SettleReads
import TcpEngineRefines.Events.Abort

/-! # Sending our FIN (RFC 9293 sections 3.6 and 3.10.4)

`send_fin_mid`: the translated `send_fin`, in the middle of an event, is
`TcpSpec.sendFin`: when `finReady` (a CLOSE is queued, every octet of
text has been sent, no FIN yet, the send window has room and the queue
has a free entry) the FIN takes SND.NXT, SND.NXT moves past it, the state
moves on (CLOSE-WAIT and LAST-ACK to LAST-ACK, CLOSING stays, the rest to
FIN-WAIT-1), the entry joins the retransmission queue and its segment is
staged; otherwise nothing changes. The `.close` arms that send a FIN and
`dispatch`'s tail call it.

Premises beyond `Mid`: the spec's send-side invariant `SendReach.Side`
(no FIN is outstanding before ours, the flight and the reported ranges are
bounded), SND.UNA + SND.WND below 2^64 and the window shift at most 14
(`Positions`), and the scoreboard's size covering the largest flight
(`Body.sackFits`, which `Tcp::new` checks).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The states `finReady` admits all hold sequence space. -/
theorem finReady_holds {t : TcpSpec.Tcb} (h : TcpSpec.finReady t = true) :
    TcpSpec.holdsSequence t.state = true := by
  unfold TcpSpec.finReady at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, st⟩, -⟩ := h
  rcases st with ((((h | h) | h) | h) | h) | h <;> rw [h] <;> rfl

/-- The state after our FIN (`TcpSpec.sendFin`). -/
def finState (st : TcpSpec.State) : TcpSpec.State :=
  if st = .closeWait ∨ st = .lastAck then .lastAck else if st = .closing then .closing
  else .finWaitOne

/-- The translated state match of `send_fin` is `finState`. -/
theorem fin_state_spec (x : types.State) :
    ∃ y, (match x with
      | types.State.Closed => ok types.State.FinWaitOne
      | types.State.Pending => ok types.State.FinWaitOne
      | types.State.Listen => ok types.State.FinWaitOne
      | types.State.SynSent => ok types.State.FinWaitOne
      | types.State.SynReceived => ok types.State.FinWaitOne
      | types.State.Established => ok types.State.FinWaitOne
      | types.State.FinWaitOne => ok types.State.FinWaitOne
      | types.State.FinWaitTwo => ok types.State.FinWaitOne
      | types.State.CloseWait => ok types.State.LastAck
      | types.State.Closing => ok types.State.Closing
      | types.State.LastAck => ok types.State.LastAck
      | types.State.TimeWait => ok types.State.FinWaitOne : Result types.State) = ok y ∧
      state y = finState (state x) := by
  cases x <;> exact ⟨_, rfl, by decide⟩

/-- RFC 9293 sections 3.6 and 3.10.4: `send_fin` is `TcpSpec.sendFin`, in
the middle of an event. -/
theorem send_fin_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    {SS Y D : Nat} (side : TcpSpec.SendReach.Side SS Y D t)
    (fits : t.sndUna + (t.sndWindow : Int) < 2 ^ 64) (scale : t.receiveScale ≤ 14)
    (room : fx.length < 24) :
    ∃ s', rules.Tcp.send_fin W.asRef W.asMut W.clone W.services s = ok s' ∧
      Mid W s' a (TcpSpec.sendFin t).1 rel (fx ++ (TcpSpec.sendFin t).2) := by
  have b := mid.body
  have sackFits := b.sackFits
  have r := b.tcb
  have hready := fin_ready_spec W s t b fits
  cases hf : TcpSpec.finReady t
  · refine ⟨s, ?_, ?_⟩
    · unfold rules.Tcp.send_fin; simp only [hready, hf, bind_ok, Bool.false_eq_true, ↓reduceIte]
    · simp only [TcpSpec.sendFin, hf, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact mid
  have holds := finReady_holds hf
  have hf' := hf
  unfold TcpSpec.finReady at hf'
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    List.isEmpty_iff, Option.isNone_iff_eq_none] at hf'
  obtain ⟨⟨⟨⟨⟨queued, unsent⟩, finNone⟩, window⟩, -⟩, spare⟩ := hf'
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b.send
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  -- The text ends at SND.NXT: nothing is unsent and no FIN is out.
  have atNext : base + (text.length : Int) = t.sndNext := by
    have := shape.cursor.unsent_at holds finNone
    rw [unsent] at this; simpa using this
  -- The flight is at most the send buffer plus the SYN.
  have flight : t.sndNext - t.sndUna ≤ t.sendCapacity + 1 := by
    have chain := side.chain holds
    have sum := TcpSpec.SendReach.chain_sum _ _ _ chain
    have cells := TcpSpec.SendReach.seqCells_eq t.outstanding
    have room := side.room
    have syns := side.syns
    have fins := side.finNone finNone
    have cap := side.capacity
    omega
  have nfits : s.tcb.snd_next.val + (1#u64).val ≤ U64.max := by
    have w1 := window
    have w2 := fits
    have : (s.tcb.snd_next.val : Int) < 18446744073709551615 := by rw [nxt]; omega
    have h1 : (1#u64 : U64).val = 1 := rfl
    rw [h1]; exact le_u64_max _ (by omega)
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.add_spec nfits)
  obtain ⟨st, hst, hstv⟩ := fin_state_spec s.tcb.state
  let e : send.Sent :=
    { send.Sent.EMPTY with
      start := s.tcb.snd_next
      fin := true
      first_sent_at := s.tcb.now
      sent_at := s.tcb.now }
  let sp : TcpSpec.Sent :=
    { start := t.sndNext, fin := true, firstSentAt := t.now, sentAt := t.now }
  have erel : SentRel base text e sp :=
    { start := nxt
      syn := by simp [e, sp, send.Sent.EMPTY]
      fin := by simp [e, sp]
      psh := by simp [e, sp, send.Sent.EMPTY]
      len := by simp [e, sp, send.Sent.EMPTY]
      data := by simp [e, sp, send.Sent.EMPTY]
      retained := by simp only [textStart, e, send.Sent.EMPTY]; simp; omega
      firstSentAt := r.now, sentAt := r.now,
      transmissions := by simp [e, sp, send.Sent.EMPTY]
      timeoutSent := by simp [e, sp, send.Sent.EMPTY]
      probe := by simp [e, sp, send.Sent.EMPTY]
      probeMtu := by simp [e, sp, send.Sent.EMPTY] }
  obtain ⟨ok_, q', hpush, hb, hview, -⟩ :=
    sent_push_back_spec s.sent base text t.outstanding (liveStamps t) sv e sp erel
      (by simp [e, send.Sent.EMPTY])
  have lenlt : s.sent.len.val < SENT.val := by
    rw [← ringEntries_length s.sent sv.len, sv.entries.length_eq, ← b.sentCapacity]
    exact spare
  have sv' := hview (hb.mpr lenlt)
  -- The spec's step.
  let U : TcpSpec.Tcb :=
    { t with
      finSeq := some t.sndNext, sndNext := t.sndNext + 1, lastSentAt := t.now,
      state := finState t.state, outstanding := t.outstanding ++ [sp] }
  have hspec : TcpSpec.sendFin t = (U, [.segment (TcpSpec.render U sp)]) := by
    unfold TcpSpec.sendFin; simp only [hf, ↓reduceIte]; rfl
  rw [hspec]
  -- The engine's TCB after the FIN.
  let tc : control.Tcb :=
    { s.tcb with
      snd_next := i, state := st, fin_seq := some s.tcb.snd_next,
      last_sent_at := s.tcb.now }
  have stU : state st = U.state := by rw [hstv, r.state]
  have uHolds : TcpSpec.holdsSequence U.state = true := by
    show TcpSpec.holdsSequence (finState t.state) = true
    unfold finState; split_ifs <;> rfl
  have uOpen : ¬ (U.state = .synSent ∨ U.state = .synReceived) := by
    show ¬ (finState t.state = .synSent ∨ finState t.state = .synReceived)
    unfold finState; split_ifs <;> simp
  have r' : TcbRel tc U :=
    { r with
      sndNext := by show (i.val : Int) = t.sndNext + 1; rw [hiv]; push_cast; rw [nxt]; rfl
      state := stU
      finSeq := fun p => by
        show some t.sndNext = some p ↔ ∃ x, some s.tcb.snd_next = some x ∧ spos x p
        constructor
        · intro h; cases h; exact ⟨_, rfl, nxt⟩
        · rintro ⟨x, hx, hp⟩; cases hx; rw [← hp, nxt]
      lastSentAt := r.now
      rtt := r.rtt.leave uOpen }
  -- The text and the packed queue gain the FIN entry, which has no text.
  have flat : (t.outstanding ++ [sp]).flatMap (·.data) = t.outstanding.flatMap (·.data) := by
    simp [sp]
  have htext' : text = U.outstanding.flatMap (·.data) ++ U.unsent := by
    show text = (t.outstanding ++ [sp]).flatMap (·.data) ++ t.unsent
    rw [flat]; exact htext
  have flatLen : ((t.outstanding.flatMap (·.data)).length : Int) = text.length := by
    rw [htext, unsent]; simp
  have shape' : SendShape base text U :=
    { cursor := fun _ => by
        show base + (text.length : Int) + (if (some t.sndNext).isSome then 1 else 0) =
          t.sndNext + 1 + (t.unsent.length : Int)
        rw [unsent]; simp; omega
      packed := packed_append base t.outstanding sp shape.packed
        (noFin_of_count (side.finNone finNone)) (by
          show t.sndNext + (if false = true then 1 else 0) = base + _
          rw [flatLen]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; omega)
      fin := fun _ => ⟨queued, unsent⟩
      quiet := fun h => absurd uHolds (by rw [h]; decide) }
  have board' : BoardView s.peer U :=
    boardView_extend b.board rfl rfl (by show t.sndNext ≤ t.sndNext + 1; omega)
      (fun x hx => (side.sackRange x hx).2)
      (by show t.sndNext + 1 - t.sndUna ≤ 64 * SACK_WORDS.val; omega)
  have w0 := b.window
  have ob := mid.outlets
  have f := mid.frame
  have m1 : Mid W { s with tcb := tc, sent := q' } a U rel fx :=
    { body :=
        { tcb := r'
          window := ⟨w0.shape, w0.runs, w0.next, w0.ready, w0.held⟩
          send := ⟨base, text, rv, sv', hu, hu2, htext', shape'⟩
          gather := b.gather
          board := board'
          deferredLen := b.deferredLen
          deferredFull := b.deferredFull
          deferred := b.deferred
          deferredExact := b.deferredExact
          retained := b.retained
          retainedExact := b.retainedExact
          retainedFormed := b.retainedFormed
          options := b.options
          sentCapacity := b.sentCapacity
          clock := b.clock
          recvFits := b.recvFits
          sackFits := b.sackFits }
      outlets := ⟨ob.ip, ob.user⟩
      frame := ⟨f.pair, f.ipCapacity, f.userCapacity, f.batchReserve, f.choice, f.serves, f.recv,
        f.deferFits⟩
      staged := mid.staged
      releasing := mid.releasing
      released := mid.released
      owed := mid.owed }
  obtain ⟨seg, hseg, hsegv⟩ := render_empty_spec W { s with tcb := tc, sent := q' } r'
    scale erel (by simp [e, send.Sent.EMPTY]) (by simp [e, send.Sent.EMPTY])
  have built := render_empty_built W { s with tcb := tc, sent := q' } r' scale erel
    (by simp [e, send.Sent.EMPTY]) (by simp [e, send.Sent.EMPTY]) hseg
  obtain ⟨s', hemit, -, m2⟩ := emit_mid W m1 seg room built
  refine ⟨s', ?_, ?_⟩
  · have hpush' := hpush
    have hseg' := hseg
    have hemit' := hemit
    simp only [e, tc] at hpush' hseg' hemit'
    unfold rules.Tcp.send_fin
    simp only [hready, hf, bind_ok, ↓reduceIte, hi]
    split <;> rename_i heq <;> simp only [heq, ok.injEq] at hst <;> subst hst <;>
      simp [hpush', hseg', hemit']
  · rw [← hsegv]; exact m2

#print axioms finReady_holds
#print axioms send_fin_mid

end TcpEngineRefines
