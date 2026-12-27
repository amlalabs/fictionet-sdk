import TcpLayer.Inv.TopInv.RowDefs.EcnEcho
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits

/-! # What waits for the window over entries that do not touch it

What waits is read from the segments of the log, the SENDs and the CLOSE. Any other entry (a timer, a
report, a setting, an ICMP message, a refused call) leaves it as it was, so a row keeps `WindowWaits` over
such entries by `WindowWaits.quiet`. -/

open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {M : Type}

/-- The entry is no segment, no SEND of any text and no CLOSE. -/
def WaitQuiet : Entry M → Prop
  | .sent .. | .received .. | .wire (.sent _) | .wire (.received _) | .user _ .close => False
  | .user _ (.send text ..) => text = []
  | _ => True

/-- The entry is no segment. -/
def NoSegment : Entry M → Prop
  | .sent .. | .received .. | .wire (.sent _) | .wire (.received _) => False
  | _ => True

theorem WaitQuiet.noSegment {e : Entry M} (quiet : WaitQuiet e) : NoSegment e := by
  unfold WaitQuiet at quiet
  split at quiet <;> first | exact quiet.elim | trivial | (unfold NoSegment; split <;> simp_all)

/-- The two logs agree in all that `DataWaits`, `RestedWith` and `TextWaits` read. -/
structure SameWait (a : Agreed) (log grown : List (Entry M)) : Prop where
  stands : established a (proj grown) = established a (proj log)
  snd : sndState a (proj grown) = sndState a (proj log)
  text : queued a grown = queued a log
  close : grown.any Entry.closeCall = log.any Entry.closeCall
  fin : ourFinSeq (proj grown) = ourFinSeq (proj log)

theorem SameWait.waitsClosed {a : Agreed} {log grown : List (Entry M)} (same : SameWait a log grown) :
    WaitsClosed a grown ↔ WaitsClosed a log := by
  unfold WaitsClosed DataWaits zeroWindowRegime adoptedZero effectiveWindow
  rw [same.stands, same.snd, same.text, same.close, same.fin]

theorem SameWait.textWaits {a : Agreed} {log grown : List (Entry M)} (same : SameWait a log grown) :
    TextWaits a grown ↔ TextWaits a log := by
  unfold TextWaits DataWaits zeroWindowRegime adoptedZero effectiveWindow
  rw [same.stands, same.snd, same.text, same.close, same.fin]

/-- The entry's event, if it has one, is no segment. -/
private theorem no_segment {e : Entry M} (quiet : NoSegment e) {ev : Event} (event : e.event? = some ev) :
    ev.tx? = none ∧ ev.rx? = none := by
  unfold Entry.event? at event
  split at event <;> cases event <;> try first | exact quiet.elim | exact ⟨rfl, rfl⟩
  cases ev <;> first | exact quiet.elim | exact ⟨rfl, rfl⟩

private theorem segments_snoc (a : Agreed) (log : List (Entry M)) {e : Entry M} (none_ : NoSegment e) :
    txs (proj (log ++ [e])) = txs (proj log) ∧ rxs (proj (log ++ [e])) = rxs (proj log) ∧
      sndState a (proj (log ++ [e])) = sndState a (proj log) := by
  unfold proj
  rw [List.filterMap_append]
  cases event : e.event? with
  | none => simp [event]
  | some ev =>
    obtain ⟨no_tx, no_rx⟩ := no_segment none_ event
    refine ⟨by simp [txs, event, no_tx], by simp [rxs, event, no_rx], ?_⟩
    simp only [List.filterMap_cons, event, List.filterMap_nil]
    unfold sndState
    rw [Progress.withPrefix_append, List.foldl_append]
    cases ev with
    | sent => cases no_tx
    | received => cases no_rx
    | _ => rfl

/-- Only a segment starts or ends a rest, and closes or opens the window. -/
theorem RestedWith.of_append {shut : Bool} {a : Agreed} {log es : List (Entry M)} (rested : RestedWith shut a (log ++ es))
    (none_ : ∀ e ∈ es, NoSegment e) : RestedWith shut a log := by
  induction es using List.reverseRecOn with
  | nil => rwa [List.append_nil] at rested
  | append_singleton before e ih =>
    refine ih ?_ fun e inside => none_ e (List.mem_append_left _ inside)
    have read := segments_snoc a (log ++ before) (none_ e (List.mem_append_right _ List.mem_cons_self))
    rw [← List.append_assoc] at rested
    unfold RestedWith Rested established peerSyn zeroWindowRegime adoptedZero effectiveWindow at rested ⊢
    rwa [read.2.1, read.2.2] at rested

theorem Rested.of_append {a : Agreed} {log es : List (Entry M)} (rested : Rested a (log ++ es))
    (none_ : ∀ e ∈ es, NoSegment e) : Rested a log :=
  (RestedWith.of_append ⟨rested, rfl⟩ none_).1

private theorem sameWait_snoc (a : Agreed) (log : List (Entry M)) {e : Entry M} (quiet : WaitQuiet e) :
    SameWait a log (log ++ [e]) := by
  have read := segments_snoc a log quiet.noSegment
  have no_sent : ∀ s m, e ≠ .sent s m := by rintro s m rfl; exact quiet
  refine ⟨by unfold established peerSyn; rw [read.2.1, read.2.2], read.2.2, ?_, ?_, by unfold ourFinSeq; rw [read.1]⟩
  · have sent : sentNew a (log ++ [e]) = sentNew a log := by
      rw [TcpProtoSpec.SendStream.sentNew_snoc]
      cases e <;> first | rfl | exact absurd rfl (no_sent _ _)
    have given : sendStream (log ++ [e]) = sendStream log := by
      unfold sendStream
      rw [List.filterMap_append, List.flatten_append]
      cases e with
      | user t c =>
        cases c with
        | send text => simp [show text = [] from quiet]
        | close => exact quiet.elim
        | _ => simp
      | _ => simp
    unfold queued written
    rw [sent, given]
  · rw [List.any_append]
    cases e with
    | user t c => cases c <;> first | exact quiet.elim | simp [Entry.closeCall]
    | _ => simp [Entry.closeCall]

theorem SameWait.rested {a : Agreed} {log grown : List (Entry M)} (same : SameWait a log grown) :
    Rested a grown ↔ Rested a log := by
  unfold Rested
  rw [same.stands, same.snd]

theorem SameWait.restedWith {shut : Bool} {a : Agreed} {log grown : List (Entry M)} (same : SameWait a log grown) :
    RestedWith shut a grown ↔ RestedWith shut a log := by
  unfold RestedWith zeroWindowRegime adoptedZero effectiveWindow
  rw [same.rested, same.snd]

theorem SameWait.of_quiet (a : Agreed) (log : List (Entry M)) {es : List (Entry M)} (quiet : ∀ e ∈ es, WaitQuiet e) :
    SameWait a log (log ++ es) := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | append_singleton before e ih =>
    have first := ih fun e inside => quiet e (List.mem_append_left _ inside)
    have last := sameWait_snoc a (log ++ before) (quiet e (List.mem_append_right _ List.mem_cons_self))
    rw [← List.append_assoc]
    exact ⟨last.stands.trans first.stands, last.snd.trans first.snd, last.text.trans first.text,
      last.close.trans first.close, last.fin.trans first.fin⟩

/-- The row keeps the clause over entries that leave what waits as it was. None is dated before `una_since`. -/
theorem WindowWaits.quiet {row : conn.Conn Bf Rn} {a : Agreed} {log es : List (Entry M)}
    (kept : WindowWaits row a log) (quiet : ∀ e ∈ es, WaitQuiet e)
    (dated : ∀ e ∈ es, row.retrans.una_since.val ≤ e.time) : WindowWaits row a (log ++ es) :=
  kept.append (fun live _ _ _ => ⟨live, le_rfl⟩) (fun live rested => kept.counted live ((SameWait.of_quiet a log quiet).rested.mp rested))
    (fun waits => kept.closed ((SameWait.of_quiet a log quiet).waitsClosed.mp waits))
    (fun _ _ _ => id) (fun _ _ e at_ _ => dated e (List.mem_of_getElem? at_))
    (fun _ _ _ at_ _ => (quiet _ (List.mem_of_getElem? at_)).elim)
    (fun live rested => kept.retried live ((SameWait.of_quiet a log quiet).rested.mp rested))
    (fun live waits => kept.put_off live ((SameWait.of_quiet a log quiet).textWaits.mp waits))
    fun live rested none_ => (kept.timed live ((SameWait.of_quiet a log quiet).restedWith.mp rested) none_).of_frame
      (· ∘ (SameWait.of_quiet a log quiet).textWaits.mp) id

/-- A step without a segment that leaves the row owing a segment, as a SEND, a CLOSE or a timer does, takes the
clause with it. A hold stays, or it is over. -/
theorem WindowWaits.owing {before after : conn.Conn Bf Rn} {a : Agreed} {log es : List (Entry M)}
    (kept : WindowWaits before a log) (owes : after.owes = true)
    (segments : ∀ e ∈ es, NoSegment e) (dated : ∀ e ∈ es, before.retrans.una_since.val ≤ e.time)
    (now : before.now.val ≤ after.now.val := by exact le_rfl)
    (una_since : after.retrans.una_since = before.retrans.una_since := by rfl)
    (held : PersistHeld before → PersistHeld after ∨ after.timers.persist.val ≤ after.now.val := by exact .inl)
    (persist : after.timers.persist = before.timers.persist := by rfl)
    (first : after.retrans.first_handoff = before.retrans.first_handoff := by rfl)
    (retry : after.retrans.retry_since = before.retrans.retry_since := by rfl)
    (counted : after.send_cold.ts_bytes_at = before.send_cold.ts_bytes_at := by rfl)
    (over : before.state = .TimeWait → after.state = .TimeWait := by exact id) : WindowWaits after a (log ++ es) :=
  have retried (live : after.state ≠ .TimeWait) (rested : Rested a (log ++ es)) (put : after.retrans.first_handoff = .Deferred) :
      after.retrans.retry_since.val ≤ after.now.val := by
    rw [retry]
    exact (kept.retried (live ∘ over) (rested.of_append segments) (first.symm.trans put)).trans now
  have from_ {since : Nat} (waits : TextWaitsFrom before since) : TextWaitsFrom after since := by
    rcases waits with due | still | put_off
    · exact .inl (persist ▸ due.trans (max_le_max_right _ now))
    · exact (held still).elim (.inr ∘ .inl) fun over => .inl (over.trans (le_max_left _ _))
    · exact .inr (.inr (by rw [first, retry]; exact ⟨put_off.1, put_off.2.1, .inl (.inl owes)⟩))
  kept.append (fun live _ _ _ => ⟨live ∘ over, by rw [una_since]⟩)
    (fun live rested => by rw [counted, una_since]; exact kept.counted (live ∘ over) (rested.of_append segments)) (fun _ => .inl (.inl owes))
    (fun _ _ _ => from_)
    (fun _ _ e at_ _ => una_since ▸ dated e (List.mem_of_getElem? at_))
    (fun _ _ _ at_ _ => (segments _ (List.mem_of_getElem? at_)).elim) retried
    (fun live waits put => .of_ready (.inl owes) put (retried live ⟨waits.1.1, waits.1.2.1⟩ put))
    fun live rested none_ => (kept.timed (live ∘ over) (rested.of_append segments) (first.symm.trans none_)).of_frame
      (fun _ _ => owes) (fun waits => (from_ waits).later now) persist

end TcpLayerTopInv
