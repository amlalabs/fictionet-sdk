import RfcFormTcpTimerFront
import TcpLayer.Lemmas.Late.SameView

/-! # Before the first segment of a connection the sender has nothing

The entries before what two readings of a record count alike show the sender what the empty log shows
(`front_view`): none of the rules of RFC 6298, RFC 5681 and RFC 6675 lets them hold a sample, a loss or a
congestion window. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerEcnEcho TcpLayerRtoWhole TcpLayerTimerStart

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a a₁ a₂ a₃ : Agreed}

theorem SameView.symm {t₁ t₂ : List (Entry Message)} (h : SameView a₁ a₂ t₁ t₂) : SameView a₂ a₁ t₂ t₁ :=
  ⟨h.origin.symm, fun p => (h.rto p).symm, fun p => (h.whole p).symm, h.cong.symm, h.dups.symm, h.recover.symm,
    h.reno.symm, h.sent.symm, fun t y => (h.loss t y).symm, h.record.symm, h.recovering.symm, h.signal.symm,
    h.deflates.symm, fun acc => (h.cause acc).symm, h.reduced.symm,
    fun sent acked => (h.echoes sent acked).symm, fun y => (h.stall y).symm, fun y => (h.probes y).symm,
    fun y => (h.timeouts y).symm,
    h.asked.symm, h.waits.symm, h.unanswered.symm, h.answer.symm⟩

theorem SameView.trans {t₁ t₂ t₃ : List (Entry Message)} (h : SameView a₁ a₂ t₁ t₂) (g : SameView a₂ a₃ t₂ t₃) :
    SameView a₁ a₃ t₁ t₃ :=
  ⟨h.origin.trans g.origin, fun p => (h.rto p).trans (g.rto p), fun p => (h.whole p).trans (g.whole p),
    h.cong.trans g.cong, h.dups.trans g.dups, h.recover.trans g.recover, h.reno.trans g.reno, h.sent.trans g.sent,
    fun t y => (h.loss t y).trans (g.loss t y), h.record.trans g.record, h.recovering.trans g.recovering,
    h.signal.trans g.signal, h.deflates.trans g.deflates, fun acc => (h.cause acc).trans (g.cause acc),
    h.reduced.trans g.reduced, fun sent acked => (h.echoes sent acked).trans (g.echoes sent acked),
    fun y => (h.stall y).trans (g.stall y), fun y => (h.probes y).trans (g.probes y),
    fun y => (h.timeouts y).trans (g.timeouts y), h.asked.trans g.asked, h.waits.trans g.waits,
    h.unanswered.trans g.unanswered, h.answer.trans g.answer⟩

/-- Nothing is sent: no protocol event, or the first segment of the peer. -/
def Unsent (p : List Event) : Prop := p = [] ∨ ∃ y, p = [.received y]

namespace Unsent

variable {p : List Event}

theorem state (h : Unsent p) : sndState a p = sndState a [] := by
  rcases h with rfl | ⟨y, rfl⟩
  · rfl
  · simp [sndState, withPrefix, withPrefixAux, sndStep, SndState.init]

theorem next (h : Unsent p) (x : Rx) : sndState a (p ++ [.received x]) = sndState a [] := by
  rw [ZeroWindow.sndState_append, h.state]
  simp [sndState, withPrefix, withPrefixAux, sndStep, SndState.init]

theorem new (h : Unsent p) (x : Rx) : acksNew a p x = false := by
  unfold acksNew
  rw [h.next, h.state]
  rfl

theorem dup (h : Unsent p) (x : Rx) : isDuplicateAck a p x = false := by
  unfold isDuplicateAck
  rw [h.state]
  simp [sndState, withPrefix, withPrefixAux, SndState.init]

theorem established (h : Unsent p) : established a p = false := by
  unfold TcpProtoSpec.established
  rw [h.state]
  simp [sndState, withPrefix, withPrefixAux, SndState.init]

theorem outstanding (h : Unsent p) : earliestOutstanding a p = none := by
  unfold earliestOutstanding
  rw [h.state]
  simp [sndState, withPrefix, withPrefixAux, SndState.init]

theorem out (h : Unsent p) (y : UInt32) : TcpProtoSpec.outstanding (sndState a p) y = false := by
  rw [h.state]; rfl

theorem zero (h : Unsent p) : zeroWindowRegime a p = false := by
  unfold zeroWindowRegime
  rw [h.state]
  simp [sndState, withPrefix, withPrefixAux, SndState.init]

theorem marks (h : Unsent p) : ecnMayMark p = false := by
  rcases h with rfl | ⟨y, rfl⟩ <;> simp [ecnMayMark, txs, Event.tx?]

/-- No CLOSE is called: one that is stands among the events. -/
theorem unasked {t : List (Entry Message)} (h : Unsent (proj t)) : t.any Entry.closeCall = false := by
  refine List.any_eq_false.mpr fun e inside asked => ?_
  obtain ⟨at_, rfl⟩ : ∃ at_, e = .user at_ .close := by
    unfold Entry.closeCall at asked
    split at asked
    · exact ⟨_, rfl⟩
    · cases asked
  have there : Event.closeRequested at_ ∈ proj t := List.mem_filterMap.mpr ⟨_, inside, rfl⟩
  rcases h with none_ | ⟨y, one⟩
  · rw [none_] at there; cases there
  · rw [one] at there; cases List.mem_singleton.mp there

/-- Behind no window anything waits. -/
theorem noWait {t : List (Entry Message)} (h : Unsent (proj t)) : windowWaits a t = false := by
  simp [windowWaits, h.zero]

end Unsent

/-- What the rules leave in the log before anything is sent. -/
def Silent : Entry Message → Prop
  | .sent .. | .rtt .. | .timerExpired _ | .lowerDeferred .. | .lossDetected .. | .congestion ..
  | .idleRestart .. => False
  | _ => True

/-- One more silent entry changes nothing the sender reads. -/
theorem SameView.silent {t : List (Entry Message)} {e : Entry Message} (h : SameView a a₂ t [])
    (before : Unsent (proj t)) (after : Unsent (proj (t ++ [e]))) (silent : Silent e) :
    SameView a a₂ (t ++ [e]) [] := by
  have cong : congestionNow (t ++ [e]) = none := by
    have : congestionNow t = none := h.cong
    unfold congestionNow at this ⊢
    rw [List.reverse_append, List.filterMap_append, List.head?_append, this]
    cases e <;> first | rfl | exact silent.elim
  have origin : deferredRtoOrigin a (t ++ [e]) = none := by
    have : deferredRtoOrigin a t = none := h.origin
    unfold deferredRtoOrigin at this ⊢
    rw [prefixes_append_singleton, List.foldl_append, this, List.foldl_cons, List.foldl_nil]
    cases e with
    | wire w => cases w <;> rfl
    | received x m =>
      dsimp only
      rw [before.outstanding]
      simp
    | _ => first | rfl | exact silent.elim
  have state (p : RtoProfile) : rtoAfter p a (t ++ [e]) = rtoAfter p a t := by
    have first : rtoAfter p a t = rtoAfter p a₂ [] := h.rto p
    rw [rtoAfter_snoc, first]
    unfold rtoStep
    dsimp only
    rw [after.established, Bool.and_false, Bool.false_and]
    cases e <;> first | rfl | exact silent.elim
  have reno : newRenoRecoveryEnd a (t ++ [e]) = none := by
    have : newRenoRecoveryEnd a t = none := h.reno
    unfold newRenoRecoveryEnd at this ⊢
    rw [prefixes_append_singleton, List.foldl_append, this, List.foldl_cons, List.foldl_nil]
    cases e with
    | received x m => dsimp only; rw [before.new, before.dup]; simp
    | _ => first | rfl | exact silent.elim
  have recover : (lossEpisode a (t ++ [e])).1.map (·.recover) = none := by
    have : (lossEpisode a t).1.map (·.recover) = none := h.recover
    rw [recover_snoc, this]
    cases e <;> first | rfl | exact silent.elim
  have sent : sentNew a (t ++ [e]) = 0 := by
    have : sentNew a t = 0 := h.sent
    unfold sentNew at this ⊢
    rw [prefixes_append_singleton, List.map_append, List.sum_append, this]
    cases e <;> first | rfl | exact silent.elim
  have dups : dupAcks a (t ++ [e]) = 0 := by
    have : dupAcks a t = 0 := h.dups
    unfold dupAcks at this ⊢
    rw [prefixes_append_singleton, List.foldl_append, this, List.foldl_cons, List.foldl_nil]
    cases e with
    | received x m => dsimp only; rw [before.new, before.dup]; simp
    | _ => rfl
  have enters (x : Rx) : entersFastRecovery a t x = false := by
    unfold entersFastRecovery; rw [before.dup]; rfl
  have loss (u : Nat) (y : UInt32) : fastRetransmitLoss a (t ++ [e]) u y = false := by
    cases react : e.isReaction with
    | true => rw [loss_reaction react]; exact h.loss u y
    | false =>
      unfold fastRetransmitLoss
      rw [trigger_snoc react]
      cases e <;> simp only [List.take_left, enters, Bool.false_and]
  have record : fastRetransmitRecord a (t ++ [e]) = false := by
    cases react : e.isReaction with
    | true => rw [fastRetransmitRecord_snoc_reaction _ _ _ react]; exact h.record
    | false =>
      unfold fastRetransmitRecord
      rw [trigger_snoc react]
      cases e <;> first | exact silent.elim | simp only [List.take_left, enters]
  have recovering : inRecovery a (t ++ [e]) = false := by
    have : inRecovery a t = false := h.recovering
    unfold inRecovery at this ⊢
    rw [prefixes_append_singleton, List.foldl_append, this, List.foldl_cons, List.foldl_nil]
    cases e with
    | received x m => dsimp only; rw [before.new]; rfl
    | _ => first | rfl | exact silent.elim
  have signal : congestionSignal a (t ++ [e]) = false := by
    cases react : e.isReaction with
    | true => rw [signal_reaction react]; exact h.signal
    | false =>
      unfold congestionSignal
      rw [trigger_snoc react]
      cases e <;> first | exact silent.elim | simp [enters, before.marks]
  have noEpisode : (lossEpisode a t).1.isSome = false := by
    simpa using congrArg Option.isSome (show (lossEpisode a t).1.map (·.recover) = none from h.recover)
  have deflates : isRecoveryDeflation a (t ++ [e]) = false := by
    cases react : e.isReaction with
    | true => rw [deflates_reaction react, show isRecoveryDeflation a t = false from h.deflates, Bool.and_false]
    | false =>
      unfold isRecoveryDeflation
      rw [trigger_snoc react]
      cases e <;> simp [show inRecovery a t = false from h.recovering, noEpisode]
  have cause (acc : Option Nat) : freshCause a (t ++ [e]) acc = false := by
    cases react : e.isReaction with
    | true => rw [cause_reaction react]; exact h.cause acc
    | false =>
      unfold freshCause
      rw [trigger_snoc react]
      cases e <;> first | exact silent.elim | simp [before.marks]
  have reduced : lastReductionOffset a (t ++ [e]) = none := by
    have : lastReductionOffset a t = none := h.reduced
    rw [reduction_snoc, this, show congestionSignal a t = false from h.signal]
    cases e with
    | wire w => cases w <;> rfl
    | _ => first | rfl | exact silent.elim
  have stall (y : UInt32) : stalledSince a (t ++ [e]) y = none := by
    have : stalledSince a t y = none := h.stall y
    unfold stalledSince at this ⊢
    rw [prefixes_append_singleton, List.foldl_append, this, List.foldl_cons, List.foldl_nil]
    cases e <;> first | exact silent.elim | simp [after.out]
  have probes (y : UInt32) : probeTransmissions a (t ++ [e]) y = (0, none) := by
    have : probeTransmissions a t y = (0, none) := h.probes y
    unfold probeTransmissions at this ⊢
    rw [prefixes_append_singleton, List.foldl_append, this, List.foldl_cons, List.foldl_nil]
    cases e <;> first | exact silent.elim | simp [after.out]
  have timeouts (y : UInt32) : retransmissionTimeouts a (t ++ [e]) y = 0 := by
    have position : earliestRtoPosition a (t ++ [e]) = none := by
      unfold earliestRtoPosition
      rw [after.outstanding, origin]; rfl
    unfold retransmissionTimeouts
    rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [position]
  have unanswered : windowProbes a (t ++ [e]) = (0, 0, none) := by
    have : windowProbes a t = (0, 0, none) := h.unanswered
    unfold windowProbes at this ⊢
    rw [prefixes_append_singleton, List.foldl_append, this]
    cases e <;> first | exact silent.elim | simp
  have answer : windowProbesAnswer a (t ++ [e]) = none := by
    have : windowProbesAnswer a t = none := h.answer
    unfold windowProbesAnswer at this ⊢
    rw [prefixes_append_singleton, List.foldl_append, this]
    cases e <;> first | exact silent.elim | simp
  exact {
    unanswered, answer
    asked := after.unasked
    waits := after.noWait.trans (Unsent.noWait (.inl rfl)).symm
    stall, probes, timeouts, origin, cong, dups, recover, reno, sent, loss, record, recovering, signal, deflates,
    cause, reduced
    echoes := fun sent acked => echoesBelow_snoc.trans ((and_iff_left fun _ _ _ echo =>
      absurd (before.marks.symm.trans echo.2.2.1) Bool.false_ne_true).trans (h.echoes sent acked))
    rto := fun p => (state p).trans (h.rto p)
    whole := fun p => by
      rw [wholeRto_snoc, state]
      have := h.whole p
      cases e <;> first | exact silent.elim | simpa using this }

theorem folds_nil {α β : Type} (f g : α → List (Entry Message) × Entry Message → α) (x : α) (read : α → β) :
    read ((prefixes []).foldl f x) = read ((prefixes []).foldl g x) := rfl

/-- Both empty logs show the same. -/
theorem SameView.start : SameView (Message := Message) a₁ a₂ [] [] where
  origin := folds_nil _ _ _ id
  rto _ := folds_nil _ _ _ id
  whole _ := folds_nil _ _ _ id
  cong := rfl
  dups := folds_nil _ _ _ id
  recover := folds_nil _ _ _ fun x : Option LossEpisode × Option PrevLossWindow => x.1.map (·.recover)
  reno := folds_nil _ _ _ id
  sent := by simp [sentNew, prefixes, prefixesAux]
  loss _ _ := by unfold fastRetransmitLoss; rfl
  record := by unfold fastRetransmitRecord; rfl
  recovering := folds_nil _ _ _ id
  signal := by unfold congestionSignal; rfl
  deflates := by unfold isRecoveryDeflation; rfl
  cause _ := by unfold freshCause; rfl
  reduced := folds_nil _ _ _ id
  stall _ := folds_nil _ _ _ id
  probes _ := folds_nil _ _ _ id
  timeouts _ := folds_nil _ _ _ id
  asked := rfl
  waits := (Unsent.noWait (.inl rfl)).trans (Unsent.noWait (.inl rfl)).symm
  unanswered := folds_nil _ _ _ id
  answer := folds_nil _ _ _ id
  echoes _ _ := ⟨(fun _ _ _ _ at_ => nomatch at_), (fun _ _ _ _ at_ => nomatch at_)⟩

/-- Before anything is sent the rules let the log have no sample, no loss and no congestion window. -/
theorem silent_of_rules {before rest : List (Entry Message)} {e : Entry Message} {lcfg : LocalConfig}
    {profile : RtoProfile} {net : Network}
    (samples : RttSamplesOk a (before ++ e :: rest)) (losses : LossDetectedOk a (before ++ e :: rest))
    (windows : CongestionRecordsOk lcfg profile net a (before ++ e :: rest))
    (view : congestionNow before = none) (unsent : ∀ n, Unsent (proj (before.take n)))
    (after : Unsent (proj (before ++ [e]))) (timer : Uniq.ofTimer (.entry e) = false) : Silent e := by
  have start : Unsent (proj before) := by simpa using unsent before.length
  have here : (before, e) ∈ prefixes (before ++ e :: rest) := Uniq.mem_prefixes_split before e rest
  cases e with
  | sent x m =>
    rw [SendStream.proj_append] at after
    rcases after with h | ⟨y, h⟩
    · cases (List.append_eq_nil_iff.mp h).2
    · rcases List.append_eq_singleton_iff.mp h with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h
  | rtt t r =>
    obtain ⟨j, x, m, less, -, -, new, -⟩ := samples before.length t r (by simp)
    rw [List.take_append_of_le_length (Nat.le_of_lt less), (unsent j).new] at new
    cases new
  | timerExpired | lowerDeferred => cases timer
  | lossDetected t y =>
    have out := (losses _ here).1
    rw [start.state] at out
    simp [outstanding, sndState, withPrefix, withPrefixAux, SndState.init] at out
  | congestion t c =>
    have step := (windows.1 _ here).1
    dsimp only at step
    rw [view] at step
    exact absurd (start.established.symm.trans step.1) nofun
  | idleRestart t c =>
    obtain ⟨pc, now, -⟩ := windows.1 _ here
    exact nomatch view.symm.trans now
  | _ => trivial

theorem Unsent.of_front {front : List (Entry Message)} (is_ : Uniq.Front front) (n : Nat) : Unsent (proj (front.take n)) := by
  have := is_.first
  rw [← List.take_append_drop n front, SendStream.proj_append] at this
  rcases this with none_ | ⟨y, -, one⟩
  · exact .inl (List.append_eq_nil_iff.mp none_).1
  · rcases List.append_eq_singleton_iff.mp one with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr ⟨y, h⟩

/-- The entries of a front show the sender what the empty log shows. -/
theorem front_view {front rest : List (Entry Message)} {lcfg : LocalConfig} {profile : RtoProfile} {net : Network}
    (samples : RttSamplesOk a (front ++ rest)) (losses : LossDetectedOk a (front ++ rest))
    (windows : CongestionRecordsOk lcfg profile net a (front ++ rest)) (is_ : Uniq.Front front) :
    SameView a a₂ front [] := by
  have unsent := Unsent.of_front is_
  suffices along : ∀ n, SameView a a₂ (front.take n) [] by simpa using along front.length
  intro n
  induction n with
  | zero => exact .start
  | succ n ih =>
    by_cases inside : n < front.length
    case neg => rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (Nat.not_lt.mp inside)]
    have more : front.take (n + 1) = front.take n ++ [front[n]] := (List.take_concat_get' _ _ inside).symm
    have split : front ++ rest = front.take n ++ front[n] :: (front.drop (n + 1) ++ rest) := by
      rw [← List.cons_append, ← List.append_assoc, ← List.drop_eq_getElem_cons inside, List.take_append_drop]
    rw [split] at samples losses windows
    rw [more]
    have after := unsent (n + 1)
    rw [more] at after
    exact ih.silent (unsent n) after (silent_of_rules samples losses windows ih.cong
      (fun k => by rw [List.take_take]; exact unsent _) after (is_.no_timer _ (List.getElem_mem inside)))

end TcpLayerLate
