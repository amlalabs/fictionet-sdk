import RfcFormTcpUniqProtoRel
import TcpLayer.Inv.TopInv.RowDefs.TimerStart

/-! # Two logs that show the sender the same

`SameView` says that two logs give the same values to everything RFC 6298, RFC 5681, RFC 6582 and
RFC 3168 read when they start the retransmission timer (the timeout, what waits, the congestion records,
and the reduction in force), and to what the user timeout counts. `SameProto` says the same of the segments
alone. One more entry in both logs keeps `SameView` (`SameView.snoc`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerEcnEcho TcpLayerRtoWhole TcpLayerTimerStart

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type}

/-! ## The segments -/

structure SameProto (a₁ a₂ : Agreed) (p₁ p₂ : List Event) : Prop where
  core : Uniq.SndCoreEq (sndState a₁ p₁) (sndState a₂ p₂)
  octets : ∀ s, newOctets a₁ p₁ s = newOctets a₂ p₂ s
  acked : ackedStreamOffset a₁ p₁ = ackedStreamOffset a₂ p₂
  marks : ecnMayMark p₁ = ecnMayMark p₂
  sacks : sackAgreed p₁ = sackAgreed p₂
  peer : (peerSyn p₁).isSome = (peerSyn p₂).isSome
  dup : ∀ x, isDuplicateAck a₁ p₁ x = isDuplicateAck a₂ p₂ x
  repeats : ∀ s, repeatsOutstandingSynAck a₁ p₁ s = repeatsOutstandingSynAck a₂ p₂ s
  zero : zeroWindowRegime a₁ p₁ = zeroWindowRegime a₂ p₂
  adopted : adoptedZero a₁ p₁ = adoptedZero a₂ p₂
  answered : probesAnswered a₁ p₁ = probesAnswered a₂ p₂
  half : relistens a₁ p₁ = relistens a₂ p₂
  fin : ourFinSeq p₁ = ourFinSeq p₂

namespace SameProto

variable {a₁ a₂ : Agreed} {p₁ p₂ : List Event}

theorem outstanding (h : SameProto a₁ a₂ p₁ p₂) : earliestOutstanding a₁ p₁ = earliestOutstanding a₂ p₂ := by
  obtain ⟨iss, una, nxt, -⟩ := h.core
  unfold earliestOutstanding
  dsimp only
  rw [iss, una, nxt]

theorem established (h : SameProto a₁ a₂ p₁ p₂) : established a₁ p₁ = established a₂ p₂ := by
  unfold TcpProtoSpec.established
  rw [h.peer, h.core.2.2.2]

theorem waits (h : SameProto a₁ a₂ p₁ p₂) : awaitingSynAck a₁ p₁ = awaitingSynAck a₂ p₂ := by
  unfold awaitingSynAck
  rw [h.core.1, h.core.2.2.2]

theorem stream (h : SameProto a₁ a₂ p₁ p₂) (s : Segment) : streamSend a₁ p₁ s = streamSend a₂ p₂ s := by
  obtain ⟨-, una, nxt, acked⟩ := h.core
  unfold streamSend keepAliveForm
  rw [una, nxt, acked]

theorem after (h : SameProto a₁ a₂ p₁ p₂) (e : Event) :
    Uniq.SndCoreEq (sndState a₁ (p₁ ++ [e])) (sndState a₂ (p₂ ++ [e])) := by
  rw [ZeroWindow.sndState_append, ZeroWindow.sndState_append]
  exact Uniq.sndStep_core_eq a₁ a₂ h.core p₁ p₂ e

theorem out (h : SameProto a₁ a₂ p₁ p₂) (y : UInt32) :
    TcpProtoSpec.outstanding (sndState a₁ p₁) y = TcpProtoSpec.outstanding (sndState a₂ p₂) y := by
  unfold TcpProtoSpec.outstanding
  rw [h.core.1, h.core.2.1, h.core.2.2.1]

theorem new (h : SameProto a₁ a₂ p₁ p₂) (x : Rx) : acksNew a₁ p₁ x = acksNew a₂ p₂ x := by
  unfold acksNew
  rw [h.core.2.1, (h.after _).2.1]

end SameProto

/-! ## The log -/

/-- A record of the congestion window at or below one segment answers a fresh echo or a timeout, given
the reduction before it (the rule in `lastReductionOffset`). -/
def freshCause (a : Agreed) (tr : List (Entry Message)) (acc : Option Nat) : Bool :=
  match lastTrigger tr with
  | some (j, .received x _) =>
    x.d.action == .process && x.seg.header.flags.ece && ecnMayMark (proj (tr.take j)) &&
      (match acc with
       | some off => !(decide (ackedStreamOffset a (proj (tr.take j)) < off ∨ sentNew a (tr.take j) ≤ off))
       | none => true)
  | some (_, .timerExpired _) => true
  | _ => false

/-- Before each ECN-Echo at one segment less than `sent` octets went, and at most `acked`. -/
def EchoesBelow (a : Agreed) (tr : List (Entry Message)) (sent acked : Nat) : Prop :=
  ∀ j y m, tr[j]? = some (.received y m) → EchoAtOne a (tr.take j) y →
    sentNew a (tr.take j) < sent ∧ sentNew a (tr.take j) ≤ acked

theorem echoesBelow_snoc {a : Agreed} {tr : List (Entry Message)} {e : Entry Message} {sent acked : Nat} :
    EchoesBelow a (tr ++ [e]) sent acked ↔ EchoesBelow a tr sent acked ∧
      ∀ y m, e = .received y m → EchoAtOne a tr y → sentNew a tr < sent ∧ sentNew a tr ≤ acked := by
  constructor
  · refine fun below => ⟨fun j y m at_ => ?_, fun y m is_ => ?_⟩
    · have inside := (List.getElem?_eq_some_iff.mp at_).1
      have := below j y m (by rwa [List.getElem?_append_left inside])
      rwa [List.take_append_of_le_length inside.le] at this
    · have := below tr.length y m (by simp [is_])
      rwa [List.take_left] at this
  · rintro ⟨below, last⟩ j y m at_
    rcases Nat.lt_trichotomy j tr.length with inside | rfl | past
    · rw [List.getElem?_append_left inside] at at_
      rw [List.take_append_of_le_length inside.le]
      exact below j y m at_
    · rw [List.take_left]
      exact last y m (by simpa using at_)
    · rw [List.getElem?_eq_none (by simpa using past)] at at_
      cases at_

structure SameView (a₁ a₂ : Agreed) (t₁ t₂ : List (Entry Message)) : Prop where
  origin : deferredRtoOrigin a₁ t₁ = deferredRtoOrigin a₂ t₂
  rto : ∀ p, rtoAfter p a₁ t₁ = rtoAfter p a₂ t₂
  whole : ∀ p, wholeRto p a₁ t₁ = wholeRto p a₂ t₂
  cong : congestionNow t₁ = congestionNow t₂
  dups : dupAcks a₁ t₁ = dupAcks a₂ t₂
  recover : (lossEpisode a₁ t₁).1.map (·.recover) = (lossEpisode a₂ t₂).1.map (·.recover)
  reno : newRenoRecoveryEnd a₁ t₁ = newRenoRecoveryEnd a₂ t₂
  sent : sentNew a₁ t₁ = sentNew a₂ t₂
  loss : ∀ t y, fastRetransmitLoss a₁ t₁ t y = fastRetransmitLoss a₂ t₂ t y
  record : fastRetransmitRecord a₁ t₁ = fastRetransmitRecord a₂ t₂
  recovering : inRecovery a₁ t₁ = inRecovery a₂ t₂
  signal : congestionSignal a₁ t₁ = congestionSignal a₂ t₂
  deflates : isRecoveryDeflation a₁ t₁ = isRecoveryDeflation a₂ t₂
  cause : ∀ acc, freshCause a₁ t₁ acc = freshCause a₂ t₂ acc
  reduced : lastReductionOffset a₁ t₁ = lastReductionOffset a₂ t₂
  echoes : ∀ sent acked, EchoesBelow a₁ t₁ sent acked ↔ EchoesBelow a₂ t₂ sent acked
  stall : ∀ y, stalledSince a₁ t₁ y = stalledSince a₂ t₂ y
  probes : ∀ y, probeTransmissions a₁ t₁ y = probeTransmissions a₂ t₂ y
  timeouts : ∀ y, retransmissionTimeouts a₁ t₁ y = retransmissionTimeouts a₂ t₂ y
  asked : t₁.any Entry.closeCall = t₂.any Entry.closeCall
  waits : windowWaits a₁ t₁ = windowWaits a₂ t₂
  unanswered : windowProbes a₁ t₁ = windowProbes a₂ t₂
  answer : windowProbesAnswer a₁ t₁ = windowProbesAnswer a₂ t₂

namespace SameView

variable {a₁ a₂ : Agreed} {t₁ t₂ : List (Entry Message)}

theorem episode (h : SameView a₁ a₂ t₁ t₂) :
    (lossEpisode a₁ t₁).1.isSome = (lossEpisode a₂ t₂).1.isSome := by
  simpa using congrArg Option.isSome h.recover

theorem noEpisode (h : SameView a₁ a₂ t₁ t₂) :
    (lossEpisode a₁ t₁).1.isNone = (lossEpisode a₂ t₂).1.isNone := by
  rw [← Option.not_isSome, ← Option.not_isSome, h.episode]

theorem enters (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) (x : Rx) :
    entersFastRecovery a₁ t₁ x = entersFastRecovery a₂ t₂ x := by
  unfold entersFastRecovery
  rw [q.dup, h.dups, h.noEpisode, h.reno]

theorem position (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) :
    earliestRtoPosition a₁ t₁ = earliestRtoPosition a₂ t₂ := by
  unfold earliestRtoPosition
  rw [q.outstanding, h.origin]

theorem reducedNow (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) :
    reducedThisWindow a₁ t₁ = reducedThisWindow a₂ t₂ := by
  unfold reducedThisWindow
  rw [h.reduced, q.acked, h.sent]

theorem echoAt (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) (x : Rx) :
    EchoAtOne a₁ t₁ x ↔ EchoAtOne a₂ t₂ x := by
  unfold EchoAtOne
  rw [q.marks, h.reducedNow q, h.cong]

theorem firstEcho (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) (x : Rx) :
    EchoAtOneSegment a₁ t₁ x ↔ EchoAtOneSegment a₂ t₂ x :=
  and_congr (h.echoAt q x) (by rw [← h.sent, ← q.acked]; exact h.echoes _ _)

theorem counts (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) (y : UInt32) :
    rtoCounts a₁ t₁ y = rtoCounts a₂ t₂ y := by
  unfold rtoCounts rtoStallSince ordinaryRtoStallSince rtoProbeSince
  rw [q.zero, q.answered, q.outstanding, h.origin, h.stall, h.probes]

theorem putOff (h : SameView a₁ a₂ t₁ t₂) : probePutOff a₁ t₁ = probePutOff a₂ t₂ := by
  rw [probePutOff, probePutOff, h.waits, h.origin]

/-- The user timeout runs out at the same time, when both logs set the same. -/
theorem userTimeout (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂))
    (set_ : userTimeoutNow t₁ = userTimeoutNow t₂) (t : Nat) :
    userTimeoutExpiredAt a₁ t₁ t = userTimeoutExpiredAt a₂ t₂ t := by
  unfold userTimeoutExpiredAt windowProbesAnswered
  rw [q.answered, set_, h.position q, q.half, h.waits, h.unanswered, h.answer]
  simp only [rtoStallSince, rtoProbeSince, ordinaryRtoStallSince, q.zero, h.timeouts, h.origin, h.stall, h.probes]

theorem probe (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) (s : Segment) :
    isWindowProbe a₁ t₁ s = isWindowProbe a₂ t₂ s := by
  obtain ⟨-, una, nxt, acked⟩ := q.core
  unfold isWindowProbe keepAliveForm
  rw [h.waits, una, nxt, acked]

/-- An entry starts a timer in both logs or in neither. -/
theorem starts (h : SameView a₁ a₂ t₁ t₂) (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) {y : UInt32}
    {e : Entry Message} (next : ∀ x m, e = .received x m →
      SameProto a₁ a₂ (proj t₁ ++ [.received x]) (proj t₂ ++ [.received x]))
    (is_ : startsTimer a₁ t₁ y e) : startsTimer a₂ t₂ y e := by
  cases e with
  | sent => exact is_
  | lowerDeferred => exact ⟨is_.1, (h.position q).symm.trans is_.2⟩
  | timerExpired =>
    unfold startsTimer at is_ ⊢
    rwa [← h.position q]
  | received x m =>
    refine is_.imp (fun new => (q.new x).symm.trans new) (Or.imp (h.firstEcho q x).mp ?_)
    unfold ClosesWindow
    rw [q.zero, (next x m rfl).zero, q.outstanding]
    exact id
  | _ => exact is_

end SameView

/-! ## One more entry -/

theorem trigger_snoc {tr : List (Entry Message)} {e : Entry Message} (first : e.isReaction = false) :
    lastTrigger (tr ++ [e]) = some (tr.length, e) := by
  simpa using lastTrigger_of_getLast (List.getLast?_concat (l := tr) (a := e)) first

theorem trigger_inside {tr : List (Entry Message)} {j : Nat} {e : Entry Message}
    (last : lastTrigger tr = some (j, e)) (es : List (Entry Message)) : (tr ++ es).take j = tr.take j :=
  List.take_append_of_le_length (Nat.le_of_lt (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? last)).1)

section reaction

variable {a : Agreed} {tr : List (Entry Message)} {e : Entry Message} (reaction : e.isReaction = true)
include reaction

theorem signal_reaction : congestionSignal a (tr ++ [e]) = congestionSignal a tr := by
  unfold congestionSignal
  rw [lastTrigger_snoc_reaction tr e reaction]
  cases last : lastTrigger tr with
  | none => rfl
  | some at_ => obtain ⟨j, f⟩ := at_; cases f <;> simp only [trigger_inside last]

theorem loss_reaction (t : Nat) (y : UInt32) : fastRetransmitLoss a (tr ++ [e]) t y = fastRetransmitLoss a tr t y :=
  fastRetransmitLoss_snoc_reaction a tr e t y reaction

theorem cause_reaction (acc : Option Nat) : freshCause a (tr ++ [e]) acc = freshCause a tr acc := by
  unfold freshCause
  rw [lastTrigger_snoc_reaction tr e reaction]
  cases last : lastTrigger tr with
  | none => rfl
  | some at_ => obtain ⟨j, f⟩ := at_; cases f <;> simp only [trigger_inside last]

theorem deflates_reaction :
    isRecoveryDeflation a (tr ++ [e]) = (!e.isCongestion && isRecoveryDeflation a tr) := by
  unfold isRecoveryDeflation
  rw [lastTrigger_snoc_reaction tr e reaction]
  cases last : lastTrigger tr with
  | none => simp
  | some at_ =>
    obtain ⟨j, f⟩ := at_
    have inside := (List.getElem?_eq_some_iff.mp (lastTrigger_getElem? last)).1
    cases f with
    | received x m =>
      simp only [trigger_inside last, List.drop_append_of_le_length (show j + 1 ≤ tr.length by omega),
        List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.not_or]
      cases e.isCongestion <;> simp
    | _ => simp

end reaction

theorem reduction_snoc (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    lastReductionOffset a (tr ++ [e]) = match e with
      | .sent x _ => if repeatsOutstandingSynAck a (proj tr) x.seg then some (sentNew a tr) else lastReductionOffset a tr
      | .wire (.cwndReduced _) => if congestionSignal a tr then some (sentNew a tr) else lastReductionOffset a tr
      | .timerExpired _ | .lossDetected _ _ => some (sentNew a tr)
      | .congestion _ c =>
        match congestionNow tr with
        | some pc =>
          if (decide (c.cwnd < pc.cwnd) && !isRecoveryDeflation a tr && congestionSignal a tr) ||
              (decide (c.cwnd ≤ c.smss) && freshCause a tr (lastReductionOffset a tr)) then some (sentNew a tr)
          else lastReductionOffset a tr
        | none => lastReductionOffset a tr
      | _ => lastReductionOffset a tr := by
  conv_lhs => unfold lastReductionOffset
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem recover_snoc (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    (lossEpisode a (tr ++ [e])).1.map (·.recover) = match e with
      | .lossDetected _ _ => ((lossEpisode a tr).1.map (·.recover)).or (some (sndState a (proj tr)).nxt)
      | .received x _ => ((lossEpisode a tr).1.map (·.recover)).filter fun r =>
          !(le32 r (sndState a (proj tr ++ [.received x])).una && acksNew a (proj tr) x)
      | .timerExpired _ => none
      | _ => (lossEpisode a tr).1.map (·.recover) := by
  have after (x : Rx) (m : RecvMore) :
      proj (tr ++ [.received x m]) = proj tr ++ [.received x] := by simp [proj, Entry.event?]
  unfold lossEpisode
  rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ _ (prefixes tr) = acc
  obtain ⟨episode, window⟩ := acc
  cases e with
  | received x m =>
    simp only [after]
    cases episode with
    | some d =>
      cases over : le32 d.recover (sndState a (proj tr ++ [.received x])).una && acksNew a (proj tr) x with
      | true =>
        rw [Option.map_some, Option.filter_some, over]
        dsimp only
        rw [ite_eq_left over]
        split <;> rfl
      | false => simp only [Option.map_some, Option.filter_some, over, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    | none =>
      cases window with
      | none => rfl
      | some w => dsimp only; split <;> rfl
  | sent x m =>
    cases episode with
    | some d => rfl
    | none =>
      cases window with
      | none => rfl
      | some w => dsimp only; split <;> [split <;> rfl; rfl]
  | lossDetected => cases episode <;> rfl
  | _ => rfl

/-- Both logs get the entry `e`, and have the same text. -/
theorem SameView.snoc {a₁ a₂ : Agreed} {t₁ t₂ : List (Entry Message)} (h : SameView a₁ a₂ t₁ t₂)
    (q : SameProto a₁ a₂ (proj t₁) (proj t₂)) (e : Entry Message)
    (q' : SameProto a₁ a₂ (proj (t₁ ++ [e])) (proj (t₂ ++ [e])))
    (text : sendStream (t₁ ++ [e]) = sendStream (t₂ ++ [e])) :
    SameView a₁ a₂ (t₁ ++ [e]) (t₂ ++ [e]) := by
  have cong : congestionNow (t₁ ++ [e]) = congestionNow (t₂ ++ [e]) := by
    have := h.cong
    unfold congestionNow at this ⊢
    rw [List.reverse_append, List.reverse_append, List.filterMap_append, List.filterMap_append,
      List.head?_append, List.head?_append, this]
  have origin : deferredRtoOrigin a₁ (t₁ ++ [e]) = deferredRtoOrigin a₂ (t₂ ++ [e]) := by
    have := h.origin
    unfold deferredRtoOrigin at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    simp only [List.foldl_cons, List.foldl_nil, q.outstanding, q'.outstanding, q.zero, q'.zero, h.probe q]
  have rto (p : RtoProfile) : rtoAfter p a₁ (t₁ ++ [e]) = rtoAfter p a₂ (t₂ ++ [e]) := by
    have := h.rto p
    have position := h.position q
    unfold rtoAfter at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    simp only [List.foldl_cons, List.foldl_nil, rtoStep, position, q.waits, h.origin, q.established, q'.established]
  have reno : newRenoRecoveryEnd a₁ (t₁ ++ [e]) = newRenoRecoveryEnd a₂ (t₂ ++ [e]) := by
    have := h.reno
    unfold newRenoRecoveryEnd at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    cases e <;>
      simp only [List.foldl_cons, List.foldl_nil, q.outstanding, h.origin, q.core.1, q.core.2.2.1, q.new, q.dup,
        h.dups, h.noEpisode, (q.after _).2.1]
  have recover : (lossEpisode a₁ (t₁ ++ [e])).1.map (·.recover) = (lossEpisode a₂ (t₂ ++ [e])).1.map (·.recover) := by
    rw [recover_snoc, recover_snoc, h.recover]
    cases e <;> simp only [q.core.2.2.1, (q.after _).2.1, q.new]
  have sent : sentNew a₁ (t₁ ++ [e]) = sentNew a₂ (t₂ ++ [e]) := by
    have := h.sent
    unfold sentNew at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.map_append, List.map_append, List.sum_append,
      List.sum_append, this]
    simp only [List.map_cons, List.map_nil, q.octets]
  have dups : dupAcks a₁ (t₁ ++ [e]) = dupAcks a₂ (t₂ ++ [e]) := by
    have := h.dups
    unfold dupAcks at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    simp only [List.foldl_cons, List.foldl_nil, q.new, q.dup]
  have loss (t : Nat) (y : UInt32) :
      fastRetransmitLoss a₁ (t₁ ++ [e]) t y = fastRetransmitLoss a₂ (t₂ ++ [e]) t y := by
    cases react : e.isReaction with
    | true => rw [loss_reaction react, loss_reaction react, h.loss]
    | false =>
      unfold fastRetransmitLoss
      rw [trigger_snoc react, trigger_snoc react]
      cases e <;> simp only [List.take_left, h.enters q, q.core.2.1]
  have record : fastRetransmitRecord a₁ (t₁ ++ [e]) = fastRetransmitRecord a₂ (t₂ ++ [e]) := by
    cases react : e.isReaction with
    | true => rw [fastRetransmitRecord_snoc_reaction _ _ _ react, fastRetransmitRecord_snoc_reaction _ _ _ react, h.record]
    | false =>
      unfold fastRetransmitRecord
      rw [trigger_snoc react, trigger_snoc react]
      cases e <;> simp only [List.take_left, h.enters q, h.loss]
  have recovering : inRecovery a₁ (t₁ ++ [e]) = inRecovery a₂ (t₂ ++ [e]) := by
    have := h.recovering
    unfold inRecovery at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    simp only [List.foldl_cons, List.foldl_nil, q.new, h.record]
  have signal : congestionSignal a₁ (t₁ ++ [e]) = congestionSignal a₂ (t₂ ++ [e]) := by
    cases react : e.isReaction with
    | true => rw [signal_reaction react, signal_reaction react, h.signal]
    | false =>
      unfold congestionSignal
      rw [trigger_snoc react, trigger_snoc react]
      cases e <;> simp only [List.take_left, h.enters q, q.marks]
  have deflates : isRecoveryDeflation a₁ (t₁ ++ [e]) = isRecoveryDeflation a₂ (t₂ ++ [e]) := by
    cases react : e.isReaction with
    | true => rw [deflates_reaction react, deflates_reaction react, h.deflates]
    | false =>
      unfold isRecoveryDeflation
      rw [trigger_snoc react, trigger_snoc react]
      cases e <;> simp only [List.take_left, q.new, q.sacks, h.recovering, h.episode,
        List.drop_eq_nil_of_le (show (t₁ ++ [_]).length ≤ t₁.length + 1 by simp),
        List.drop_eq_nil_of_le (show (t₂ ++ [_]).length ≤ t₂.length + 1 by simp)]
  have cause (acc : Option Nat) : freshCause a₁ (t₁ ++ [e]) acc = freshCause a₂ (t₂ ++ [e]) acc := by
    cases react : e.isReaction with
    | true => rw [cause_reaction react, cause_reaction react, h.cause]
    | false =>
      unfold freshCause
      rw [trigger_snoc react, trigger_snoc react]
      cases e <;> simp only [List.take_left, q.marks, q.acked, h.sent]
  have reduced : lastReductionOffset a₁ (t₁ ++ [e]) = lastReductionOffset a₂ (t₂ ++ [e]) := by
    rw [reduction_snoc, reduction_snoc, h.reduced]
    cases e <;> simp only [q.repeats, h.sent, h.signal, h.cong, h.deflates, h.cause]
  have position : earliestRtoPosition a₁ (t₁ ++ [e]) = earliestRtoPosition a₂ (t₂ ++ [e]) := by
    unfold earliestRtoPosition
    rw [q'.outstanding, origin]
  have stall (y : UInt32) : stalledSince a₁ (t₁ ++ [e]) y = stalledSince a₂ (t₂ ++ [e]) y := by
    have := h.stall y
    unfold stalledSince at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    simp only [List.foldl_cons, List.foldl_nil, q.stream, q'.out, q.zero, q'.zero, q.core.2.1, q'.core.2.1]
  have probes (y : UInt32) : probeTransmissions a₁ (t₁ ++ [e]) y = probeTransmissions a₂ (t₂ ++ [e]) y := by
    have := h.probes y
    unfold probeTransmissions at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    simp only [List.foldl_cons, List.foldl_nil, q.stream, q'.out, q.zero, q'.zero]
  have timeouts (y : UInt32) :
      retransmissionTimeouts a₁ (t₁ ++ [e]) y = retransmissionTimeouts a₂ (t₂ ++ [e]) y := by
    have := h.timeouts y
    unfold retransmissionTimeouts at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    simp only [List.foldl_cons, List.foldl_nil, position, h.counts q, q.zero, q'.zero]
  have asked : (t₁ ++ [e]).any Entry.closeCall = (t₂ ++ [e]).any Entry.closeCall := by
    rw [List.any_append, List.any_append, h.asked]
  have waits : windowWaits a₁ (t₁ ++ [e]) = windowWaits a₂ (t₂ ++ [e]) := by
    unfold windowWaits queued written
    dsimp only
    rw [q'.zero, q'.outstanding, q'.fin, sent, text, asked]
  have unanswered : windowProbes a₁ (t₁ ++ [e]) = windowProbes a₂ (t₂ ++ [e]) := by
    have := h.unanswered
    unfold windowProbes at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    simp only [List.foldl_cons, List.foldl_nil, h.probe q, h.waits, h.putOff]
  have answer : windowProbesAnswer a₁ (t₁ ++ [e]) = windowProbesAnswer a₂ (t₂ ++ [e]) := by
    have := h.answer
    unfold windowProbesAnswer at this ⊢
    rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
    cases e with
    | received x m =>
      have opens : opensWindow a₁ (proj t₁) (.received x) = opensWindow a₂ (proj t₂) (.received x) := by
        have := q'.adopted
        rw [SendStream.proj_append, SendStream.proj_append] at this
        exact congrArg (x.seg.header.flags.ack && x.d.action == .process && !·) this
      simp only [List.foldl_cons, List.foldl_nil, opens]
    | _ => simp only [List.foldl_cons, List.foldl_nil, h.probe q, h.waits]
  exact {
    asked, waits, unanswered, answer, stall, probes, timeouts, origin, rto, cong, dups, recover, reno, sent, loss, record, recovering, signal, deflates,
    cause, reduced
    echoes := fun _ _ => by simp only [echoesBelow_snoc, h.echoes, h.echoAt q, h.sent]
    whole := fun p => by
      have := h.whole p
      unfold wholeRto at this ⊢
      rw [prefixes_append_singleton, prefixes_append_singleton, List.foldl_append, List.foldl_append, this]
      simp only [List.foldl_cons, List.foldl_nil, h.rto, rto] }

end TcpLayerLate
