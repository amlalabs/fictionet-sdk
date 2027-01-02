import TcpLayer.Lemmas.Late.PutOffInLog
import TcpLayer.Lemmas.Late.SynTimer

/-! # Until our SYN is acknowledged, its wait keeps its start

Only an acknowledgment moves the start of the wait for a retransmission, and only a segment sent or put off begins one. So what is
logged at `now`, and is neither a segment sent nor the end of the connection, begins no wait before `now` (`WaitsFrom.append`),
and R2 of the SYN is more than three minutes after the start (`young_since`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream
open TcpLayerTopRowRecoveryKarnOnce TcpLayerTimerStart TcpLayerRtoWhole

set_option autoImplicit false

namespace TcpLayerLate

variable {Message : Type} {a : Agreed} {p : List Event} {tr es : List (Entry Message)} {e : Entry Message} {now : Nat}
  {net : Network} {cfg : LocalConfig}

/-- No wait for a retransmission began before `now`. -/
def WaitsFrom (a : Agreed) (tr : List (Entry Message)) (now : Nat) : Prop :=
  ∀ y since, earliestRtoPosition a tr = some y → ordinaryRtoStallSince a tr y = some since → now ≤ since

theorem young_before {q : List Event} (young : (sndState a (p ++ q)).synAcked = false) : (sndState a p).synAcked = false :=
  Bool.eq_false_iff.mpr fun acked => Bool.false_ne_true (young.symm.trans (sndState_synAcked_append a p _ acked))

/-- Nothing received moves what we sent while our SYN is not acknowledged. -/
private theorem same_sent {w : Event} (young : (sndState a (p ++ [w])).synAcked = false) (unsent : ∀ x, w ≠ .sent x) :
    (sndState a (p ++ [w])).iss = (sndState a p).iss ∧ (sndState a (p ++ [w])).una = (sndState a p).una ∧
      (sndState a (p ++ [w])).nxt = (sndState a p).nxt := by
  have una := una_iss a p (young_before young)
  rw [sndState_snoc] at young ⊢
  generalize sndState a p = st at *
  cases w with
  | sent x => exact (unsent x rfl).elim
  | received x =>
    simp only [sndStep] at young ⊢
    split at young
    · rename_i known
      rw [ite_eq_left known]
      obtain ⟨i, known⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp known).2
      have still : (lt32 st.una x.seg.header.ack && le32 x.seg.header.ack st.nxt) = false := by
        simp only [known, una i known, Bool.or_eq_false_iff] at young ⊢
        simpa using young.2
      exact ⟨rfl, by simp only [still, Bool.false_eq_true, ↓reduceIte], rfl⟩
    · rename_i known
      rw [ite_eq_right known]
      split <;> exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

private theorem shut_window (young : (sndState a p).synAcked = false) : zeroWindowRegime a p = false := by
  simp [zeroWindowRegime, young]

private theorem same_earliest (young : (sndState a (proj (tr ++ [e]))).synAcked = false) (unsent : ∀ x, e.event? ≠ some (.sent x)) :
    earliestOutstanding a (proj (tr ++ [e])) = earliestOutstanding a (proj tr) ∧
      (∀ y, outstanding (sndState a (proj (tr ++ [e]))) y = outstanding (sndState a (proj tr)) y) ∧
      (sndState a (proj (tr ++ [e]))).una = (sndState a (proj tr)).una := by
  have : (sndState a (proj (tr ++ [e]))).iss = (sndState a (proj tr)).iss ∧
      (sndState a (proj (tr ++ [e]))).una = (sndState a (proj tr)).una ∧
      (sndState a (proj (tr ++ [e]))).nxt = (sndState a (proj tr)).nxt := by
    rw [proj_append] at young ⊢
    cases is : e.event? with
    | none => simp [proj, is]
    | some w =>
      have one : proj [e] = [w] := by simp [proj, is]
      rw [one] at young ⊢
      exact same_sent young fun x sent => unsent x (sent ▸ is)
  obtain ⟨iss, una, nxt⟩ := this
  exact ⟨by unfold earliestOutstanding; simp only [iss, una, nxt], fun y => by unfold outstanding; rw [iss, una, nxt], una⟩

/-- An entry that is neither a segment sent nor the end keeps the wait, or begins one. -/
theorem WaitsFrom.snoc (waits : WaitsFrom a tr now) (young : (sndState a (proj (tr ++ [e]))).synAcked = false)
    (unsent : ∀ x, e.event? ≠ some (.sent x)) (open_ : ∀ t c, e ≠ .wire (.closed t c)) (later : now ≤ e.time) :
    WaitsFrom a (tr ++ [e]) now := by
  have before : (sndState a (proj tr)).synAcked = false := by rw [proj_append] at young; exact young_before young
  obtain ⟨first, out, una⟩ := same_earliest young unsent
  have ⟨shut, shut'⟩ := And.intro (shut_window before) (shut_window young)
  intro y since position stalled
  have origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr ∨
      deferredRtoOrigin a tr = none ∧ earliestOutstanding a (proj tr) = none ∧
        ∃ o, deferredRtoOrigin a (tr ++ [e]) = some o ∧ now ≤ o.time := by
    cases e with
    | sent x more => exact (unsent x rfl).elim
    | lowerDeferred t seq syn =>
      cases was : deferredRtoOrigin a tr with
      | some o => exact .inl (by simp [deferredRtoOrigin_snoc_putOff_again a tr t seq syn was, shut])
      | none =>
        cases idle : earliestOutstanding a (proj tr) with
        | none => exact .inr ⟨rfl, rfl, _, deferredRtoOrigin_snoc_lowerDeferred a tr t seq syn idle was, later⟩
        | some u =>
          refine .inl ?_
          unfold deferredRtoOrigin at was ⊢
          rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, was]
          simp [idle]
    | wire w =>
      refine .inl ?_
      cases w with
      | closed t c => exact (open_ t c rfl).elim
      | _ => simp [deferredRtoOrigin, prefixes_append_singleton]
    | received r more =>
      refine .inl ?_
      unfold deferredRtoOrigin
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [first, shut, shut']
    | _ => exact .inl (by simp [deferredRtoOrigin, prefixes_append_singleton])
  rcases origin with origin | ⟨was, idle, o, origin, late⟩
  · have position' : earliestRtoPosition a tr = some y := by
      unfold earliestRtoPosition at position ⊢
      rwa [first, origin] at position
    refine waits y since position' ?_
    unfold ordinaryRtoStallSince at stalled ⊢
    rw [origin] at stalled
    rcases Option.or_eq_some_iff.mp position' with sent | ⟨-, put⟩
    · have out' : outstanding (sndState a (proj tr)) y = true :=
        TcpLayerTopTimersUserTimeout.outstanding_of_earliestOutstanding sent
      rw [← stalled, stalledSince_append_singleton]
      cases e with
      | sent x more => exact (unsent x rfl).elim
      | received r more => simp [out, out', una, shut, shut']
      | _ => simp [out, out']
    · obtain ⟨d, found, rfl⟩ := Option.map_eq_some_iff.mp put
      simpa [found, Option.filter_some] using stalled
  · unfold earliestRtoPosition at position
    rw [first, idle, origin, Option.none_or] at position
    cases position
    unfold ordinaryRtoStallSince at stalled
    simp only [origin, Option.filter_some, beq_self_eq_true, ↓reduceIte, Option.map_some, Option.some_or,
      Option.some.injEq] at stalled
    exact stalled ▸ late

theorem WaitsFrom.append (waits : WaitsFrom a tr now) (young : (sndState a (proj (tr ++ es))).synAcked = false)
    (unsent : ∀ e ∈ es, ∀ x, e.event? ≠ some (.sent x)) (open_ : ∀ t c, .wire (.closed t c) ∉ es) (later : ∀ e ∈ es, now ≤ e.time) :
    WaitsFrom a (tr ++ es) now := by
  induction es using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton es e ih =>
    rw [← List.append_assoc] at young ⊢
    refine (ih ?_ (fun e here => unsent e (List.mem_append_left _ here))
      (fun t c here => open_ t c (List.mem_append_left _ here)) fun e here => later e (List.mem_append_left _ here)).snoc young
      (unsent e (by simp)) (fun t c is => open_ t c (is ▸ by simp)) (later e (by simp))
    rw [proj_append] at young
    exact young_before young

/-- Before our SYN is acknowledged, what waits is the SYN. -/
theorem waits_for_syn (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (young : (sndState a (proj tr)).synAcked = false) {y : UInt32} (waits : earliestRtoPosition a tr = some y)
    (syns : ∀ t seq, (sndState a (proj tr)).iss = none → .lowerDeferred t seq false ∉ tr) :
    ((sndState a (proj tr)).iss == some y || (deferredRtoOrigin a tr).any fun origin => origin.seq == y && origin.syn) = true := by
  obtain ⟨-, ours, -⟩ := PrivateHelpers.sndOctetsInv_of_eventOk events
  cases sent : (sndState a (proj tr)).iss with
  | none =>
    unfold earliestRtoPosition at waits
    rw [(idle_of_unsent sent).1, Option.none_or] at waits
    obtain ⟨o, origin, rfl⟩ := Option.map_eq_some_iff.mp waits
    cases is : o.syn with
    | true => simp [origin, is]
    | false => exact (syns _ _ sent (is ▸ origin_logged sent origin)).elim
  | some i =>
    obtain ⟨una, out⟩ := (ours i sent).1 young
    have out : ¬ i = (sndState a (proj tr)).nxt := fun same => by simp [una, ← same] at out
    simp [earliestRtoPosition, earliestOutstanding, sent, una, out] at waits
    simp [waits]

/-- R2 of a SYN is reached a millisecond over three minutes after the start of its wait. -/
theorem young_since (young : (sndState a (proj tr)).synAcked = false) {y : UInt32}
    (syn : ((sndState a (proj tr)).iss == some y ||
      (deferredRtoOrigin a tr).any fun origin => origin.seq == y && origin.syn) = true) :
    (thresholds tcpEndpointConfig a tr y).2 = some (.timeoutsAndElapsed 4 180001) ∧
      ∀ t, reached a tr y t (.timeoutsAndElapsed 4 180001) = true →
        ∃ since, ordinaryRtoStallSince a tr y = some since ∧ since + 180001 ≤ t := by
  constructor
  · unfold thresholds
    dsimp only
    rw [ite_eq_left (by simpa [young] using syn)]
    rfl
  · intro t hit
    simp only [reached, rtoStallSince, shut_window young, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Option.any_eq_true,
      decide_eq_true_eq] at hit
    exact hit.2

end TcpLayerLate
