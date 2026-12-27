import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists

/-! # Which expiries of the retransmission timer a log leaves unanswered

"If the retransmission timeout expires on a segment in the retransmission queue, send the segment at the front
of the retransmission queue again" (RFC 9293 3.10.8; `RetransmittedOnExpiry`). An expiry that no later segment
answers, of an octet still outstanding, is about the octet at SND.UNA (`una_of_unanswered`). So every expiry is
answered

* when it was, and the timer did not expire since (`answered_append`);
* once the octet at SND.UNA is acknowledged (`answered_of_acked`);
* once a segment of the stream took the octet at SND.UNA again (`answered_of_resend`);
* when nothing is outstanding (`answered_of_none`). -/

open TcpProtoSpec TcpLayerTopRowRecoveryKarnOnce

set_option autoImplicit false

namespace TcpLayerLetGo

variable {Message : Type} {net : Network} {cfg : LocalConfig} {a : Agreed}

/-- While the octet at SND.UNA stays outstanding, SND.UNA stays there. -/
theorem una_kept (p : List Event) (e : Event) (known : (sndState a p).iss.isSome = true)
    (_flight : ((sndState a p).nxt - (sndState a p).una).toNat < 2147483648)
    (still : outstanding (sndState a (p ++ [e])) (sndState a p).una = true) :
    (sndState a (p ++ [e])).una = (sndState a p).una := by
  rw [sndState_snoc] at still ⊢
  generalize sndState a p = st at *
  have out := ((outstanding_iff _ _).mp still).2
  revert out
  cases e with
  | received x =>
    simp only [sndStep]
    split
    · dsimp only
      split
      · rename_i ahead
        obtain ⟨past, within⟩ := (Bool.and_eq_true _ _).mp ahead
        rw [lt32_iff] at past
        rw [le32_iff] at within
        simp only [u32_sub_val] at *
        have := st.una.toNat_lt
        have := st.nxt.toNat_lt
        have := x.seg.header.ack.toNat_lt
        omega
      · exact fun _ => rfl
    · split <;> exact fun _ => rfl
  | sent x =>
    obtain ⟨iss, known⟩ := Option.isSome_iff_exists.mp known
    simp only [sndStep, known]
    split <;> exact fun _ => rfl
  | _ => exact fun _ => rfl

/-- An expiry with no later segment that takes its octet again, while the octet is outstanding, is about the octet
at SND.UNA. -/
theorem una_of_unanswered : ∀ tr : List (Entry Message), ShapeOk tr →
    (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) → ∀ {i t y}, tr[i]? = some (.timerExpired t) →
    earliestOutstanding a (proj (tr.take i)) = some y →
    (¬ ∃ j x m, i < j ∧ tr[j]? = some (.sent x m) ∧ streamSend a (proj (tr.take j)) x.seg = true ∧
      occupies x.seg y = true) →
    outstanding (sndState a (proj tr)) y = true → (sndState a (proj tr)).una = y := by
  refine SendStream.snoc_induct (by intro _ _ _ _ _ none_; cases none_) ?_
  intro tr e before shape events i t y expired waits unanswered out
  have events' : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe := fun pe member =>
    events pe (by rw [SendStream.proj_append]; exact SendStream.withPrefix_append_mem member)
  by_cases last : i = tr.length
  · subst last
    obtain rfl := Option.some.inj ((List.getElem?_concat_length).symm.trans expired)
    rw [List.take_left] at waits
    rw [show proj (tr ++ [.timerExpired t]) = proj tr by simp [proj, Entry.event?]]
    unfold earliestOutstanding at waits
    dsimp only at waits
    split at waits
    · exact Option.some.inj waits
    · cases waits
  have inside : i < tr.length := by
    have := (List.getElem?_eq_some_iff.mp expired).1
    rw [List.length_append, List.length_singleton] at this
    omega
  rw [List.getElem?_append_left inside] at expired
  rw [List.take_append_of_le_length inside.le] at waits
  have before := before (fun x member => shape x (List.mem_append_left _ member)) events' expired waits
    fun ⟨j, x, m, after, sent, stream, again⟩ => by
      have within := (List.getElem?_eq_some_iff.mp sent).1
      exact unanswered ⟨j, x, m, after, by rwa [List.getElem?_append_left within],
        by rwa [List.take_append_of_le_length within.le], again⟩
  rw [SendStream.proj_append] at out ⊢
  cases event : e.event? with
  | none =>
    rw [show proj [e] = [] by simp [proj, event], List.append_nil] at out ⊢
    exact before out
  | some ev =>
    have one : proj [e] = [ev] := by simp [proj, event]
    rw [one] at out ⊢
    cases old : outstanding (sndState a (proj tr)) y with
    | true =>
      obtain rfl := before old
      have known := ((outstanding_iff _ _).mp old).1
      exact una_kept _ _ known (SendStream.sndFlight_lt_half_of_eventOk events' known) out
    | false =>
      have ok : EventOk net cfg a (proj tr, ev) := events _ (by
        rw [SendStream.proj_append, one]
        exact mem_withPrefix_mid _ _ _)
      obtain ⟨x, rfl, stream, again⟩ := new_outstanding a net cfg _ ev y ok (peerFree a net cfg _ events') old out
      obtain ⟨m, rfl⟩ : ∃ m, e = .sent x m := by
        have formed := shape e (List.mem_append_right _ List.mem_cons_self)
        cases e with
        | sent x' m => cases event; exact ⟨m, rfl⟩
        | wire w => cases event; exact formed.elim
        | user _ call => cases call <;> cases event
        | _ => cases event
      exact (unanswered ⟨tr.length, x, m, inside, List.getElem?_concat_length, by rwa [List.take_left], again⟩).elim

/-- Whether every expiry is answered does not read the terms agreed. -/
theorem answered_agreed (b : Agreed) {tr : List (Entry Message)} (answered : RetransmittedOnExpiry a tr) :
    RetransmittedOnExpiry b tr := by
  have first (p : List Event) : earliestOutstanding b p = earliestOutstanding a p := by
    obtain ⟨iss, nxt, una, -⟩ := TcpLayerTopDataAgreedIndep.sndState_core_agreed_indep b a p
    unfold earliestOutstanding
    dsimp only
    rw [iss, nxt, una]
  have stream (p : List Event) (s : Segment) : streamSend b p s = streamSend a p s := by
    obtain ⟨-, nxt, una, syn⟩ := TcpLayerTopDataAgreedIndep.sndState_core_agreed_indep b a p
    unfold streamSend keepAliveForm
    rw [nxt, una, syn]
  intro i t y expired waits
  simp only [TcpLayerTopDataAgreedIndep.outstanding_agreed b a, stream]
  exact answered i t y expired ((first _).symm.trans waits)

/-- Events that send nothing make no octet outstanding. -/
theorem outstanding_before {p : List Event} : ∀ {es : List Event},
    (∀ pe ∈ withPrefix (p ++ es), EventOk net cfg a pe) → (∀ x, .sent x ∉ es) → ∀ {y},
      outstanding (sndState a (p ++ es)) y = true → outstanding (sndState a p) y = true := by
  intro es
  induction es using List.reverseRecOn with
  | nil => intro _ _ y out; rwa [List.append_nil] at out
  | append_singleton es e before =>
    intro events quiet y out
    rw [← List.append_assoc] at events out
    have events' := fun pe member => events pe (SendStream.withPrefix_append_mem member)
    refine before events' (fun x member => quiet x (List.mem_append_left _ member)) ?_
    by_contra old
    obtain ⟨x, rfl, -⟩ := new_outstanding a net cfg _ e y (events _ (mem_withPrefix_mid _ [] _))
      (peerFree a net cfg _ events') (Bool.eq_false_iff.mpr old) out
    exact quiet x (List.mem_append_right _ List.mem_cons_self)

/-- An expiry left unanswered by `tr ++ es`, with no expiry in `es`, is in `tr`, and `tr` left it unanswered: each
octet that `es` makes outstanding is one that it sends. -/
theorem unanswered_before {tr es : List (Entry Message)} (quiet : ∀ t, .timerExpired t ∉ es)
    (opens : ∀ y, outstanding (sndState a (proj (tr ++ es))) y = true → outstanding (sndState a (proj tr)) y = true ∨
      ∃ j x m, tr.length ≤ j ∧ (tr ++ es)[j]? = some (.sent x m) ∧
        streamSend a (proj ((tr ++ es).take j)) x.seg = true ∧ occupies x.seg y = true)
    {i t y} (expired : (tr ++ es)[i]? = some (.timerExpired t))
    (waits : earliestOutstanding a (proj ((tr ++ es).take i)) = some y)
    (unanswered : ¬ ((∃ j x m, i < j ∧ (tr ++ es)[j]? = some (.sent x m) ∧
        streamSend a (proj ((tr ++ es).take j)) x.seg = true ∧ occupies x.seg y = true) ∨
      outstanding (sndState a (proj (tr ++ es))) y = false ∨ ended (proj (tr ++ es)) = true)) :
    tr[i]? = some (.timerExpired t) ∧ earliestOutstanding a (proj (tr.take i)) = some y ∧
      (¬ ∃ j x m, i < j ∧ tr[j]? = some (.sent x m) ∧ streamSend a (proj (tr.take j)) x.seg = true ∧
        occupies x.seg y = true) ∧
      outstanding (sndState a (proj tr)) y = true ∧ ended (proj tr) = false := by
  obtain ⟨notSent, waiting⟩ := not_or.mp unanswered
  obtain ⟨out, live⟩ := not_or.mp waiting
  have inside : i < tr.length := by
    by_contra past
    rw [List.getElem?_append_right (by omega)] at expired
    exact quiet t (List.mem_of_getElem? expired)
  rw [List.getElem?_append_left inside] at expired
  rw [List.take_append_of_le_length inside.le] at waits
  refine ⟨expired, waits, fun ⟨j, x, m, after, sent, stream, again⟩ => ?_, ?_, ?_⟩
  · have within := (List.getElem?_eq_some_iff.mp sent).1
    exact notSent ⟨j, x, m, after, by rwa [List.getElem?_append_left within],
      by rwa [List.take_append_of_le_length within.le], again⟩
  · exact (opens y (Bool.eq_true_of_not_eq_false out)).resolve_right fun ⟨j, x, m, after, sent⟩ =>
      notSent ⟨j, x, m, by omega, sent⟩
  · refine Bool.eq_false_iff.mpr fun over => live ?_
    rw [SendStream.proj_append]
    exact TcpLayerTopTimersTickReads.ended_append_of_ended _ over _

/-- Every expiry stays answered until the next one. -/
theorem answered_append {tr es : List (Entry Message)} (answered : RetransmittedOnExpiry a tr)
    (quiet : ∀ t, .timerExpired t ∉ es)
    (opens : ∀ y, outstanding (sndState a (proj (tr ++ es))) y = true → outstanding (sndState a (proj tr)) y = true ∨
      ∃ j x m, tr.length ≤ j ∧ (tr ++ es)[j]? = some (.sent x m) ∧
        streamSend a (proj ((tr ++ es).take j)) x.seg = true ∧ occupies x.seg y = true) :
    RetransmittedOnExpiry a (tr ++ es) := by
  intro i t y expired waits
  by_contra unanswered
  obtain ⟨there, first, notSent, out, live⟩ := unanswered_before quiet opens expired waits unanswered
  rcases answered i t y there first with again | acked | over
  · exact notSent again
  · rw [out] at acked; cases acked
  · rw [live] at over; cases over

/-- Every expiry is answered once the octet at SND.UNA is acknowledged. -/
theorem answered_of_acked {tr es : List (Entry Message)} (shape : ShapeOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) (quiet : ∀ t, .timerExpired t ∉ es)
    (opens : ∀ y, outstanding (sndState a (proj (tr ++ es))) y = true → outstanding (sndState a (proj tr)) y = true)
    (acked : outstanding (sndState a (proj (tr ++ es))) (sndState a (proj tr)).una = false) :
    RetransmittedOnExpiry a (tr ++ es) := by
  intro i t y expired waits
  by_contra unanswered
  obtain ⟨there, first, notSent, out, -⟩ := unanswered_before quiet (fun y now => .inl (opens y now)) expired waits unanswered
  obtain rfl := una_of_unanswered tr shape events there first notSent out
  exact unanswered (.inr (.inl acked))

/-- With nothing outstanding every expiry is answered. -/
theorem answered_of_none {tr : List (Entry Message)} (none_ : earliestOutstanding a (proj tr) = none) :
    RetransmittedOnExpiry a tr := by
  intro i t y _ _
  refine .inr (.inl (Bool.eq_false_iff.mpr fun out => ?_))
  obtain ⟨known, inside⟩ := (outstanding_iff _ _).mp out
  unfold earliestOutstanding at none_
  dsimp only at none_
  split at none_
  · cases none_
  · rename_i idle
    simp only [known, Bool.true_and, bne_iff_ne, ne_eq, not_not] at idle
    rw [idle] at inside
    simp at inside

/-- Every expiry is answered once a segment of the stream took the octet at SND.UNA after the last one. -/
theorem answered_of_resend {tr : List (Entry Message)} (shape : ShapeOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) {k : Nat} {x : Tx} {m : SendMore}
    (sent : tr[k]? = some (.sent x m)) (stream : streamSend a (proj (tr.take k)) x.seg = true)
    (again : occupies x.seg (sndState a (proj tr)).una = true)
    (last : ∀ i t, tr[i]? = some (.timerExpired t) → i < k) : RetransmittedOnExpiry a tr := by
  intro i t y expired waits
  by_contra unanswered
  obtain ⟨notSent, waiting⟩ := not_or.mp unanswered
  obtain rfl := una_of_unanswered tr shape events expired waits notSent
    (Bool.eq_true_of_not_eq_false (not_or.mp waiting).1)
  exact notSent ⟨k, x, m, last i t expired, sent, stream, again⟩

end TcpLayerLetGo
