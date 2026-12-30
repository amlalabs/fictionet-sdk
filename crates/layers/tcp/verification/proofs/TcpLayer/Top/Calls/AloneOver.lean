import RfcFormTcpHeldListen
import RfcFormTcpUniqAcks
import TcpLayer.Top.Calls.AnswerWindow
import TcpLayer.Top.Calls.WaitStarts

/-! # What ends a connection that hears nothing, or the answer to its SYN alone

TCP's rules on the record of a connection to which nothing came but the answer to its SYN, and which the program neither
closed nor gave up: only a timeout ends it, and then three minutes passed since one of its segments, or the time that the
program set (`over_alone`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.SendStream TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)} {p : List Event}

/-- The segment answered the SYN of an active OPEN. -/
structure IsAnswer (x : Rx) : Prop where
  syn : x.seg.isSyn = true
  processed : x.d.action = .process
  active : x.d.activeOpen = true

/-- An entry of a connection that hears no more than soft ICMP errors and the answer to its SYN, and that no call closes, gives up
or sets R2 of. -/
def Alone : Entry Message → Prop
  | .received x _ => IsAnswer x
  | .icmp _ e => e.hard = false
  | .wire (.received _) | .optionReset .. | .reclaimed _ => False
  | .user _ c => c ≠ .close ∧ c ≠ .release ∧ c ≠ .abort ∧ ∀ r2, c ≠ .setR2 r2
  | _ => True

/-- Before a FIN of the peer is taken, none was. -/
theorem peerFin_append {p q : List Event} (none_ : peerFinSeq a (p ++ q) = none) : peerFinSeq a p = none := by
  induction q using List.reverseRecOn with
  | nil => rwa [List.append_nil] at none_
  | append_singleton q w ih =>
    refine ih ?_
    rw [← List.append_assoc, peerFinSeq, receiveState_snoc_inv] at none_
    rw [peerFinSeq]
    cases is : receiveState a (p ++ q) with
    | none => rfl
    | some st =>
      rw [is] at none_
      cases done : st.finDone with
      | false => simp [done]
      | true => cases w <;> simp_all [receiveStep, receiveArrival, Option.eq_none_iff_forall_ne_some]

/-- Segments without a FIN bring none. -/
theorem peerFin_of_finless (finless : ∀ r, Event.received r ∈ p → r.seg.header.flags.fin = false) :
    peerFinSeq a p = none := by
  suffices ∀ q, receiveState a p = some q → q.fin = none by
    unfold peerFinSeq
    cases is : receiveState a p with
    | none => rfl
    | some q => simp [this q is]
  induction p using List.reverseRecOn with
  | nil => nofun
  | append_singleton p w ih =>
    have before := ih fun r inside => finless r (List.mem_append_left _ inside)
    intro q is
    rw [receiveState_snoc_inv] at is
    cases w with
    | received r =>
      have finless := finless r (by simp)
      simp only [receiveStep, Option.map_eq_some_iff] at is
      obtain ⟨q, is, rfl⟩ := is
      have old : ((receiveState a p).getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }).fin =
          none := by
        cases was : receiveState a p with
        | none => rfl
        | some q => exact before q was
      suffices q.fin = none by simp [this]
      unfold receiveArrival at is
      split at is
      · exact before q is
      · simp only [finless, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at is
        split at is <;> cases is <;> exact old
    | sent t =>
      obtain ⟨q, was, rfl⟩ := Option.map_eq_some_iff.mp is
      exact before q was
    | _ => exact before q is

/-- Each segment among its protocol events is an answer, and none brought a FIN that the connection took. -/
structure AnswersOnly (a : Agreed) (p : List Event) : Prop where
  answer : ∀ r, Event.received r ∈ p → IsAnswer r
  fin : peerFinSeq a p = none

theorem AnswersOnly.of_unheard (unheard : rxs p = []) : AnswersOnly a p where
  answer r inside := (List.not_mem_nil (unheard ▸ List.mem_filterMap.mpr ⟨_, inside, rfl⟩ : r ∈ [])).elim
  fin := by rw [peerFinSeq, (received_of_unheard unheard).1]; rfl

theorem answersOnly_of_alone (alone : ∀ e ∈ tr, Alone e) (fin : peerFinSeq a (proj tr) = none) : AnswersOnly a (proj tr) := by
  refine ⟨fun r member => ?_, fin⟩
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp member
  have := alone e inside
  cases e with
  | wire w => obtain rfl := Option.some.inj read; exact this.elim
  | received => cases read; exact this
  | user t c => cases c <;> cases read
  | _ => cases read

theorem AnswersOnly.init {w : Event} (answers : AnswersOnly a (p ++ [w])) : AnswersOnly a p :=
  ⟨fun r inside => answers.answer r (List.mem_append_left _ inside), peerFin_append answers.fin⟩

/-- The connection of an active OPEN does not go back to LISTEN. -/
theorem AnswersOnly.active (answers : AnswersOnly a p) : relistens a p = false := by
  cases is : peerSyn p with
  | none =>
    have : phase a p ≠ .synReceived := by simp only [phase, is]; repeat' split <;> simp_all
    simp [relistens, this]
  | some r =>
    have inside : Event.received r ∈ p := by
      obtain ⟨w, there, read⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some is)
      cases w <;> cases read
      exact there
    simp [relistens, passiveOpen, is, (answers.answer r inside).active]

/-- No keep-alive goes before the SYN is acknowledged. -/
theorem keepAlives_of_unheard (unheard : rxs (proj tr) = []) : keepAlivesUnanswered a tr = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    simp only [proj_append, rxs, List.filterMap_append, List.append_eq_nil_iff] at unheard
    have before := ih unheard.1
    unfold keepAlivesUnanswered at before ⊢
    rw [prefixes_append_singleton, List.foldl_append, before]
    cases e with
    | received r => simp [proj, Entry.event?, Event.rx?] at unheard
    | sent t => simp [keepAliveForm, (window_of_unheard unheard.1).2.2.1]
    | _ => rfl

/-- Such a connection is over only when it was closed. -/
theorem AnswersOnly.closed (answers : AnswersOnly a p) (over : ended p = true) : ∃ t c, Event.closed t c ∈ p := by
  induction p using List.reverseRecOn with
  | nil => cases over
  | append_singleton p w ih =>
    unfold ended at over ih
    rw [Uniq.withPrefix_snoc, List.any_append, Bool.or_eq_true] at over
    rcases over with before | last
    · obtain ⟨t, c, inside⟩ := ih answers.init before
      exact ⟨t, c, List.mem_append_left _ inside⟩
    · simp only [List.any_cons, List.any_nil, Bool.or_false] at last
      cases w with
      | closed t c => exact ⟨t, c, by simp⟩
      | received r => simp [(answers.answer r (by simp)).processed] at last
      | sent s =>
        change awaitingRstClose p = true at last
        unfold awaitingRstClose at last
        split at last
        · rename_i r found
          have := answers.init.answer r (List.mem_filter.mp (List.mem_of_getLast? found)).1
          simp [this.processed] at last
        · cases last
      | _ => cases last

/-- **Such a connection ends by a timeout alone**, a millisecond over three minutes after one of its segments, or when the
time that the program set for it has passed since one. Keep-alives were never on after the answer. An ICMP error can end it
too: `over_answered` (UnheardOver.lean). -/
theorem closed_alone {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool} {pre post : List (Entry Message)} {t : Nat}
    {c : CloseCause}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a (pre ++ .wire (.closed t c) :: post) false
      staleOffer handedOff cookie)
    (alone : ∀ e ∈ pre, Alone e) (fin : peerFinSeq a (proj pre) = none)
    (still : ∀ j, (keepAliveNow tcpEndpointConfig (pre.take j)).1 = true → rxs (proj (pre.take j)) = [])
    (soft : ∀ passive, c ≠ .hardIcmp passive) :
    c = .timeout ∧ ∃ e ∈ pre, StartsWait e ∧
      (e.time + 180001 ≤ t ∨ ∃ ms, userTimeoutNow pre = some ms ∧ e.time + ms ≤ t) := by
  have here : (pre ++ .wire (.closed t c) :: post)[pre.length]? = some (.wire (.closed t c)) := by simp
  have cut : (pre ++ .wire (.closed t c) :: post).take pre.length = pre := List.take_left ..
  have cutAt {j : Nat} (inside : j ≤ pre.length) : (pre ++ .wire (.closed t c) :: post).take j = pre.take j :=
    List.take_append_of_le_length inside
  have old {j : Nat} {e : Entry Message} (inside : j < pre.length)
      (found : (pre ++ .wire (.closed t c) :: post)[j]? = some e) : Alone e := by
    rw [List.getElem?_append_left inside] at found
    exact alone e (List.mem_of_getElem? found)
  have answers := answersOnly_of_alone alone fin
  have close : CloseOk a (proj pre) t c := by
    have event : (proj pre, Event.closed t c) ∈ withPrefix (proj (pre ++ .wire (.closed t c) :: post)) := by
      rw [show proj (pre ++ .wire (.closed t c) :: post) = proj pre ++ Event.closed t c :: proj post by
        simp [proj, Entry.event?]]
      exact Uniq.mem_withPrefix_split _ _ _
    obtain ⟨_, _, _, _, _, _, close⟩ := trace.valid_trace.event_ok event
    exact close
  have kept (j : Nat) : r2Now tcpEndpointConfig (pre.take j) = tcpEndpointConfig.r2 :=
    r2_kept fun e member _ _ is => (is ▸ alone e (List.mem_of_mem_take member)).2.2.2 _ rfl
  have shape {j : Nat} : ShapeOk (pre.take j) := fun e there =>
    trace.1 e (List.mem_append_left _ (List.mem_of_mem_take there))
  have times := trace.2.1
  have timesAt {j : Nat} (inside : j ≤ pre.length) : EntryTimesOk (pre.take j) := by
    rw [← cutAt inside]
    exact fun i k less x y first second => times i k less x y (by grind) (by grind)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, timeouts, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, aborts, _, calls, _, _, _, _, _, _, _, orphans⟩ := trace
  have noTimeWait : timeWait a (proj pre) = false := by unfold timeWait; rw [answers.fin]; simp
  cases c with
  | timeout =>
    refine ⟨rfl, ?_⟩
    rcases timeouts pre.length t _ (.inl rfl) here with
      ⟨j, te, y, r2, response, expired, _, waits, limit, hit, _⟩ | ⟨_, j, te, r2, response, expired, _, _, limit, hit⟩ |
      ⟨_, _, ms, y, f, set, _, _, stalled, late⟩ | ⟨_, _, _, ms, f, set, first, late⟩ | ⟨_, _, _, on, two, _⟩
    · have before := lt_of_inResponse response
      rw [cutAt before] at limit hit
      obtain ⟨e, inside, starts, late⟩ := wait_of_r2 shape (timesAt before) (kept (j + 1)) limit hit
      exact ⟨e, List.mem_of_mem_take inside, starts, .inl (late.trans (times _ _ before _ _ expired here))⟩
    · have before := lt_of_inResponse response
      rw [cutAt before] at limit hit
      obtain ⟨e, inside, starts, late⟩ := wait_of_probes_r2 (kept (j + 1)) limit hit
      exact ⟨e, List.mem_of_mem_take inside, starts, .inl (late.trans
        (expired.expired.elim (times _ _ before _ _ · here) (times _ _ before _ _ · here)))⟩
    · rw [cut] at set stalled
      obtain ⟨e, inside, starts, early⟩ := rtoStall_went (List.take_length (l := pre) ▸ shape)
        (List.take_length (l := pre) ▸ timesAt le_rfl) stalled
      exact ⟨e, inside, starts, .inr ⟨ms, set, by omega⟩⟩
    · rw [cut] at set first
      obtain ⟨e, inside, starts, early⟩ := windowProbe_went first
      exact ⟨e, inside, starts, .inr ⟨ms, set, by omega⟩⟩
    · rw [cut] at on two
      rw [keepAlives_of_unheard (List.take_length (l := pre) ▸ still pre.length (by rwa [List.take_length]))] at two
      omega
  | toListenTimeout => exact (Bool.false_ne_true (answers.active.symm.trans close)).elim
  | orphanExpired =>
    obtain ⟨_, _, _, _, _, response, _, lt, released, _⟩ := orphans pre.length t here
    exact ((old (lt.trans (lt_of_inResponse response)) released).2.1 rfl).elim
  | finished => have := close.1; unfold lastAck at this; rw [answers.fin] at this; simp at this
  | timeWaitDone => exact absurd (noTimeWait.symm.trans close.1) (by decide)
  | handOff => exact absurd (noTimeWait.symm.trans close) (by decide)
  | hardIcmp passive => exact (soft passive rfl).elim
  | userClose =>
    obtain ⟨j, _, place, found, _⟩ := calls.1 _ _ here
    exact ((old (by omega) found).1 rfl).elim
  | abort =>
    rcases aborts pre.length t here with
      ⟨j, inside, _, found⟩ | ⟨j, inside, _, _, _, found, _⟩ | ⟨j, inside, _, _, found, hard, _⟩ | ⟨j, inside, _, found, _⟩ |
      ⟨j, inside, _, found⟩ | ⟨j, response, _, _, found, refused⟩ | ⟨_, is, j, _, response, _, _, on, _, two, _⟩
    · exact ((old inside found).2.2.1 rfl).elim
    · exact (old inside found).elim
    · exact absurd hard (Bool.eq_false_iff.mp (old inside found))
    · exact ((old inside found).1 rfl).elim
    · exact (old inside found).elim
    · have := (old (lt_of_inResponse response) found).processed
      unfold synSentNoRoomAbort at refused
      rw [refused.2.2.2.2.2.2.2] at this
      cases this
    · split at is <;> cases is
      rw [cutAt (lt_of_inResponse response).le] at on two
      rw [keepAlives_of_unheard (still j on)] at two
      omega

/-- **When such a connection is over**, it timed out: `closed_alone` of the entry that ended it. -/
theorem over_alone {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a tr false staleOffer handedOff cookie)
    (alone : ∀ e ∈ tr, Alone e) (fin : peerFinSeq a (proj tr) = none)
    (still : ∀ j, (keepAliveNow tcpEndpointConfig (tr.take j)).1 = true → rxs (proj (tr.take j)) = [])
    (soft : ∀ t passive, .wire (.closed t (.hardIcmp passive)) ∉ tr)
    (over : ended (proj tr) = true) :
    ∃ pre t post, tr = pre ++ .wire (.closed t .timeout) :: post ∧
      ∃ e ∈ pre, StartsWait e ∧
        (e.time + 180001 ≤ t ∨ ∃ ms, userTimeoutNow pre = some ms ∧ e.time + ms ≤ t) := by
  obtain ⟨t, c, closed⟩ := (answersOnly_of_alone alone fin).closed over
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp closed
  obtain rfl : e = .wire (.closed t c) := by
    cases e with
    | wire w => rw [Option.some.inj read]
    | user _ call => cases call <;> cases read
    | _ => cases read
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem inside
  have still (j : Nat) (on : (keepAliveNow tcpEndpointConfig (pre.take j)).1 = true) : rxs (proj (pre.take j)) = [] := by
    have := still (min j pre.length)
    rw [List.take_append_of_le_length (Nat.min_le_right ..), ← List.take_take, List.take_length] at this
    exact this on
  obtain ⟨rfl, cause⟩ := closed_alone trace (fun e member => alone e (List.mem_append_left _ member))
    (peerFin_append (q := proj (.wire (.closed t c) :: post)) (by rwa [← proj_append])) still fun passive same => soft t passive (same ▸ inside)
  exact ⟨pre, t, post, rfl, cause⟩

end TcpTop
