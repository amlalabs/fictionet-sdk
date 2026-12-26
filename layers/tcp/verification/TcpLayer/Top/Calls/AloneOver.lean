import RfcFormTcpHeldListen
import RfcFormTcpUniqAcks
import TcpLayer.Top.Calls.AnswerWindow

/-! # What ends a connection that hears nothing

TCP's rules on the record of a connection to which nothing came, and which the program neither closed nor gave up: only
a timeout ends it, and then three minutes passed since one of its entries, or the time that the program set
(`over_alone`). -/

open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)} {p : List Event}

/-- An entry of a connection that hears nothing, and that no call closes, gives up or sets the limit of. -/
def Alone : Entry Message → Prop
  | .received .. | .wire (.received _) | .icmp .. | .optionReset .. | .reclaimed _ => False
  | .user _ c => c ≠ .close ∧ c ≠ .release ∧ c ≠ .abort ∧ ∀ r2, c ≠ .setR2 r2
  | _ => True

/-- Its protocol events hold no received segment. -/
def Unheard (p : List Event) : Prop := ∀ r, Event.received r ∉ p

theorem unheard_of_alone (alone : ∀ e ∈ tr, Alone e) : Unheard (proj tr) := by
  intro r member
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp member
  have := alone e inside
  cases e with
  | wire w => obtain rfl := Option.some.inj read; exact this
  | received => exact this
  | user t c => cases c <;> cases read
  | _ => cases read

theorem Unheard.init {w : Event} (unheard : Unheard (p ++ [w])) : Unheard p :=
  fun r inside => unheard r (List.mem_append_left _ inside)

theorem Unheard.rxs (unheard : Unheard p) : rxs p = [] := List.filterMap_eq_nil_iff.mpr fun w inside => by
  cases w with
  | received r => exact (unheard r inside).elim
  | _ => rfl

theorem Unheard.synAcked (unheard : Unheard p) : (sndState a p).synAcked = false :=
  (window_of_unheard unheard.rxs).2.2.1

theorem Unheard.peerSyn (unheard : Unheard p) : peerSyn p = none := by
  unfold TcpProtoSpec.peerSyn; rw [unheard.rxs]; rfl

theorem Unheard.peerFin (unheard : Unheard p) : peerFinSeq a p = none := by
  unfold peerFinSeq; rw [(received_of_unheard unheard.rxs).1]; rfl

theorem Unheard.keepAlives (unheard : Unheard p) : keepAlivesUnanswered a p = 0 := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p w ih =>
    have before := ih unheard.init
    unfold keepAlivesUnanswered at before ⊢
    rw [Uniq.withPrefix_snoc, List.foldl_append, before]
    cases w with
    | received r => exact (unheard r (by simp)).elim
    | sent t => simp [keepAliveForm, unheard.init.synAcked]
    | _ => rfl

/-- Without a segment of the peer, a connection is over only when it was closed. -/
theorem Unheard.closed (unheard : Unheard p) (over : ended p = true) : ∃ t c, Event.closed t c ∈ p := by
  induction p using List.reverseRecOn with
  | nil => cases over
  | append_singleton p w ih =>
    unfold ended at over ih
    rw [Uniq.withPrefix_snoc, List.any_append, Bool.or_eq_true] at over
    rcases over with before | last
    · obtain ⟨t, c, inside⟩ := ih unheard.init before
      exact ⟨t, c, List.mem_append_left _ inside⟩
    · simp only [List.any_cons, List.any_nil, Bool.or_false] at last
      cases w with
      | closed t c => exact ⟨t, c, by simp⟩
      | received r => exact (unheard r (by simp)).elim
      | sent s =>
        change awaitingRstClose p = true at last
        unfold awaitingRstClose at last
        split at last
        · rename_i r found
          exact (unheard.init r (List.mem_filter.mp (List.mem_of_getLast? found)).1).elim
        · cases last
      | _ => cases last

private theorem mem_of_prefixes {pe : List (Entry Message) × Entry Message} (member : pe ∈ prefixes tr) : pe.2 ∈ tr := by
  induction tr using List.reverseRecOn with
  | nil => cases member
  | append_singleton pre e ih =>
    rw [prefixes_append_singleton] at member
    rcases List.mem_append.mp member with before | last
    · exact List.mem_append_left _ (ih before)
    · rw [List.mem_singleton.mp last]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- The clock of a stall starts at an entry of the record. -/
theorem stalled_from_entry {y : UInt32} {f : Nat} (stalled : stalledSince a tr y = some f) : ∃ e ∈ tr, e.time = f := by
  unfold stalledSince at stalled
  refine List.foldlRecOn (motive := fun acc => ∀ f, acc = some f → ∃ e ∈ tr, e.time = f) _ _ (by simp) ?_ f stalled
  rintro acc known ⟨pre, e⟩ member f found
  have inside := mem_of_prefixes member
  cases acc <;> grind [Entry.time]

theorem deferred_from_entry {d : DeferredSend} (origin : deferredRtoOrigin a tr = some d) : ∃ e ∈ tr, e.time = d.time := by
  unfold deferredRtoOrigin at origin
  refine List.foldlRecOn (motive := fun acc => ∀ d, acc = some d → ∃ e ∈ tr, e.time = d.time) _ _ (by simp) ?_ d origin
  rintro acc known ⟨pre, e⟩ member d found
  have inside := mem_of_prefixes member
  cases acc <;> grind [Entry.time]

theorem rtoStall_from_entry (unheard : Unheard (proj tr)) {y : UInt32} {f : Nat} (stalled : rtoStallSince a tr y = some f) :
    ∃ e ∈ tr, e.time = f := by
  unfold rtoStallSince zeroWindowRegime at stalled
  simp only [unheard.synAcked, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ordinaryRtoStallSince, Option.or_eq_some_iff,
    Option.map_eq_some_iff, Option.filter_eq_some_iff] at stalled
  rcases stalled with ⟨d, ⟨found, -⟩, rfl⟩ | ⟨-, found⟩
  · exact deferred_from_entry found
  · exact stalled_from_entry found

/-- R2 is three minutes, for a SYN and for data, while no call sets it. -/
theorem r2_from_entry (alone : ∀ e ∈ tr, Alone e) {y : UInt32} {t : Nat} {r2 : Threshold}
    (limit : (thresholds tcpEndpointConfig a tr y).2 = some r2) (hit : reached a tr y t r2 = true) :
    ∃ e ∈ tr, e.time + 180000 ≤ t := by
  have unset : r2Now tcpEndpointConfig tr = some (.elapsed 180000) := by
    change (lastCall tr _).getD _ = _
    unfold Option.getD
    split
    · rename_i found
      obtain ⟨_, c, inside, read⟩ := Uniq.lastCall_some found
      have := (alone _ inside).2.2.2
      cases c <;> first | exact (this _ rfl).elim | cases read
    · rfl
  obtain ⟨ms, least, rfl⟩ : ∃ ms, 180000 ≤ ms ∧ r2 = .timeoutsAndElapsed 4 ms := by
    unfold thresholds at limit
    rw [unset] at limit
    dsimp only at limit
    split at limit <;> exact ⟨_, by decide, (Option.some.inj limit).symm⟩
  simp only [reached, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hit
  obtain ⟨-, f, stalled, late⟩ := hit
  obtain ⟨e, inside, rfl⟩ := rtoStall_from_entry (unheard_of_alone alone) stalled
  exact ⟨e, inside, (Nat.add_le_add_left least _).trans late⟩

/-- **A connection that hears nothing ends by a timeout alone**, three minutes after one of its entries, or when the time
that the program set for it has passed since one. An ICMP error can end it too: `over_unheard` (UnheardOver.lean). -/
theorem closed_alone {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool} {pre post : List (Entry Message)} {t : Nat}
    {c : CloseCause}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a (pre ++ .wire (.closed t c) :: post) false
      staleOffer handedOff cookie)
    (alone : ∀ e ∈ pre, Alone e) (soft : ∀ passive, c ≠ .hardIcmp passive) :
    c = .timeout ∧ ∃ e ∈ pre, e.time + 180000 ≤ t ∨ ∃ ms, userTimeoutNow pre = some ms ∧ e.time + ms ≤ t := by
  have here : (pre ++ .wire (.closed t c) :: post)[pre.length]? = some (.wire (.closed t c)) := by simp
  have cut : (pre ++ .wire (.closed t c) :: post).take pre.length = pre := List.take_left ..
  have cutAt {j : Nat} (inside : j ≤ pre.length) : (pre ++ .wire (.closed t c) :: post).take j = pre.take j :=
    List.take_append_of_le_length inside
  have old {j : Nat} {e : Entry Message} (inside : j < pre.length)
      (found : (pre ++ .wire (.closed t c) :: post)[j]? = some e) : Alone e := by
    rw [List.getElem?_append_left inside] at found
    exact alone e (List.mem_of_getElem? found)
  have unheard := unheard_of_alone alone
  have close : CloseOk a (proj pre) t c := by
    have event : (proj pre, Event.closed t c) ∈ withPrefix (proj (pre ++ .wire (.closed t c) :: post)) := by
      rw [show proj (pre ++ .wire (.closed t c) :: post) = proj pre ++ Event.closed t c :: proj post by
        simp [proj, Entry.event?]]
      exact Uniq.mem_withPrefix_split _ _ _
    obtain ⟨_, _, _, _, _, _, close⟩ := trace.valid_trace.event_ok event
    exact close
  have times := trace.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, timeouts, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, aborts, _, calls, _, _, _, _, _, _, _, orphans⟩ := trace
  have noTimeWait : timeWait a (proj pre) = false := by unfold timeWait; rw [unheard.peerFin]; simp
  cases c with
  | timeout =>
    refine ⟨rfl, ?_⟩
    rcases timeouts pre.length t _ (.inl rfl) here with
      ⟨j, te, y, r2, response, expired, _, _, limit, hit, _⟩ | ⟨_, _, ms, y, f, set, _, _, stalled, late⟩ | ⟨_, _, _, two, _⟩
    · have before := lt_of_inResponse response
      rw [cutAt before] at limit hit
      obtain ⟨e, inside, late⟩ := r2_from_entry (fun e member => alone e (List.mem_of_mem_take member)) limit hit
      exact ⟨e, List.mem_of_mem_take inside, .inl (late.trans (times _ _ before _ _ expired here))⟩
    · rw [cut] at set stalled
      obtain ⟨e, inside, rfl⟩ := stalled_from_entry stalled
      exact ⟨e, inside, .inr ⟨ms, set, late⟩⟩
    · rw [cut, unheard.keepAlives] at two; omega
  | toListenTimeout =>
    change relistens a (proj pre) = true at close
    unfold relistens phase at close
    rw [unheard.peerSyn] at close
    grind
  | orphanExpired =>
    obtain ⟨_, _, _, _, _, response, _, lt, released, _⟩ := orphans pre.length t here
    exact ((old (lt.trans (lt_of_inResponse response)) released).2.1 rfl).elim
  | finished => have := close.1; unfold lastAck at this; rw [unheard.peerFin] at this; simp at this
  | timeWaitDone => exact absurd (noTimeWait.symm.trans close.1) (by decide)
  | handOff => exact absurd (noTimeWait.symm.trans close) (by decide)
  | hardIcmp passive => exact (soft passive rfl).elim
  | userClose =>
    obtain ⟨j, _, place, found, _⟩ := calls.1 _ _ here
    exact ((old (by omega) found).1 rfl).elim
  | abort =>
    rcases aborts pre.length t here with
      ⟨j, inside, _, found⟩ | ⟨j, inside, _, _, _, found, _⟩ | ⟨j, inside, _, _, found, _⟩ | ⟨j, inside, _, found, _⟩ |
      ⟨j, inside, _, found⟩ | ⟨j, response, _, _, found, _⟩ | ⟨_, _, j, _, response, _, _, _, _, two, _⟩
    · exact ((old inside found).2.2.1 rfl).elim
    · exact (old inside found).elim
    · exact (old inside found).elim
    · exact ((old inside found).1 rfl).elim
    · exact (old inside found).elim
    · exact (old (lt_of_inResponse response) found).elim
    · rw [cutAt (lt_of_inResponse response).le,
        (unheard_of_alone fun e member => alone e (List.mem_of_mem_take member)).keepAlives] at two
      omega

/-- **When the connection of a record that hears nothing is over**, it timed out: `closed_alone` of the entry that ended it. -/
theorem over_alone {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a tr false staleOffer handedOff cookie)
    (alone : ∀ e ∈ tr, Alone e) (soft : ∀ t passive, .wire (.closed t (.hardIcmp passive)) ∉ tr)
    (over : ended (proj tr) = true) :
    ∃ pre t post, tr = pre ++ .wire (.closed t .timeout) :: post ∧
      ∃ e ∈ pre, e.time + 180000 ≤ t ∨ ∃ ms, userTimeoutNow pre = some ms ∧ e.time + ms ≤ t := by
  obtain ⟨t, c, closed⟩ := (unheard_of_alone alone).closed over
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp closed
  obtain rfl : e = .wire (.closed t c) := by
    cases e with
    | wire w => rw [Option.some.inj read]
    | user _ call => cases call <;> cases read
    | _ => cases read
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem inside
  obtain ⟨rfl, cause⟩ := closed_alone trace (fun e member => alone e (List.mem_append_left _ member))
    fun passive same => soft t passive (same ▸ inside)
  exact ⟨pre, t, post, rfl, cause⟩

end TcpTop
