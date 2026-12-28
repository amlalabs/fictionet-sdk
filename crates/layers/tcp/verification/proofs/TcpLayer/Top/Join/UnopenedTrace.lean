import RfcFormTcp.Theorems
import RfcFormTcpReading
import RfcFormTcpUniqAcks
import RfcFormTcpHeldListen

/-! # A connection that no OPEN started neither sends nor ends

The endpoint rules on a connection log with no OPEN, no setting, no call that gives the
record up, and nothing from IP: no segment is sent, and no `closed` entry is allowed. A
segment the layer below deferred can arm the retransmission clock even there, so the entries
also have to lie less than R2 (`tcpEndpointConfig`, 180 seconds) apart. -/

open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message : Type}

/-- An entry a connection that no OPEN started may hold: nothing sent, received or ended, no
call that opens it, sets it or gives it up. -/
def Idle : Entry Message → Prop
  | .sent .. | .received .. | .icmp .. | .optionReset .. | .reclaimed _ => False
  | .wire (.closed ..) | .wire (.sent _) | .wire (.received _) => False
  | .user _ c => c.isSetting = false ∧ (Entry.user (Message := Message) 0 c).openCall = false ∧
      c ≠ .abort ∧ c ≠ .release
  | _ => True

variable {a : Agreed} {tr : List (Entry Message)}

/-- A protocol event of such a connection. -/
def IdleEvent : Event → Prop
  | .sent _ | .received _ | .closed .. => False
  | _ => True

theorem idle_events (idle : ∀ e ∈ tr, Idle e) : ∀ w ∈ proj tr, IdleEvent w := by
  intro w member
  obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp member
  have quiet := idle e inside
  cases e with
  | wire w' => obtain rfl := Option.some.inj read; cases w' <;> trivial
  | user t c => cases c <;> first | (cases read; done) | (cases read; trivial)
  | sent | received => cases quiet
  | _ => cases read

/-! ## A log with no segment -/

/-- No segment was sent or received. -/
abbrev NoSegments (p : List Event) : Prop := ∀ w ∈ p, ¬ Uniq.IsSegment w

theorem noSegments_of_idle (idle : ∀ e ∈ tr, Idle e) : NoSegments (proj tr) := by
  rintro w member (⟨x, rfl⟩ | ⟨r, rfl⟩) <;> exact idle_events idle _ member

variable {p : List Event}

theorem txs_of_noSegments (quiet : NoSegments p) : txs p = [] :=
  List.filterMap_eq_nil_iff.mpr fun w member => by
    cases w <;> first | rfl | exact (quiet _ member (.inl ⟨_, rfl⟩)).elim

theorem rxs_of_noSegments (quiet : NoSegments p) : rxs p = [] :=
  List.filterMap_eq_nil_iff.mpr fun w member => by
    cases w <;> first | rfl | exact (quiet _ member (.inr ⟨_, rfl⟩)).elim

/-- A fold over the events of such a log that no event moves. -/
private theorem fold_noSegments {State : Type} (quiet : NoSegments p) (step : State → List Event × Event → State)
    (start : State) (still : ∀ acc w, ¬ Uniq.IsSegment w → step start (acc, w) = start) :
    (withPrefix p).foldl step start = start := by
  unfold withPrefix
  suffices every : ∀ acc, (withPrefixAux acc p).foldl step start = start from every []
  induction p with
  | nil => intro _; rfl
  | cons w rest ih =>
    intro acc
    rw [withPrefixAux, List.foldl_cons, still acc w (quiet w (List.mem_cons_self ..))]
    exact ih (fun x inside => quiet x (List.mem_cons_of_mem _ inside)) _

private theorem mem_of_withPrefix {p : List Event} {pe : List Event × Event}
    (member : pe ∈ withPrefix p) : pe.2 ∈ p := by
  have every : ∀ (p acc : List Event), pe ∈ withPrefixAux acc p → pe.2 ∈ p := by
    intro p
    induction p with
    | nil => intro _ found; cases found
    | cons w rest ih =>
      intro acc found
      rcases List.mem_cons.mp found with rfl | later
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ later)
  exact every p [] member

theorem ended_of_idle (idle : ∀ e ∈ tr, Idle e) : ended (proj tr) = false := by
  unfold ended
  rw [List.any_eq_false]
  rintro ⟨pre, w⟩ inside
  have quiet := idle_events idle w (mem_of_withPrefix inside)
  cases w <;> first | exact quiet.elim | exact Bool.false_ne_true

theorem peerSyn_of_noSegments (quiet : NoSegments p) : peerSyn p = none := by
  unfold peerSyn; rw [rxs_of_noSegments quiet]; rfl

theorem phase_of_noSegments (quiet : NoSegments p) : phase a p = .start := by
  have none_ := txs_of_noSegments quiet
  unfold phase ourSyns
  rw [Uniq.established_false_of_txs_nil a _ none_, peerSyn_of_noSegments quiet, none_]
  rfl

theorem outstanding_of_noSegments (quiet : NoSegments p) (y : UInt32) : outstanding (sndState a p) y = false := by
  unfold outstanding
  rw [(Uniq.sndState_synAcked_of_txs_nil a _ (txs_of_noSegments quiet)).1]; rfl

theorem owed_of_noSegments (quiet : NoSegments p) : owedReplies a p = [] :=
  fold_noSegments quiet _ _ fun _ w none_ => by
    cases w <;> first | rfl | exact (none_ (.inl ⟨_, rfl⟩)).elim | exact (none_ (.inr ⟨_, rfl⟩)).elim

theorem keepAlives_of_idle (idle : ∀ e ∈ tr, Idle e) : keepAlivesUnanswered a tr = 0 := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    have before := ih fun e there => idle e (List.mem_append_left _ there)
    have here := idle e (by simp)
    unfold keepAlivesUnanswered at before ⊢
    rw [prefixes_append_singleton, List.foldl_append, before]
    cases e with
    | sent | received => cases here
    | _ => rfl

/-- No window is known before our SYN is acknowledged, so none is closed. -/
theorem windowWaits_of_idle (idle : ∀ e ∈ tr, Idle e) : windowWaits a tr = false := by
  simp [windowWaits, zeroWindowRegime,
    (Uniq.sndState_synAcked_of_txs_nil a _ (txs_of_noSegments (noSegments_of_idle idle))).2]

theorem rcvdData_of_noSegments (quiet : NoSegments p) : rcvdData a p = 0 := by
  unfold rcvdData
  refine List.sum_eq_zero fun n member => ?_
  obtain ⟨⟨pre, w⟩, inside, rfl⟩ := List.mem_map.mp member
  have none_ := quiet w (mem_of_withPrefix inside)
  cases w <;> first | rfl | exact (none_ (.inr ⟨_, rfl⟩)).elim

/-- The clock of a first segment the layer below deferred starts at that entry. -/
theorem stall_of_idle (idle : ∀ e ∈ tr, Idle e) {y : UInt32} {f : Nat}
    (stalled : rtoStallSince a tr y = some f) : ∃ seq syn, Entry.lowerDeferred f seq syn ∈ tr := by
  have origin : ∀ (l : List (Entry Message)) d, deferredRtoOrigin a l = some d →
      ∃ seq syn, Entry.lowerDeferred d.time seq syn ∈ l ∨ ∃ r m, Entry.received r m ∈ l := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro d found; cases found
    | append_singleton pre e ih =>
      intro d found
      unfold deferredRtoOrigin at found ih
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at found
      have old : ∀ d, (prefixes pre).foldl _ none = some d → _ := ih
      cases e with
      | received r m => exact ⟨0, false, .inr ⟨r, m, by simp⟩⟩
      | lowerDeferred t seq syn =>
        dsimp only at found
        split at found
        · next origin was =>
          cases found
          obtain ⟨seq, syn, inside | ⟨r, m, inside⟩⟩ := ih origin was
          · exact ⟨seq, syn, .inl (by simp [inside])⟩
          · exact ⟨seq, syn, .inr ⟨r, m, by simp [inside]⟩⟩
        · split at found
          · cases found; exact ⟨seq, syn, .inl (by simp)⟩
          · cases found
      | sent x more =>
        dsimp only at found
        split at found
        · cases found
        · obtain ⟨seq, syn, inside | ⟨r, m, inside⟩⟩ := ih d found
          · exact ⟨seq, syn, .inl (by simp [inside])⟩
          · exact ⟨seq, syn, .inr ⟨r, m, by simp [inside]⟩⟩
      | wire w =>
        cases w with
        | closed => cases found
        | _ =>
          obtain ⟨seq, syn, inside | ⟨r, m, inside⟩⟩ := ih d found
          · exact ⟨seq, syn, .inl (by simp [inside])⟩
          · exact ⟨seq, syn, .inr ⟨r, m, by simp [inside]⟩⟩
      | _ =>
        obtain ⟨seq, syn, inside | ⟨r, m, inside⟩⟩ := ih d found
        · exact ⟨seq, syn, .inl (by simp [inside])⟩
        · exact ⟨seq, syn, .inr ⟨r, m, by simp [inside]⟩⟩
  have still : stalledSince a tr y = none := by
    clear stalled origin
    induction tr using List.reverseRecOn with
    | nil => rfl
    | append_singleton pre e ih =>
      have before := ih fun x inside => idle x (List.mem_append_left _ inside)
      have dry := outstanding_of_noSegments (a := a) (noSegments_of_idle idle) y
      have quiet := idle e (by simp)
      unfold stalledSince at before ⊢
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, before]
      cases e with
      | sent | received => cases quiet
      | _ => dsimp only; rw [dry]; rfl
  unfold rtoStallSince zeroWindowRegime at stalled
  rw [(Uniq.sndState_synAcked_of_txs_nil a _ (txs_of_noSegments (noSegments_of_idle idle))).2] at stalled
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ordinaryRtoStallSince, still, Option.or_none,
    Option.map_eq_some_iff, Option.filter_eq_some_iff] at stalled
  obtain ⟨d, ⟨found, _⟩, rfl⟩ := stalled
  obtain ⟨seq, syn, inside | ⟨r, m, inside⟩⟩ := origin tr d found
  · exact ⟨seq, syn, inside⟩
  · exact (idle _ inside).elim

/-- A connection that did nothing has the settings that it started with. -/
theorem settings_of_idle (idle : ∀ e ∈ tr, Idle e) (start : Settings) : Settings.read start tr = start := by
  refine Settings.read_of_noSettings _ _ fun e member => ?_
  have quiet := idle e member
  cases e with
  | user t c => exact quiet.1
  | _ => rfl

/-- R2 needs 180 seconds of stall on a connection with no setting. -/
theorem r2_of_idle (idle : ∀ e ∈ tr, Idle e) {y : UInt32} {t : Nat} {r2 : Threshold}
    (limit : (thresholds tcpEndpointConfig a tr y).2 = some r2) (hit : reached a tr y t r2 = true) :
    ∃ f seq syn, Entry.lowerDeferred f seq syn ∈ tr ∧ f + 180000 ≤ t := by
  obtain ⟨ms, long, rfl⟩ : ∃ ms, 180000 ≤ ms ∧ r2 = .timeoutsAndElapsed 4 ms := by
    unfold thresholds at limit
    have now_ : r2Now tcpEndpointConfig tr = tcpEndpointConfig.r2 := by
      unfold r2Now settingsNow
      rw [settings_of_idle idle]
    rw [now_] at limit
    dsimp only at limit
    split at limit <;> exact ⟨_, by decide, (Option.some.inj limit).symm⟩
  simp only [reached, Bool.and_eq_true] at hit
  cases stalled : rtoStallSince a tr y with
  | none => rw [stalled] at hit; cases hit.2
  | some f =>
    rw [stalled] at hit
    obtain ⟨seq, syn, inside⟩ := stall_of_idle idle stalled
    exact ⟨f, seq, syn, inside, (Nat.add_le_add_left long f).trans (of_decide_eq_true hit.2)⟩

/-- In a log with no OPEN, no call reads as one. -/
theorem lastCall_of_unopened (unopened : tr.any Entry.openCall = false) {f : UserCall → Option Bool}
    (reads : ∀ c b, f c = some b → (Entry.user (Message := Message) 0 c).openCall = true) : lastCall tr f = none := by
  by_contra some_
  obtain ⟨b, last⟩ := Option.ne_none_iff_exists'.mp some_
  obtain ⟨t, c, inside, read⟩ := Uniq.lastCall_some last
  have := reads c b read
  exact List.any_eq_false.mp unopened _ inside (by cases c <;> exact this)

section step

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tolPpm : Nat}
  {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
  {pre post : List (Entry Message)} {e : Entry Message}

theorem no_open (idle : ∀ e ∈ pre, Idle e) : pre.any Entry.openCall = false := by
  rw [List.any_eq_false]
  intro e inside
  have quiet := idle e inside
  cases e with
  | user t c => cases c <;> first | exact Bool.false_ne_true | cases quiet.2.1
  | _ => exact Bool.false_ne_true

/-- With no segment and no active OPEN so far, none is sent. -/
theorem no_send_of_noSegments {reopened : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a (pre ++ e :: post) reopened
      staleOffer handedOff cookie)
    (quiet : NoSegments (proj pre)) (passive : openedActively pre = false) : ∀ x m, e ≠ .sent x m := by
  rintro x m rfl
  have inside : (pre, Entry.sent x m) ∈ prefixes (pre ++ .sent x m :: post) := Uniq.mem_prefixes_split _ _ _
  have event : (proj pre, Event.sent x) ∈ withPrefix (proj (pre ++ .sent x m :: post)) := by
    rw [show proj (pre ++ .sent x m :: post) = proj pre ++ Event.sent x :: proj post by simp [proj, Entry.event?]]
    exact Uniq.mem_withPrefix_split _ _ _
  have rules := (trace.valid_trace.event_ok event).sent_rules
  obtain ⟨_, _, replies, _, _, synAck, plain, _⟩ := rules
  have still : synced a (proj pre) = false := by unfold synced; rw [phase_of_noSegments quiet]
  rw [owed_of_noSegments quiet] at replies
  have notReset : x.seg.header.flags.rst = false := by
    rw [Bool.eq_false_iff]
    intro reset
    have may := (replies reset).1
    unfold abortMayRst at may
    rw [still] at may
    cases may
  cases syn : x.seg.header.flags.syn with
  | false => have := (plain syn notReset).1; rw [still] at this; cases this
  | true =>
    cases ack : x.seg.header.flags.ack with
    | true => have := (synAck syn ack).1; rw [peerSyn_of_noSegments quiet] at this; cases this
    | false =>
      have opened := trace.syn_requires_open _ inside (by simp [Segment.isInitialSyn, syn, ack])
      exact Bool.false_ne_true (passive.symm.trans opened)

/-- A connection that no OPEN started does not end, unless the entries of one deferral lie
180 seconds apart. -/
theorem no_close_of_idle
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm tcpEndpointConfig a (pre ++ e :: post) false
      staleOffer handedOff cookie)
    (idle : ∀ e ∈ pre, Idle e)
    (near : ∀ f seq syn t, Entry.lowerDeferred f seq syn ∈ pre → Entry.timerExpired t ∈ pre → t < f + 180000) :
    ∀ t c, e ≠ .wire (.closed t c) := by
  rintro t c rfl
  have here : (pre ++ .wire (.closed t c) :: post)[pre.length]? = some (.wire (.closed t c)) := by simp
  have cut : (pre ++ .wire (.closed t c) :: post).take pre.length = pre := List.take_left ..
  have old : ∀ {j x}, j < pre.length → (pre ++ .wire (.closed t c) :: post)[j]? = some x → x ∈ pre := by
    intro j x inside found
    rw [List.getElem?_append_left inside] at found
    exact List.mem_of_getElem? found
  have cutAt : ∀ {j}, j ≤ pre.length → (pre ++ .wire (.closed t c) :: post).take j = pre.take j :=
    fun inside => List.take_append_of_le_length inside
  have idleAt : ∀ j, ∀ e ∈ pre.take j, Idle e := fun j e member => idle e (List.mem_of_mem_take member)
  have event : (proj pre, Event.closed t c) ∈ withPrefix (proj (pre ++ .wire (.closed t c) :: post)) := by
    rw [show proj (pre ++ .wire (.closed t c) :: post) = proj pre ++ Event.closed t c :: proj post by
      simp [proj, Entry.event?]]
    exact Uniq.mem_withPrefix_split _ _ _
  have close : CloseOk a (proj pre) t c := by
    obtain ⟨_, _, _, _, _, _, close⟩ := trace.valid_trace.event_ok event
    exact close
  have start := phase_of_noSegments (a := a) (noSegments_of_idle idle)
  have noFin : ourFinSeq (proj pre) = none :=
    Option.isSome_eq_false_iff.mp (Uniq.ourFinSeq_isSome_false_of_txs_nil _ (txs_of_noSegments (noSegments_of_idle idle))) |> Option.isNone_iff_eq_none.mp
  have noAck : ourFinAcked a (proj pre) = false := by
    unfold ourFinAcked; rw [noFin]
  have timeout : c = .timeout ∨ c = .toListenTimeout → False := by
    intro cause
    have rule : TimeoutCloseOk tcpEndpointConfig a (pre ++ .wire (.closed t c) :: post) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rule, _⟩ := trace; exact rule
    rcases rule pre.length t c cause here with
      ⟨j, te, y, r2, response, expired, _, _, limit, hit, _⟩ | ⟨_, j, _, _, response, _, waits, _⟩ |
      ⟨_, _, _, _, _, set_, _⟩ | ⟨_, waits, _⟩ | ⟨_, _, _, _, two, _⟩
    · have before := lt_of_inResponse response
      rw [cutAt before] at limit hit
      obtain ⟨f, seq, syn, inside, late⟩ := r2_of_idle (idleAt (j + 1)) limit hit
      exact absurd (near f seq syn te (List.mem_of_mem_take inside) (old before expired)) (by omega)
    · rw [cutAt (lt_of_inResponse response), windowWaits_of_idle (idleAt (j + 1))] at waits
      cases waits
    · rw [cut] at set_
      unfold userTimeoutNow at set_
      rw [settings_of_idle idle] at set_
      cases set_
    · rw [cut, windowWaits_of_idle idle] at waits
      cases waits
    · rw [cut, keepAlives_of_idle idle] at two; omega
  cases c with
  | timeout => exact timeout (.inl rfl)
  | toListenTimeout => exact timeout (.inr rfl)
  | orphanExpired =>
    change finWait2 a (proj pre) = true at close
    unfold finWait2 at close; rw [noAck] at close; simp at close
  | finished => have := close.2; rw [noAck] at this; cases this
  | timeWaitDone => have := close.1; unfold timeWait at this; rw [noAck] at this; simp at this
  | handOff =>
    change timeWait a (proj pre) = true at close
    unfold timeWait at close; rw [noAck] at close; simp at close
  | hardIcmp _ =>
    change phase a (proj pre) = .synSent ∨ phase a (proj pre) = .synReceived at close
    rw [start] at close; rcases close with bad | bad <;> cases bad
  | userClose =>
    obtain ⟨j, t', place, _, live⟩ := trace.close_call.1 _ _ here
    rw [cutAt (by omega)] at live
    unfold connectionLive at live
    rw [no_open (idleAt j)] at live
    simp at live
  | abort =>
    have rule : AbortCloseOk net (cfgOf secret) a (pre ++ .wire (.closed t .abort) :: post)
        (if (cfgOf secret).keepAliveAbortRst then some tcpEndpointConfig else none) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, rule, _⟩ := trace
      exact rule
    rcases rule pre.length t here with
      ⟨j, inside, _, found⟩ | ⟨j, inside, _, _, _, found, _⟩ | ⟨j, inside, _, _, found, _⟩ |
      ⟨j, inside, _, _, less⟩ | ⟨j, inside, _, found⟩ | ⟨j, response, _, _, found, _⟩ |
      ⟨_, _, j, _, response, _, _, _, _, two, _⟩
    · exact (idle _ (old inside found)).2.2.1 rfl
    · exact idle _ (old inside found)
    · exact idle _ (old inside found)
    · rw [cut, rcvdData_of_noSegments (noSegments_of_idle idle)] at less; omega
    · exact idle _ (old inside found)
    · exact idle _ (old (lt_of_inResponse response) found)
    · rw [cutAt (lt_of_inResponse response).le, keepAlives_of_idle (idleAt j)] at two; omega

end step

#print axioms no_send_of_noSegments
#print axioms r2_of_idle
#print axioms rcvdData_of_noSegments

end TcpLayerTopJoin
