import RfcFormTcpHeldEveryReading
import RfcFormTcpHost.Facts2
import TcpLayer.Lemmas.Cookie.OwnRebuilt
import TcpLayer.Top.Calls.RecordPlaces
import TcpLayer.Top.Join.UnopenedTrace

/-! # A record with no OPEN holds nothing and never ends

The host rules hand a record no segment and no error unless it holds a connection or
listens (`Holds`), so the first connection log of a record with no OPEN, no setting and no
call that gives it up keeps to `Idle` (`TcpLayerTopJoin.no_send_of_idle`,
`no_close_of_idle`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message : Type}

theorem entries_append (l m : List (Ev Message)) : entries (l ++ m) = entries l ++ entries m := by
  induction l with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [entries, ih]

section Reading

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {log : List (HostEv Message)}
  {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat} {c : Inc Message}

/-- The connection log that a place of a record is in is the one that the record is in just before it. -/
theorem incAt_of_current {zs : List (Inc Message)} {k : Nat} {c d : Inc Message} {evs : List (Ev Message)}
    (now_ : current zs k = some (c, evs)) (in_ : incAt zs k = some d) : d = c := by
  fun_induction current zs k <;> grind [incAt]

/-- Where the host log has an event of its own of a connection log, for its pair, and what the record holds just before
it. -/
theorem place_of_own (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (inside : nm ∈ names log)
    (member : c ∈ cs nm) {k : Nat} {e : Ev Message} (own : c.own[k]? = some e) :
    ∃ i x, log[i]? = some (.conn nm x) ∧ x.ev = e ∧ x ∈ subLog nm log ∧
      TagOk c.pair x ∧
      current (cs nm) (subLog nm (log.take i)).length = some (c, c.carried ++ c.own.take k) := by
  obtain ⟨before, after, split⟩ := List.append_of_mem member
  have record := reads.1 nm inside
  obtain ⟨i, x, is, ⟨atLog, -⟩, count⟩ := TcpTop.place_in_log record.ownEvents split own
  obtain ⟨d, in_, tag⟩ := record.tagAt (TcpTop.in_record atLog)
  have now_ := PrivateHelpers.current_append_add before after c k (List.getElem?_eq_some_iff.mp own).1
  rw [foldl_own_length_eq, Nat.zero_add, ← split, ← count] at now_
  obtain rfl := incAt_of_current now_ in_
  exact ⟨i, x, atLog, is, List.mem_of_getElem? (TcpTop.in_record atLog), tag, now_⟩

/-- A record holds nothing in a connection log with no segment and no OPEN. -/
theorem holds_nothing {evs : List (Ev Message)} {pre : List (HostEv Message)}
    (now_ : current (cs nm) (subLog nm pre).length = some (c, evs)) (none_ : NoSegments (proj (entries evs)))
    (unopened : (entries evs).any Entry.openCall = false) : ∀ w, ¬ Holds cs pre nm w := by
  have state : recordAt cs pre nm = ⟨[], []⟩ := by
    unfold recordAt stateOf
    rw [now_]
    dsimp only
    rw [phase_of_noSegments none_]
    unfold listens activeOpen
    rw [lastCall_of_unopened unopened (fun c b read => by cases c <;> first | rfl | cases read),
      lastCall_of_unopened unopened (fun c b read => by cases c <;> first | rfl | cases read)]
    exact ite_self _
  intro w holds
  unfold Holds at holds
  rw [state] at holds
  cases w <;> first | exact holds | cases holds

/-- A connection log with no segment and no active OPEN holds no pair. -/
theorem holds_no_pair {evs : List (Ev Message)} {pre : List (HostEv Message)}
    (now_ : current (cs nm) (subLog nm pre).length = some (c, evs)) (none_ : NoSegments (proj (entries evs)))
    (passive : activeOpen evs = false) : (recordAt cs pre nm).tcbs = [] := by
  unfold recordAt stateOf
  rw [now_]
  dsimp only
  rw [phase_of_noSegments none_, passive]
  grind

/-- A log where the last OPEN is active has an active OPEN. -/
theorem active_mem {es : List (Entry Message)} (active : openedActively es = true) :
    ∃ t here b route, Entry.user t (.openActive here b route) ∈ es := by
  obtain ⟨t, call, inside, read⟩ := Uniq.lastCall_some (beq_iff_eq.mp active)
  cases call <;> first | exact ⟨_, _, _, _, inside⟩ | cases read

/-- **What starts a connection that no active OPEN started.** While it has no active OPEN, a connection log that carries no
segment gets none, unless it takes a SYN: then it has a passive OPEN, and its record heard a segment of its pair with a specified
source. -/
theorem noSegments_until (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) (member : c ∈ cs nm) (carried : NoSegments (proj (entries c.carried)))
    (k : Nat) (passive : ∀ t here b route, Entry.user t (.openActive here b route) ∉ entries (c.carried ++ c.own.take k))
    (never : (entries (c.carried ++ c.own.take k)).any Entry.openCall = true →
      ∀ r, .received r ∈ proj (entries (c.carried ++ c.own.take k)) → r.d.action = .process → r.seg.isSyn = true →
      ∀ x ∈ subLog nm log, ∀ y m, x.pair = some c.pair → x.ev = .entry (.received y m) → y.arrival.sourceUnspecified = true) :
    NoSegments (proj (entries (c.carried ++ c.own.take k))) := by
  induction k with
  | zero => rwa [List.take_zero, List.append_nil]
  | succ k ih =>
    rw [List.take_add_one, ← List.append_assoc, entries_append] at passive never
    simp only [List.any_append, Bool.or_eq_true, SendStream.proj_append] at never
    have none_ := ih (fun _ _ _ _ there => passive _ _ _ _ (List.mem_append_left _ there)) fun opened r there =>
      never (.inl opened) r (List.mem_append_left _ there)
    cases own : c.own[k]? with
    | none => rwa [List.take_add_one, own, Option.toList_none, List.append_nil]
    | some ev =>
      have cut : c.log = (c.carried ++ c.own.take k) ++ [ev] ++ c.own.drop (k + 1) := by
        rw [List.append_assoc c.carried, ← Option.toList_some, ← own, ← List.take_add_one, List.append_assoc,
          List.take_append_drop]
        rfl
      obtain ⟨net, -, -, trace⟩ := (reads.1 nm inside).2.2.2.2.2.2.2.2 c member
      rw [cut, entries_append, entries_append] at trace
      have inactive : openedActively (entries (c.carried ++ c.own.take k)) = false := Bool.eq_false_iff.mpr fun active =>
        let ⟨_, _, _, _, there⟩ := active_mem active
        passive _ _ _ _ (List.mem_append_left _ there)
      obtain ⟨i, x, atLog, is, onRecord, ⟨-, paired, -⟩, now_⟩ := place_of_own reads inside member own
      rw [is] at paired
      have opened : ∀ {l}, Holds cs (log.take i) nm (.listen l) →
          (entries (c.carried ++ c.own.take k)).any Entry.openCall = true := fun holds =>
        Bool.of_not_eq_false fun none_open => holds_nothing now_ none_ none_open _ holds
      have rule := reads.2.1 i _ atLog
      rw [List.take_add_one, own, Option.toList_some, ← List.append_assoc, entries_append]
      unfold proj
      rw [List.filterMap_append]
      intro w new segment
      refine (List.mem_append.mp new).elim (fun old => none_ w old segment) fun new => ?_
      obtain ⟨e, isEv, read⟩ := List.mem_filterMap.mp new
      have single : entries [ev] = [e] := by
        cases ev <;> first | (obtain rfl := List.mem_singleton.mp isEv; rfl) | cases isEv
      rw [single, List.append_assoc] at trace
      rw [own, Option.toList_some, single] at never
      cases e with
      | sent y m => exact no_send_of_noSegments trace none_ inactive y m rfl
      | received r m =>
        cases ev with
        | entry =>
          cases List.mem_singleton.mp isEv
          have pair := paired rfl
          simp only [EvOk, is, pair] at rule
          obtain ⟨w, -, holds, heard⟩ := rule
          cases w with
          | tcb => cases (holds_no_pair now_ none_ inactive).symm.trans holds
          | listen l =>
            obtain ⟨⟨taken, opens⟩, -⟩ := heard l rfl
            have := never (.inl (opened holds)) r (by simp [proj, Entry.event?]) taken opens.2.2.2.2.1 x onRecord r m pair is
            grind [ListenOpens, discardsSyn]
          | _ => exact holds
        | rebuilt =>
          cases List.mem_singleton.mp isEv
          obtain ⟨p, _, _, _, _, y, my, _, _, _, l, -, -, pair, -, came, -, -, -, -, holds, -, -, taken, opens, -, arrival, -⟩ :=
            reads.2.cookieOpensOk.1 i nm x r m atLog is
          have := never (.inl (opened holds)) r (by simp [proj, Entry.event?]) taken opens.2.2.2.2.1 _
            (TcpLayerCookie.mem_subLog_of_conn_mem' (List.mem_of_getElem? came)) y my (pair.symm.trans (paired rfl)) rfl
          grind [ListenOpens, discardsSyn]
        | _ => simp [entries] at isEv
      | wire v =>
        cases read
        have shape := trace.1 _ (List.mem_append_right _ List.mem_cons_self)
        rcases segment with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact shape
      | user t c => cases c <;> cases read; rcases segment with ⟨_, no⟩ | ⟨_, no⟩ <;> cases no
      | _ => cases read

/-- So a record that heard no such segment has none. -/
theorem noSegments_of_unheard (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) (member : c ∈ cs nm) (carried : NoSegments (proj (entries c.carried)))
    (k : Nat) (passive : ∀ t here b route, Entry.user t (.openActive here b route) ∉ entries (c.carried ++ c.own.take k))
    (unheard : (entries (c.carried ++ c.own.take k)).any Entry.openCall = true → ∀ x ∈ subLog nm log, ∀ r m,
      x.pair = some c.pair → x.ev = .entry (.received r m) → r.arrival.sourceUnspecified = true) :
    NoSegments (proj (entries (c.carried ++ c.own.take k))) :=
  noSegments_until reads inside member carried k passive fun opened _ _ _ _ => unheard opened

/-- A connection log with no OPEN that carries no segment has none. -/
theorem noSegments_of_unopened (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies)
    (inside : nm ∈ names log) (member : c ∈ cs nm) (carried : NoSegments (proj (entries c.carried)))
    (unopened : (entries c.log).any Entry.openCall = false) :
    ∀ k, NoSegments (proj (entries (c.carried ++ c.own.take k))) := fun k => by
  have part : (entries (c.carried ++ c.own.take k)).any Entry.openCall = false := by
    unfold Conn.log at unopened
    rw [← List.take_append_drop k c.own, ← List.append_assoc, entries_append, List.any_append, Bool.or_eq_false_iff] at unopened
    exact unopened.1
  exact noSegments_of_unheard reads inside member carried k (fun _ _ _ _ there => List.any_eq_false.mp part _ there rfl)
    fun opened => (Bool.false_ne_true (part.symm.trans opened)).elim

end Reading

/-- What the record of a name may hold if no OPEN gave the name and nothing gave it up. -/
def Unopened (e : Ev Message) : Prop :=
  e.isOpen = false ∧ ∀ x, e = .entry x → x.discards = false ∧ x.setting = false

/-- The first connection log of a record with no OPEN, whose events of one deferral lie less
than 180 seconds apart, is idle throughout. -/
theorem idle_of_unopened {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}
    (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (inside : nm ∈ names log)
    (unopened : ∀ x ∈ subLog nm log, Unopened x.ev)
    (near : ∀ x ∈ subLog nm log, ∀ y ∈ subLog nm log, ∀ f seq syn t, x.ev = .entry (.lowerDeferred f seq syn) →
      y.ev = .entry (.timerExpired t) → t < f + 180000) :
    ∃ c ∈ cs nm, ∀ e ∈ entries c.log, Idle e := by
  obtain ⟨⟨c, rest, split, fresh, uncarried⟩, -, -, -, -, -, -, -, good⟩ := reads.1 nm inside
  have member : c ∈ cs nm := split ▸ List.mem_cons_self
  refine ⟨c, member, ?_⟩
  obtain ⟨net, -, evs, trace⟩ := good c member
  have whole : c.log = c.own := by unfold Conn.log; rw [uncarried, List.nil_append]
  rw [whole, fresh] at trace
  rw [whole]
  have source : ∀ e ∈ entries c.own, (∀ x m, e ≠ .sent x m) → (∀ x m, e ≠ .received x m) →
      (∀ t b d, e ≠ .optionReset t b d) → ∃ y ∈ subLog nm log, y.ev = .entry e := by
    intro e inOwn notSent notReceived notReset
    have : .entry e ∈ c.own := by
      revert inOwn evs
      generalize c.own = l
      intro oks inside
      induction l with
      | nil => cases inside
      | cons v more ih =>
        have later := fun h => List.mem_cons_of_mem v (ih (fun v h => oks v (List.mem_cons_of_mem _ h)) h)
        cases v with
        | entry => exact (List.mem_cons.mp inside).elim (fun is => is ▸ List.mem_cons_self) later
        | dropped => exact later inside
        | reset => exact (List.mem_cons.mp inside).elim (fun is => (notReset _ _ _ is).elim) later
        | rebuilt =>
          refine (List.mem_cons.mp inside).elim (fun is => ?_) later
          subst is
          have := oks _ List.mem_cons_self
          cases e <;> first | exact (notSent _ _ rfl).elim | exact (notReceived _ _ rfl).elim | cases this
    obtain ⟨k, own⟩ := List.mem_iff_getElem?.mp this
    obtain ⟨_, y, -, is, inRecord, -⟩ := place_of_own reads inside member own
    exact ⟨y, inRecord, is⟩
  have noOpen : (entries c.own).any Entry.openCall = false := List.any_eq_false.mpr fun e inOwn opens => by
    obtain ⟨y, inRecord, is⟩ := source e inOwn (by rintro _ _ rfl; cases opens) (by rintro _ _ rfl; cases opens)
      (by rintro _ _ _ rfl; cases opens)
    have := (unopened y inRecord).1
    rw [is] at this
    cases e with
    | user t call => cases call <;> exact Bool.false_ne_true (this.symm.trans opens)
    | _ => cases opens
  have none_ := noSegments_of_unopened reads inside member (by rw [uncarried]; exact fun _ no => nomatch no) (whole ▸ noOpen)
  rw [uncarried] at none_
  suffices every : ∀ k, ∀ e ∈ entries (c.own.take k), Idle e by simpa using every c.own.length
  intro k
  induction k with
  | zero => exact fun _ no => nomatch no
  | succ k idle =>
    cases own : c.own[k]? with
    | none => rwa [List.take_add_one, own, Option.toList_none, List.append_nil]
    | some ev =>
      obtain ⟨i, x, atLog, is, inRecord, ⟨-, paired, -⟩, now_⟩ := place_of_own reads inside member own
      rw [is] at paired
      rw [uncarried, List.nil_append] at now_
      have free := holds_nothing now_ (noSegments_of_idle idle) (no_open idle)
      have rule := reads.2.1 i _ atLog
      have mine := unopened x inRecord
      rw [is] at mine
      have okEv := evs ev (List.mem_of_getElem? own)
      have sub : ∀ e ∈ entries (c.own.take k), e ∈ entries c.own := fun e old => by
        rw [← List.take_append_drop k c.own, entries_append]; exact List.mem_append_left _ old
      have nearAt : ∀ f seq syn t, Entry.lowerDeferred f seq syn ∈ entries (c.own.take k) →
          Entry.timerExpired t ∈ entries (c.own.take k) → t < f + 180000 := by
        intro f seq syn t first second
        obtain ⟨y, inY, readY⟩ := source _ (sub _ first) (by simp) (by simp) (by simp)
        obtain ⟨z, inZ, readZ⟩ := source _ (sub _ second) (by simp) (by simp) (by simp)
        exact near y inY z inZ f seq syn t readY readZ
      intro e new
      have segless : ∀ w, e.event? = some w → ¬ Uniq.IsSegment w := fun w read =>
        none_ (k + 1) w (List.mem_filterMap.mpr ⟨e, new, read⟩)
      rw [List.take_add_one, own, Option.toList_some, entries_append] at new
      refine (List.mem_append.mp new).elim (idle e) fun new => ?_
      cases ev with
      | entry v =>
        obtain rfl := List.mem_singleton.mp new
        cases e with
        | sent => exact (segless _ rfl (.inl ⟨_, rfl⟩)).elim
        | received => exact (segless _ rfl (.inr ⟨_, rfl⟩)).elim
        | icmp t err =>
          simp only [EvOk, is] at rule
          obtain ⟨p, -, -, holds, -⟩ := rule
          exact (free _ holds).elim
        | optionReset => cases okEv
        | reclaimed t => cases (mine.2 _ rfl).1
        | wire w =>
          cases w with
          | closed t cause =>
            have cut : c.own = c.own.take k ++ [.entry (.wire (.closed t cause))] ++ c.own.drop (k + 1) := by
              rw [← Option.toList_some, ← own, ← List.take_add_one, List.take_append_drop]
            rw [cut, entries_append, entries_append, List.append_assoc] at trace
            exact (no_close_of_idle trace idle nearAt t cause rfl).elim
          | sent => exact (segless _ rfl (.inl ⟨_, rfl⟩)).elim
          | received => exact (segless _ rfl (.inr ⟨_, rfl⟩)).elim
          | _ => trivial
        | user t call =>
          obtain ⟨gone, set⟩ := mine.2 _ rfl
          refine ⟨set, ?_, ?_, ?_⟩
          · have := mine.1; cases call <;> first | rfl | cases this
          · rintro rfl; cases gone
          · rintro rfl; cases gone
        | _ => trivial
      | dropped => cases new
      | reset t s d =>
        simp only [EvOk, is, paired rfl] at rule
        exact (free _ rule).elim
      | rebuilt v =>
        obtain rfl := List.mem_singleton.mp new
        cases e with
        | sent => exact (segless _ rfl (.inl ⟨_, rfl⟩)).elim
        | received => exact (segless _ rfl (.inr ⟨_, rfl⟩)).elim
        | _ => cases okEv

#print axioms idle_of_unopened

end TcpLayerTopJoin
