import TcpLayer.Effect.Tcp.ArriveAnswer
import TcpLayer.Lemmas.Flow.OneConnection
import TcpLayer.Lemmas.ReceiveGives.Answer
import TcpLayer.Top.Calls.SynGoesDown
import TcpLayer.Top.Calls.ListenerNumber
import TcpLayer.Top.Calls.ListenerSynSent
import TcpLayer.Top.Calls.ListenersKept
import TcpLayer.Top.Calls.SegmentRan
import TcpLayer.Top.Join.ListenersTaken

/-! # The numbers of the connections of listeners

`micros n` is what the clock's microseconds were when the host logged its event `n`. `ListenersNumbered micros s l` of a host `s` at
the log `l`: a listener's connection that is being opened has the number that `SynNumbered` says for the SYN that it took and for
the clock then (`rows`), and so has each SYN on the record of a name that no active OPEN has (`sent`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpRowKept TcpLayerCookie
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {config' : TcpHostConfig} {s s' : Tcp M Bf Rn Rw Ow}
  {l es : List TcpSettleEv} {h xs : List LayerEvSettle} {i : Usize} {old row : conn.Conn Bf Rn} {micros : Nat → U64}
  {log more : List (HostEv Msg)} {nm : Nat} {pair : Lookup.Pair Address} {seq : UInt32}

/-- The events of a record that a call at `t` adds are of that time. Of a reset that TCP owes the form asks no time. -/
private theorem time_of_event {nm : Nat} {c : CallsEv Msg} (owes : c.OwesReset) {x : Tagged Msg}
    (inside : x ∈ subLog nm (toHostLog [c])) {e : Entry Msg} (is : e ∈ entries [x.ev]) (unsent : ∀ tx more, e ≠ .sent tx more) :
    c.time = some e.time := by
  cases c with
  | host he =>
    cases he with
    | conn n y =>
      obtain ⟨-, rfl⟩ : n = nm ∧ x = y := by simpa [toHostLog, subLog] using inside
      obtain ⟨_, _, v⟩ := x
      cases v <;> simp_all [entries, CallsEv.time, HostEv.time, Ev.time, Entry.time]
    | _ => simp [toHostLog, subLog] at inside
  | release _ _ mark | pathLimited _ _ _ _ _ _ mark | unsentSeg _ _ _ _ _ mark =>
    cases mark <;> simp only [toHostLog, subLog] at inside <;> split at inside <;> simp_all [subLog, CallsEv.time] <;>
      grind [entries, Entry.time, Event.time]
  | _ =>
    simp only [toHostLog, subLog] at inside
    first
      | cases inside
      | (split at inside <;> simp_all [CallsEv.time]
         all_goals grind [entries, Entry.time, Event.time, CallsEv.OwesReset])

private theorem times_of_call {nm t : Nat} (owes : OwedResets (project es)) (at_ : (tcpForm config key cookieKey deviceMtu).At t es) :
    ∀ e ∈ entries ((subLog nm (toHostLog (project es))).map Tagged.ev), (∀ tx more, e ≠ .sent tx more) → e.time = t :=
      fun e inside unsent => by
  obtain ⟨v, there, of_⟩ := TcpLayerReceiveGives.mem_entries.mp inside
  obtain ⟨x, logged, rfl⟩ := List.mem_map.mp there
  obtain ⟨c, member, here⟩ := mem_subLog_hostLog logged
  have time := time_of_event (owes c member) here of_ unsent
  rcases TcpLayerReceiveGives.mem_project member with base | ⟨_, _, rfl⟩
  · exact at_ _ base _ time
  · cases here

/-- A segment that a call adds to a record has the time of the call. -/
theorem received_in_call (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h) {nm t : Nat}
    (at_ : (tcpForm config key cookieKey deviceMtu).At t es) {x : Tagged Msg} (inside : x ∈ subLog nm (toHostLog (project es)))
    {rx : Rx} {more}
    (is : x.ev = .entry (.received rx more)) : rx.t = t := by
  obtain ⟨-, _, base', -⟩ := rel'
  have resets := base'.clock_inv.log_owes.resets
  rw [project_append] at resets
  exact times_of_call (List.forall_mem_append.mp resets).2 at_ (.received rx more)
    (TcpLayerTopCloseReopen.mem_entries_of_entry (is ▸ List.mem_map_of_mem (f := Tagged.ev) inside)) (by simp)

/-- A host that sends no cookies rebuilds no SYN. -/
private theorem unrebuilt [NoCookieKey cookieKey] (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat} {x : Tagged Msg}
    (inside : x ∈ subLog nm (toHostLog (project l))) (e : Entry Msg) : x.ev ≠ .rebuilt e := fun is => by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, reads, -⟩ := base.witness
  have named := mem_names_of_conn_mem (mem_of_mem_subLog inside)
  have there := List.mem_map_of_mem (f := Tagged.ev) inside
  rw [(reads.1 _ named).ownEvents, List.mem_flatten] at there
  obtain ⟨_, own, there⟩ := there
  obtain ⟨d, member, rfl⟩ := List.mem_map.mp own
  exact List.any_eq_false.mp (own_rebuilt_false_keyless reads named member) _ there (is ▸ rfl)

/-- In a call that sends nothing the record of a name has no new SYN of ours. -/
private theorem no_syn_in_call [NoCookieKey cookieKey] (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (quiet : NoneDown xs) (nm : TcpName) :
    ourSyns (ranIn (toHostLog (project es)) (tcpNameId nm)) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun seg syn => ?_
  obtain ⟨among, syn⟩ := List.mem_filter.mp syn
  obtain ⟨tx, sent, rfl⟩ := List.mem_map.mp among
  obtain ⟨event, inside, is⟩ := List.mem_filterMap.mp sent
  obtain rfl : event = .sent tx := by cases event <;> cases is; rfl
  obtain ⟨e, inside, shows⟩ := List.mem_filterMap.mp inside
  obtain ⟨v, there, of_⟩ := TcpLayerReceiveGives.mem_entries.mp inside
  obtain ⟨x, logged, rfl⟩ := List.mem_map.mp there
  have whole : x ∈ subLog (tcpNameId nm) (toHostLog (project (l ++ es))) := by
    rw [project_append, toHostLog_append, TcpLayerTopRecoverable.subLog_append]; exact List.mem_append_right _ logged
  have shape := record_shape rel' e (TcpLayerReceiveGives.mem_entries.mpr ⟨_, List.mem_map_of_mem whole, of_⟩)
  have plain := unrebuilt rel' whole
  obtain ⟨more, is⟩ : ∃ more, x.ev = .entry (.sent tx more) := by
    cases ev : x.ev with
    | rebuilt e => exact (plain e ev).elim
    | entry e' =>
      obtain rfl : e = e' := by simpa [ev, entries] using of_
      cases e with
      | wire => cases shows; exact shape.elim
      | user _ call => cases call <;> cases shows
      | sent _ more => cases shows; exact ⟨more, rfl⟩
      | _ => cases shows
    | dropped => simp [ev, entries] at of_
    | reset =>
      obtain rfl := List.mem_singleton.mp (by simpa [ev, entries] using of_)
      cases shows
  exact nomatch syn.symm.trans (no_syn_of_quiet_call before rel' quiet (mem_of_mem_subLog logged) is)

/-- In a call that takes nothing from IP no record hears a segment. -/
private theorem deaf_of_quiet [NoCookieKey cookieKey] (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (quiet : NoneHeard xs) (nm : Nat) :
    rxs (ranIn (toHostLog (project es)) nm) = [] := by
  have nothing : belows xs = [] := List.filterMap_eq_nil_iff.mpr fun x inside => by cases x <;> first | rfl | exact (quiet _ inside).elim
  have heard := heard_in_call before.below rel'.1 nm
  rw [nothing, List.countP_nil] at heard
  refine List.length_eq_zero_iff.mp (Nat.le_zero.mp ((heard_ran fun x inside => ?_).trans heard))
  have whole : x ∈ subLog nm (toHostLog (project (l ++ es))) := by
    rw [project_append, subLog_hostLog_append]; exact List.mem_append_right _ inside
  exact ⟨unrebuilt rel' whole, fun _ is => record_shape rel' _ (mem_entries (.inl is) (List.mem_map_of_mem whole))⟩

private theorem untaken_of_deaf (deaf : rxs (ranIn log nm) = []) {z : Tagged Msg} (inside : .conn nm z ∈ log) (rx : Rx) : ¬ TakenSyn rx z :=
  fun ⟨⟨_, is⟩, _⟩ => by
    have : rx ∈ rxs (ranIn log nm) := List.mem_filterMap.mpr ⟨.received rx, List.mem_filterMap.mpr
      ⟨_, mem_entries (.inl is) (List.mem_map_of_mem (mem_subLog_of_entry inside)), rfl⟩, rfl⟩
    rw [deaf] at this; cases this

/-- The last SYN that a listener took under the name `nm` gave its connection between the ends of `pair` the number `seq`. -/
def TookNumbered (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (micros : Nat → U64) (log : List (HostEv Msg)) (nm : Nat) (pair : Lookup.Pair Address) (seq : UInt32) : Prop :=
  ∃ before x after rx, log = before ++ .conn nm x :: after ∧ TakenSyn rx x ∧ (∀ z, .conn nm z ∈ after → ∀ rx, ¬ TakenSyn rx z) ∧
    SynNumbered config key cookieKey deviceMtu log nm before.length rx pair (numberClock rx.t (micros before.length)) seq

theorem TookNumbered.grows (took : TookNumbered config key cookieKey deviceMtu micros log nm pair seq)
    (sizes : SameFor (names log) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu))
    (untaken : ∀ z, .conn nm z ∈ more → ∀ rx, ¬ TakenSyn rx z) :
    TookNumbered config' key cookieKey deviceMtu micros (log ++ more) nm pair seq := by
  obtain ⟨before, x, after, rx, rfl, taken, last, number⟩ := took
  exact ⟨before, x, after ++ more, rx, by simp, taken, fun z inside => (List.mem_append.mp inside).elim (last z) (untaken z),
    number.grows sizes (List.prefix_append _ _)⟩

/-- Each SYN on the record of a name that no active OPEN has goes with the number that `TookNumbered` says. -/
def SynsNumbered (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32)
    (micros : Nat → U64) (log : List (HostEv Msg)) : Prop :=
  ∀ nm before y after tx more, log = before ++ .conn nm y :: after → y.ev = .entry (.sent tx more) →
    tx.seg.header.flags.syn = true → NotDialled log nm →
      ∃ pair, y.pair = some pair ∧ TookNumbered config key cookieKey deviceMtu micros before nm pair tx.seg.header.seq

theorem SynsNumbered.grows (sent : SynsNumbered config key cookieKey deviceMtu micros log)
    (sizes : SameFor (names log) (tcpNamedConfigOf config.receive_bytes deviceMtu)
      (tcpNamedConfigOf config'.receive_bytes deviceMtu))
    (new : ∀ nm before y after tx more', more = before ++ .conn nm y :: after → y.ev = .entry (.sent tx more') →
      tx.seg.header.flags.syn = true → NotDialled (log ++ more) nm →
        ∃ pair, y.pair = some pair ∧ TookNumbered config' key cookieKey deviceMtu micros (log ++ before) nm pair tx.seg.header.seq) :
    SynsNumbered config' key cookieKey deviceMtu micros (log ++ more) := fun nm before y after tx more' split is syn passive => by
  rcases List.append_eq_append_iff.mp split with ⟨early, rfl, rest⟩ | ⟨late, rfl, rest⟩
  · exact new nm early y after tx more' rest is syn passive
  · cases late with
    | nil => simpa using new nm [] y after tx more' rest.symm is syn passive
    | cons first late =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj rest
      obtain ⟨pair, ends, took⟩ := sent nm before y late tx more' rfl is syn fun x there => passive x (List.mem_append_left _ there)
      exact ⟨pair, ends, List.append_nil before ▸ took.grows (more := []) (sizes_of_prefix sizes (List.prefix_append _ _))
        fun _ inside => absurd inside List.not_mem_nil⟩

/-- Where an event of a record stands on the host's log. -/
private theorem split_record {x : Tagged Msg} {p r : List (Tagged Msg)} (record : subLog nm log = p ++ x :: r) :
    ∃ early late, log = early ++ .conn nm x :: late ∧ subLog nm late = r := by
  obtain ⟨i, there, count⟩ := Uniq.subLog_index (nm := nm) (L := log) (k := p.length) (x := x) (by rw [record]; simp)
  obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp there
  have split : log = log.take i ++ .conn nm x :: log.drop (i + 1) := by rw [← is, List.getElem_cons_drop, List.take_append_drop]
  refine ⟨_, _, split, ?_⟩
  rw [split, TcpLayerTopRecoverable.subLog_append, show subLog nm (.conn nm x :: log.drop (i + 1)) = x :: subLog nm (log.drop (i + 1)) by
    simp [subLog]] at record
  exact (List.cons.inj (List.append_inj record count).2).2

/-- What the numbers of the connections of listeners are, on a host that began with the memory `config`. -/
structure ListenersNumbered (mem : memory.Memory M Bf Rn Rw Ow) (config : TcpHostConfig) (key : Std.Array U8 32#usize)
    (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (micros : Nat → U64) (s : Tcp M Bf Rn Rw Ow) (l : List TcpSettleEv) : Prop where
  rows : ∀ i row, SlotSome mem s i row → Settled row ∧ (row.incarnation.opened = .Passive → Opening row →
    TookNumbered (config.after l) key cookieKey deviceMtu micros (toHostLog (project l)) (slotRecordId i row) (endsToPair row.incarnation.ends)
      (.ofNat row.incarnation.send.iss.val))
  sent : SynsNumbered (config.after l) key cookieKey deviceMtu micros (toHostLog (project l))

/-- A host with nothing on record has no connection. -/
theorem ListenersNumbered.start (rel : TcpRel mem laws config key cookieKey deviceMtu s [] h) :
    ListenersNumbered mem config key cookieKey deviceMtu micros s [] := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, inv, -⟩ := base.witness
  have closed i row (slot : SlotSome mem s i row) : row.state = .Closed := by
    by_contra open_
    exact nomatch (active_of_open inv.1 slot open_).choose_spec.1.in_names
  refine ⟨fun i row slot => ⟨fun _ => ?_, fun _ opens => ?_⟩, fun _ before _ _ _ _ split => by cases before <;> cases split⟩
  · rw [show row.incarnation.state = _ from closed i row slot]; exact ⟨nofun, nofun⟩
  · rw [Opening, show row.incarnation.state = _ from closed i row slot] at opens; exact opens.elim nofun nofun

/-- Only the clock at the events of the log counts. -/
theorem ListenersNumbered.shown_as (numbered : ListenersNumbered mem config key cookieKey deviceMtu micros s l) {micros' : Nat → U64}
    (same : ∀ n < (toHostLog (project l)).length, micros' n = micros n) :
    ListenersNumbered mem config key cookieKey deviceMtu micros' s l := by
  have took {log rest : List (HostEv Msg)} (split : toHostLog (project l) = log ++ rest) {nm pair seq}
      (took : TookNumbered (config.after l) key cookieKey deviceMtu micros log nm pair seq) :
      TookNumbered (config.after l) key cookieKey deviceMtu micros' log nm pair seq := by
    obtain ⟨before, x, after, rx, rfl, taken, last, number⟩ := took
    exact ⟨before, x, after, rx, rfl, taken, last, by rwa [same _ (by rw [split]; simp)]⟩
  exact ⟨fun i row slot => (numbered.rows i row slot).imp_right fun had passive opens => took (List.append_nil _).symm (had passive opens),
    fun nm before y after tx more split is syn passive =>
      let ⟨pair, ends, had⟩ := numbered.sent nm before y after tx more split is syn passive
      ⟨pair, ends, took split had⟩⟩

/-- A call that takes no SYN. -/
theorem ListenersNumbered.kept (numbered : ListenersNumbered mem config key cookieKey deviceMtu micros s l)
    (kept : ListenersKept mem s s') :
    ListenersNumbered mem config key cookieKey deviceMtu micros s' l := by
  refine ⟨fun i row slot => ?_, numbered.sent⟩
  obtain ⟨old, prior, connection⟩ := kept.rows i row slot
  have ⟨was, took⟩ := numbered.rows i old prior
  refine (connection was).imp_right fun late passive opens => ?_
  obtain ⟨opens, number, named⟩ := late passive opens
  simp only [numberReads, Prod.mk.injEq] at number
  obtain ⟨-, iss, -, ends, opened⟩ := number
  rw [show slotRecordId i row = slotRecordId i old by unfold slotRecordId; rw [named], iss, ends]
  exact took (opened ▸ passive) opens

/-- The log goes on and no record took a SYN. -/
private theorem ListenersNumbered.on (numbered : ListenersNumbered mem config key cookieKey deviceMtu micros s l)
    (deaf : ∀ nm, rxs (ranIn (toHostLog (project es)) nm) = [])
    (sent : SynsNumbered (config.after (l ++ es)) key cookieKey deviceMtu micros (toHostLog (project (l ++ es)))) :
    ListenersNumbered mem config key cookieKey deviceMtu micros s (l ++ es) := by
  refine ⟨fun i row slot => (numbered.rows i row slot).imp_right fun took passive opens => ?_, sent⟩
  rw [project_append, toHostLog_append]
  exact (took passive opens).grows (sameFor_after ..) fun _ => untaken_of_deaf (deaf _)

/-- A call that sends nothing puts no SYN on a record. -/
private theorem SynsNumbered.quiet (sent : SynsNumbered (config.after l) key cookieKey deviceMtu micros (toHostLog (project l)))
    (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (quiet : NoneDown xs) : SynsNumbered (config.after (l ++ es)) key cookieKey deviceMtu micros (toHostLog (project (l ++ es))) := by
  rw [project_append, toHostLog_append]
  exact sent.grows (sameFor_after ..) fun nm early y late tx more split is syn _ => nomatch syn.symm.trans
    (no_syn_of_quiet_call before rel' quiet (split ▸ List.mem_append_right _ List.mem_cons_self) is)

/-- What a call that takes nothing and sends nothing adds to the log. -/
theorem ListenersNumbered.grows (plain : cookieKey = none) (numbered : ListenersNumbered mem config key cookieKey deviceMtu micros s l)
    (before : Kept (tcpForm config key cookieKey deviceMtu) tcpReadingWithSettle l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) (h ++ xs)) (deaf : NoneHeard xs) (quiet : NoneDown xs) :
    ListenersNumbered mem config key cookieKey deviceMtu micros s (l ++ es) :=
  have : NoCookieKey cookieKey := ⟨plain⟩
  numbered.on (deaf_of_quiet before rel deaf) (numbered.sent.quiet before rel quiet)

/-- The segment that `prepare` chose goes or is refused. -/
theorem ListenersNumbered.segment (plain : cookieKey = none) (numbered : ListenersNumbered mem config key cookieKey deviceMtu micros s l)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (quiet : NoneHeard xs) (step : RowsRel mem (SegmentStep s) s s') (held : HoldersKept mem s s') (kept : ListenersKept mem s s') :
    ListenersNumbered mem config key cookieKey deviceMtu micros s' (l ++ es) := by
  have : NoCookieKey cookieKey := ⟨plain⟩
  have deaf := deaf_of_quiet rel.1 rel' quiet
  refine (numbered.kept kept).on deaf ?_
  rw [project_append, toHostLog_append]
  have sizes := sameFor_after config l es deviceMtu
  refine numbered.sent.grows sizes fun nm before y after tx more split is syn passive => ?_
  obtain ⟨i, row, slot, rfl, number, ends, was⟩ := new_syn rel rel' plain step held (deaf nm)
    (by rwa [project_append, toHostLog_append]) (mem_subLog_of_entry (split ▸ List.mem_append_right _ List.mem_cons_self)) is syn
  refine ⟨_, ends, ?_⟩
  have untaken z (inside : .conn (slotRecordId i row) z ∈ before) := untaken_of_deaf (deaf _) (split ▸ List.mem_append_left _ inside)
  rcases was with ⟨opened, state⟩ | ⟨p, x, r, tx₀, more₀, record, is₀, syn₀, ends₀, number₀, last⟩
  · exact (number ▸ (numbered.rows i row slot).2 opened (.inr state)).grows sizes untaken
  obtain ⟨early, late, whole, after₀⟩ := split_record record
  obtain ⟨_, ends₁, took⟩ := numbered.sent _ early x late tx₀ more₀ whole is₀ syn₀ fun z there => passive z (List.mem_append_left _ there)
  obtain rfl := Option.some.inj (ends₁.symm.trans (ends₀.trans ends))
  rw [whole, List.append_assoc]
  refine number₀ ▸ took.grows (sizes_of_prefix sizes (whole ▸ List.prefix_append _ _)) fun z inside rx taken => ?_
  rcases List.mem_append.mp inside with here | here
  · rcases List.mem_cons.mp here with same | here
    · obtain ⟨⟨_, received⟩, -⟩ := (HostEv.conn.inj same).2 ▸ taken
      cases is₀.symm.trans received
    · exact last z (after₀ ▸ mem_subLog_of_entry here) rx taken
  · exact untaken z here rx taken

/-- A segment may give a listener a SYN. -/
theorem ListenersNumbered.arrive (plain : cookieKey = none) (numbered : ListenersNumbered mem config key cookieKey deviceMtu micros s l)
    (shown : ∀ n, (toHostLog (project l)).length ≤ n → micros n = s.micros)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {b answer}
    (run : (tcpTakes mem).arrive s now b = ok (answer, s'))
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (one : (belows xs).length ≤ 1) (quiet : NoneDown xs)
    (at_ : (tcpForm config key cookieKey deviceMtu).At ((tcpForm config key cookieKey deviceMtu).clock l now) es) :
    ListenersNumbered mem config key cookieKey deviceMtu micros s' (l ++ es) := by
  obtain ⟨-, _, base, -⟩ := id rel
  obtain ⟨-, _, base', -⟩ := id rel'
  have clocked : (TcpLayerStepClock.effNow s now).val = (tcpForm config key cookieKey deviceMtu).clock l now := by
    rw [TcpLayerStepClock.effNow_val, clock_of_rel rel, max_comm]
  have resets := base'.clock_inv.log_owes.resets
  rw [project_append] at base' resets
  have sizes := sameFor_after config l es deviceMtu
  have times {nm : Nat} := times_of_call (nm := nm) (List.forall_mem_append.mp resets).2 (clocked ▸ at_)
  have : NoCookieKey cookieKey := ⟨plain⟩
  have single (nm : Nat) : (subLog nm (toHostLog (project es))).countP (Heard ·.ev) ≤ 1 :=
    (heard_in_call rel.1.below rel'.1 nm).trans (List.countP_le_length.trans one)
  have taken := listeners_taken laws ⟨base.toRel.cookies_none_of plain, TcpLayerFlow.oneConnection_of_topRel base.toRel⟩ run
  refine ⟨fun i row slot => ?_, numbered.sent.quiet rel.1 rel' quiet⟩
  obtain ⟨old, prior, took⟩ := taken.back i row slot
  obtain ⟨was, had⟩ := numbered.rows i old prior
  have named : row.generation = old.generation := by
    obtain ⟨_, prior', held⟩ := (RunsKept.of_arrive laws run).holders.back i row slot
    exact SlotSome.unique prior' prior ▸ held.generation
  obtain ⟨_, -, inv, early, -⟩ := base.witness
  have wf := inv.1.slot_wf i old prior
  have steady : Steady old := ⟨was, fun state => by
    have four : HasFourTuple old.state := by rw [show old.state = _ from state]; trivial
    have clauses := inv.1.rows i old prior
    exact ⟨(congrArg UScalar.val ((clauses.syn_una_iss_sync four).1 (.inr state))).le, (wf.connected four).config_valid,
      (wf.connected four).estimate_bounded, (early.rtt_min_floor i old prior).1, (wf.connected four).rto_min⟩⟩
  obtain ⟨settled, took⟩ := took steady
  refine ⟨settled, fun passive opens => ?_⟩
  have state : row.incarnation.state = .SynReceived := opens.resolve_left (settled passive).1
  have here : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [named]
  have nameIn (open_ : old.state ≠ .Closed) : slotRecordId i row ∈ HostForm.names (toHostLog (project l)) :=
    here ▸ (active_of_open inv.1 prior open_).choose_spec.1.in_names
  rw [project_append, toHostLog_append]
  rcases took with stays | ⟨listens, took⟩
  · obtain ⟨number, lasts⟩ := stays passive opens
    have opens₀ := lasts.opening opens
    simp only [numberReads, Prod.mk.injEq] at number
    obtain ⟨-, iss, -, ends, opened⟩ := number
    have state₀ := opens₀.resolve_left (was (opened ▸ passive)).1
    have untaken := untaken_while_open base base' prior slot named
      (nameIn (by rw [show old.state = _ from state₀]; nofun)) sizes state₀ state passive
      stays times (no_syn_in_call rel.1 rel' quiet ⟨i, row.generation⟩) ((heard_ran fun x inside => ?_).trans (single _))
    · rw [iss, ends, here]
      exact (had (opened ▸ passive) opens₀).grows sizes fun z inside => untaken z (here ▸ mem_subLog_of_entry inside)
    · have whole : x ∈ subLog (slotRecordId i row) (toHostLog (project (l ++ es))) := by
        rw [project_append, subLog_hostLog_append]; exact List.mem_append_right _ inside
      exact ⟨unrebuilt rel' whole, fun _ is => record_shape rel' _ (mem_entries (.inl is) (List.mem_map_of_mem whole))⟩
  · have open_ : old.state ≠ .Closed := by rcases listens with is | ⟨is, -⟩ <;> rw [show old.state = _ from is] <;> nofun
    obtain ⟨cs', reads', inv', -⟩ := base'.witness
    obtain ⟨inc, active, -⟩ := active_of_open inv'.1 slot (by rw [show row.state = _ from state]; nofun)
    obtain ⟨none_, rx, known, x, inside, taken⟩ := taken_in_call base base' prior slot named
      (nameIn open_) sizes plain listens reads' inv' active state
      took.unsent took.first
    obtain ⟨p, r, record⟩ := List.append_of_mem inside
    obtain ⟨before, after, split, rest⟩ := split_record record
    have whole : toHostLog (project l ++ project es) = (toHostLog (project l) ++ before) ++ .conn (slotRecordId i row) x :: after := by
      rw [toHostLog_append, split, List.append_assoc]
    have last z (there : .conn (slotRecordId i row) z ∈ after) rx' : ¬ TakenSyn rx' z := fun ⟨⟨_, is'⟩, _⟩ => by
      -- The call brought one segment.
      have heard := single (slotRecordId i row)
      rw [record, List.countP_append, List.countP_cons_of_pos (by obtain ⟨⟨_, is⟩, -⟩ := taken; simp [is, Heard])] at heard
      have alone := (Nat.add_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_succ_le_succ heard))).2
      exact List.countP_eq_zero.mp alone z (rest ▸ mem_subLog_of_entry there) (by simp [is', Heard])
    have numbered := numbered_of_took inv' reads' active (base.clock_inv.key_eq ▸ took) none_
      (by rw [show row.state = _ from state]; trivial) whole known taken last
    refine ⟨toHostLog (project l) ++ before, x, after, rx, by rw [split, List.append_assoc], taken, last, ?_⟩
    obtain ⟨⟨_, is⟩, -⟩ := taken
    rw [received_in_call rel' (clocked ▸ at_) inside is, shown _ (by simp), ← toHostLog_append]
    exact numbered

#print axioms ListenersNumbered.arrive

end TcpTop
