import TcpLayer.Top.Calls.DialHolds
import TcpLayer.Top.Calls.DialledRow
import TcpLayer.Top.Calls.DialsMarked
import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Calls.NotRebuilt
import TcpLayer.Top.Calls.OpenedNames
import TcpLayer.Top.Calls.SegmentRows
import TcpLayer.Top.Calls.SynGoesDown
import TcpLayer.Top.Join.HoldersSteps

/-! # The SYNs of a dial have the number that the clock gave its row

`DialsNumbered`: each SYN on the record of an active OPEN has the initial sequence number of the row that the dial has,
also when the row is CLOSED since, and RFC 9293 3.4.1's clock gave that number for the two sockets of the OPEN at the
time that the row keeps. A new SYN is on record only when a segment goes, and then its row is open (`none_after_end`).
Every call of the layer and of its API keeps this, with `DialsMarked` (`dials_stand_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerNoHangs TcpRowKept
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {memoryOf : RowPlaces → Option (memory.RowMemory Bf Rn)}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s₀ s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h xs : List LayerEvSettle} {nm : TcpName}
  {old row : conn.Conn Bf Rn} {pair : Lookup.Pair Address} {x : Tagged Msg} {tx : Tx}

/-- The row between the sockets of `pair` has the number `seq`, which the clock gave it at the time that it keeps. -/
structure NumberedAs (key : Std.Array U8 32#usize) (row : conn.Conn Bf Rn) (pair : Lookup.Pair Address) (seq : UInt32) :
    Prop where
  seated : row.incarnation.isn = .Seated
  ends : endsToPair row.incarnation.ends = pair
  clock : FreshIssSelected key row
  number : UInt32.ofNat row.incarnation.send.iss.val = seq

/-- Each SYN on the record of an active OPEN has the number of the row that the OPEN has. -/
def DialsNumbered (mem : memory.Memory M Bf Rn Rw Ow) (key : Std.Array U8 32#usize) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) : Prop :=
  ∀ nm row pair x tx, SlotSome mem s nm.row row → row.generation = nm.generation → row.incarnation.opened = .Active →
    .conn (tcpNameId nm) x ∈ toHostLog (project l) → Dials pair x → SynOn l nm tx →
      NumberedAs key row pair tx.seg.header.seq

private theorem SynOn.ran (on : SynOn l nm tx) : .sent tx ∈ ranIn (toHostLog (project l)) (tcpNameId nm) :=
  let ⟨_, _, there, is⟩ := on.sent
  List.mem_filterMap.mpr ⟨_, mem_entries (.inl is) (List.mem_map_of_mem (f := Tagged.ev) (mem_subLog_of_entry there)), rfl⟩

/-- An active OPEN whose name was on the log before a call was so itself. -/
private theorem opened_before (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (named : tcpNameId nm ∈ HostForm.names (toHostLog (project l)))
    (opened : .conn (tcpNameId nm) x ∈ toHostLog (project (l ++ es))) (dials : Dials pair x) :
    .conn (tcpNameId nm) x ∈ toHostLog (project l) := by
  rw [project_append, toHostLog_append, List.mem_append] at opened
  refine opened.resolve_right fun new => ?_
  exact subLog_ne_nil _ named (rel'.record_starts (mem_subLog_of_entry new) (by obtain ⟨_, _, _, _, rfl⟩ := dials; rfl))

/-- An open row of an active OPEN with a SYN on its record has the number of the SYN. -/
private theorem open_number (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (opened : .conn (tcpNameId nm) x ∈ toHostLog (project l)) (dials : Dials pair x) (slot : SlotSome mem s nm.row row)
    (same : row.generation = nm.generation) (open_ : row.incarnation.state ≠ .Closed) (on : SynOn l nm tx) :
    HasFourTuple row.state ∧ row.send.iss.val < row.send.max.val ∧ endsToPair row.incarnation.ends = pair ∧
      UInt32.ofNat row.incarnation.send.iss.val = tx.seg.header.seq := by
  obtain ⟨_, _, _, _, rfl⟩ := dials
  obtain ⟨_, c, _, dialled, is⟩ := dialledRow_of_open rel opened slot same open_
  have matched := dialled.active.2.2.2
  have sent : tx ∈ txs c.proto := List.mem_filterMap.mpr ⟨_, dialled.ran ▸ on.ran, rfl⟩
  have four : HasFourTuple row.state := by
    cases state : row.state <;> first
      | trivial
      | (rw [(matched.listen_sync state).2.2.1] at sent; cases sent)
  have wf := (dialled.rows.slot_wf _ row slot).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  have past : row.send.iss.val < row.send.max.val := by
    refine (this.trans' (by omega)).lt_of_ne fun unsent => ?_
    have syn : tx.seg ∈ ourSyns c.proto := List.mem_filter.mpr ⟨List.mem_map_of_mem sent, on.syn⟩
    rw [(matched.unsent_syn_no_syns four unsent.symm).1] at syn
    cases syn
  exact ⟨four, past, (matched.pair_eq four).trans is, Option.some.inj
    ((matched.snd_sync four past).1.symm.trans (SendStream.syn_seq_iss _ dialled.events tx sent on.syn))⟩

/-- An open row of an active OPEN with no SYN on its record waits to send its first. -/
private theorem waits_first (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (opened : .conn (tcpNameId nm) x ∈ toHostLog (project l)) (dials : Dials pair x) (slot : SlotSome mem s nm.row row)
    (same : row.generation = nm.generation) (four : HasFourTuple row.state) (none_ : ∀ tx, ¬ SynOn l nm tx) :
    FirstSynPending row := by
  obtain ⟨_, _, _, _, rfl⟩ := dials
  obtain ⟨_, c, _, dialled, is⟩ := dialledRow_of_open rel opened slot same fun closed => by
    simp [HasFourTuple, closed] at four
  have noSyns : ourSyns c.proto = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun seg there => ?_
    obtain ⟨listed, syn⟩ := List.mem_filter.mp there
    obtain ⟨tx, sent, rfl⟩ := List.mem_map.mp listed
    obtain ⟨e, ran, is⟩ := List.mem_filterMap.mp sent
    rw [dialled.ran] at ran
    obtain ⟨entry, inside, event⟩ := List.mem_filterMap.mp ran
    obtain ⟨ev, among, of_⟩ := TcpLayerReceiveGives.mem_entries.mp inside
    obtain ⟨y, member, rfl⟩ := List.mem_map.mp among
    have there := Uniq.mem_subLog member
    have whole := not_rebuilt rel opened there
    cases e <;> cases is
    obtain ⟨more, rfl⟩ : ∃ more, entry = .sent tx more := by
      cases entry with
      | user _ call => cases call <;> cases event
      | wire => cases event; exact False.elim (dialled.shape _ (dialled.log ▸ inside))
      | sent => cases event; exact ⟨_, rfl⟩
      | _ => cases event
    refine none_ tx ⟨⟨y, more, there, ?_⟩, syn⟩
    cases ev : y.ev <;> simp_all [entries]
  obtain ⟨-, _, base, -⟩ := rel
  refine (unsent_opening base slot four ?_).2.2
  by_contra past
  exact nomatch (SendStream.iss_none_of_ourSyns_nil c.proto noSyns).symm.trans
    (dialled.active.2.2.2.snd_sync four (Nat.lt_of_not_le past)).1

/-- The number stays with the row. -/
private theorem NumberedAs.stays {seq : UInt32} (numbered : NumberedAs key old pair seq)
    (kept : TcpEffect.DialStays (TcpEffect.dialOf row) (TcpEffect.dialOf old)) (active : row.incarnation.opened = .Active)
    (past : old.incarnation.state ≠ .Listen) : NumberedAs key row pair seq := by
  have same := ((kept.dialed active).resolve_left past).2 numbered.seated
  simp only [TcpEffect.numbering, Prod.mk.injEq] at same
  obtain ⟨-, seated, iss, at_, ends⟩ := same
  exact ⟨seated.trans numbered.seated, ends ▸ numbered.ends, numbered.clock.frame ends iss at_, iss ▸ numbered.number⟩

/-- After a call the SYNs of before have the number of the row. -/
private theorem DialsNumbered.before (numbered : DialsNumbered mem key s l)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (opened : .conn (tcpNameId nm) x ∈ toHostLog (project l)) (dials : Dials pair x) (prior : SlotSome mem s nm.row old)
    (same : old.generation = nm.generation) (kept : Onward old row) (active : row.incarnation.opened = .Active)
    (on : SynOn l nm tx) : NumberedAs key row pair tx.seg.header.seq := by
  refine (numbered nm old pair x tx prior same (kept.dial.opened.symm.trans active) opened dials on).stays kept.dial
    active fun listens => ?_
  have four := (open_number rel opened dials prior same (by rw [listens]; nofun) on).1
  rw [show old.state = _ from listens] at four
  exact four

/-- A dial whose SYN gets on record had an open row before. -/
theorem held_of_new_syn (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs))
    (opened : .conn (tcpNameId nm) x ∈ toHostLog (project l)) (dials : Dials pair x) (new : SynOn es nm tx) :
    ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧ row.incarnation.state ≠ .Closed := by
  by_contra none_
  have rules := rel'.record_rules
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, reads, rows, -⟩ := base.witness
  obtain ⟨-, _, base', -⟩ := rel'
  obtain ⟨_, reads', -⟩ := base'.witness
  obtain ⟨y, more, there, is⟩ := new.sent
  rw [project_append, toHostLog_append] at reads' rules
  refine none_after_end ((sameFor_after config l es deviceMtu).reads reads) reads' rules (mem_subLog_of_entry opened) dials (fun c => ?_) (mem_subLog_of_entry there)
    (.inl ⟨tx, more, is⟩)
  exact unheld_ended rows.rows (mem_names_of_conn_mem opened) fun row slot same =>
    by_contra fun open_ => none_ ⟨row, slot, same, open_⟩

/-- A call that sends nothing. -/
private theorem DialsNumbered.of_quiet (numbered : DialsNumbered mem key s l)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) (quiet : NoneDown xs)
    (kept : ∀ nm, tcpNameId nm ∈ HostForm.names (toHostLog (project l)) → NameKept mem s s' nm) :
    DialsNumbered mem key s' (l ++ es) := fun nm row pair x tx slot same active opened dials on => by
  have on := (synOn_append.mp on).resolve_right (no_syn_of_quiet rel rel' quiet)
  have named : tcpNameId nm ∈ HostForm.names (toHostLog (project l)) :=
    let ⟨_, _, there, _⟩ := on.sent; mem_names_of_conn_mem there
  obtain ⟨old, prior, was, onward⟩ := kept nm named row slot same
  exact numbered.before rel (opened_before rel' named opened dials) dials prior was onward active on

/-- The segment that `prepare` chose goes or is refused: a new SYN is that of an open row, whose number the clock gave. -/
private theorem DialsNumbered.of_segment (numbered : DialsNumbered mem key s l) (marked : DialsMarked mem s)
    {l₀ : List TcpSettleEv} {h₀ : List LayerEvSettle} {now : U64}
    (rel₀ : TcpRel mem laws config key cookieKey deviceMtu s₀ l₀ h₀)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (prep : (tcpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (step : RowsRel mem (SegmentStep s) s s')
    (kept : ∀ nm, NameKept mem s s' nm)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs)) :
    DialsNumbered mem key s' (l ++ es) := fun nm row pair x tx slot same active opened dials on => by
  obtain ⟨old, prior, step⟩ := step.back _ row slot
  obtain ⟨_, prior', was, onward⟩ := kept nm row slot same
  obtain rfl := SlotSome.unique prior prior'
  have named := row_named rel prior.choose_spec.2.2 was (named_number rel' (mem_names_of_conn_mem opened)).1
  have opened := opened_before rel' named opened dials
  rcases synOn_append.mp on with on' | new
  · exact numbered.before rel opened dials prior was onward active on'
  have opened' : .conn (tcpNameId nm) x ∈ toHostLog (project (l ++ es)) := by
    rw [project_append, toHostLog_append]; exact List.mem_append_left _ opened
  have closed : row.incarnation.state ≠ .Closed := fun closed => by
    obtain ⟨_, prior', -, open_⟩ := held_of_new_syn rel rel' opened dials new
    obtain rfl := SlotSome.unique prior prior'
    exact open_ (step.closed closed)
  obtain ⟨-, past, ends, number⟩ := open_number rel' opened' dials slot same closed on
  have live := closed ∘ onward.closed
  by_cases had : ∃ tx, SynOn l nm tx
  · obtain ⟨_, had⟩ := had
    have stood := numbered.before rel opened dials prior was onward active had
    exact ⟨stood.seated, ends, stood.clock, number⟩
  have dialled := onward.dial.opened.symm.trans active
  have quiet : old.state ≠ .Listen := fun listens => nomatch dialled.symm.trans ((marked _ old prior).1 listens)
  have first := waits_first rel opened dials prior was (by cases state : old.state <;> trivial)
    (not_exists.mp had)
  have chosen := step.sent.resolve_left fun same => by
    rw [show row.send = old.send from same, first.2] at past
    exact past.false
  have seated : old.incarnation.isn = .Seated := by
    cases isn : old.incarnation.isn with
    | Seated => rfl
    | Due => exact (prepared_numbered rel₀ prep marked chosen prior ⟨isn, dialled⟩).elim
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := base.witness
  obtain ⟨_, holds, -⟩ := active_of_open rows.rows prior live
  have fresh : old.reopen.from_tw = false := Bool.eq_false_iff.mpr fun reopened =>
    nomatch dialled.symm.trans (rows.rows.reopen_saved_sync _ old _ holds reopened).2.1
  have stood : NumberedAs key row _ _ := NumberedAs.stays
    ⟨seated, rfl, (base.clock_inv.row_fresh_isn _ old prior fresh seated first).1, rfl⟩ onward.dial active quiet
  exact ⟨stood.seated, ends, stood.clock, number⟩

/-- `DialsNumbered` for every log that goes on from `l` while nothing goes down and the host stays. -/
def DialsNumberedOn (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop :=
  ∀ es xs, TcpRel mem laws config key cookieKey deviceMtu s (l ++ es) (h ++ xs) → NoneDown xs →
    DialsNumbered mem key s (l ++ es)

theorem DialsNumberedOn.now (on : DialsNumberedOn mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) : DialsNumbered mem key s l := by
  simpa only [List.append_nil] using on [] [] (by simpa only [List.append_nil] using rel) (fun _ no => nomatch no)

/-- What the host has of its dials: `DialsMarked`, and `DialsNumbered` for every log that goes on quietly. -/
structure DialsStand (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (s : Tcp M Bf Rn Rw Ow)
    (l : List TcpSettleEv) (h : List LayerEvSettle) : Prop where
  marked : DialsMarked mem s
  numbered : DialsNumberedOn mem laws config key cookieKey deviceMtu s l h

/-- Calls that hand nothing down and keep the names of the log. -/
theorem DialsStand.step (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (quiet : NoneDown xs) (marked : DialsMarked mem s')
    (kept : ∀ nm, tcpNameId nm ∈ HostForm.names (toHostLog (project l)) → NameKept mem s s' nm) :
    DialsStand mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ xs) := by
  refine ⟨marked, fun es' xs' rel' quiet' => ?_⟩
  rw [List.append_assoc] at rel' ⊢
  rw [List.append_assoc] at rel'
  exact (stand.numbered.now rel).of_quiet rel rel'
    (fun item there => (List.mem_append.mp there).elim (quiet _) (quiet' _)) kept

/-- The dials stand on a log that goes on while nothing goes down and the host stays. -/
theorem DialsStand.quiet (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (quiet : NoneDown xs) :
    DialsStand mem laws config key cookieKey deviceMtu s (l ++ es) (h ++ xs) :=
  ⟨stand.marked, fun es' xs' rel' quiet' => by
    rw [List.append_assoc] at rel' ⊢
    rw [List.append_assoc] at rel'
    exact stand.numbered _ _ rel' fun item there => (List.mem_append.mp there).elim (quiet _) (quiet' _)⟩

/-- A host that no call was made of. -/
theorem DialsStand.start (rel : TcpRel mem laws config key cookieKey deviceMtu s [] []) (marked : DialsMarked mem s) :
    DialsStand mem laws config key cookieKey deviceMtu s [] [] :=
  ⟨marked, fun _ _ rel' quiet => DialsNumbered.of_quiet (fun _ _ _ _ _ _ _ _ none_ => nomatch none_) rel rel' quiet
    fun _ _ => .refl _⟩

/-- A call whose steps are not on the log yet. -/
theorem DialsStand.same (stand : DialsStand mem laws config key cookieKey deviceMtu s l h)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (marked : DialsMarked mem s')
    (kept : ∀ nm, tcpNameId nm ∈ HostForm.names (toHostLog (project l)) → NameKept mem s s' nm) :
    DialsStand mem laws config key cookieKey deviceMtu s' l h := by
  simpa only [List.append_nil] using stand.step (es := []) (xs := []) rel (fun _ no => nomatch no) marked kept

/-- Every call from a host of TCP's relation keeps `DialsStand`. -/
theorem dials_stand_keeps {Rel : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Prop}
    (tcp : ∀ {s l h}, Rel s l h → TcpRel mem laws config key cookieKey deviceMtu s l h) :
    KeepsLog (tcpTakes mem) (tcpHostApiWithSettleOn mem memoryOf deviceMtu) (tcpForm config key cookieKey deviceMtu)
      tcpReadingWithSettle Rel (DialsStand mem laws config key cookieKey deviceMtu) :=
  have marks := dials_marked_keeps tcp
  { grows := fun _ _ _ _ quiet stand => stand.quiet quiet
    arrive := fun es xs rel stand run deaf quiet added => stand.step (tcp rel)
      (fun item there => by simpa using quiet item (by simpa using there)) (marks.arrive es _ rel stand.marked run deaf quiet added)
      fun _ _ => .of_holders (RunsKept.of_arrive laws run).holders
    offered := fun es rel stand run control rel' at_ => stand.step (tcp rel) (by simp [NoneDown])
      (marks.offered es rel stand.marked run control rel' at_) fun _ _ => .of_holders (RunsKept.of_arrive laws run).holders
    refused := fun _ stand run => by
      obtain rfl := Library.ok_inj ((refused_eq mem _ _ _).symm.trans run)
      exact stand
    call := fun rel stand run =>
      stand.same (tcp rel) (marks.call rel stand.marked run) fun _ named => .of_api (tcp rel) named run
    pull := fun rel stand run => stand.same (tcp rel) (marks.pull rel stand.marked run) fun _ _ =>
      .of_holders (RunsKept.of_pull laws run).holders
    header := fun {_ _ _ _ rq _} => nomatch rq
    wrap := fun {_ _ _ _ _ rq _ _} => nomatch rq
    returned := fun {_ _ _ rq _ _ _} => nomatch rq
    want := fun {_ _ _ _ _ rq} => nomatch rq
    prepare := fun rel stand run => stand.same (tcp rel) (marks.prepare rel stand.marked run) fun _ _ =>
      .of_holders (RunsKept.of_prepare laws run).holders
    emit := fun es xs rel₀ prep len rel stand run rel₁ deaf => by
      refine ⟨marks.emit es xs rel₀ prep len rel stand.marked run rel₁ deaf, fun es' xs' rel' _ => ?_⟩
      rw [List.append_assoc] at rel' ⊢
      rw [List.append_assoc] at rel'
      have ⟨_, _, base, _⟩ := tcp rel₀
      exact (stand.numbered.now (tcp rel)).of_segment stand.marked (tcp rel₀) prep (tcp rel)
        (SegmentStep.of_emit base prep len run) (fun _ => .of_holders (RunsKept.of_emit laws run).holders) rel'
    unsent := fun es xs rel₀ prep rel stand run rel₁ deaf => by
      refine ⟨marks.unsent es xs rel₀ prep rel stand.marked run rel₁ deaf, fun es' xs' rel' _ => ?_⟩
      rw [List.append_assoc] at rel' ⊢
      rw [List.append_assoc] at rel'
      have ⟨_, _, base, _⟩ := tcp rel₀
      exact (stand.numbered.now (tcp rel)).of_segment stand.marked (tcp rel₀) prep (tcp rel)
        (SegmentStep.of_unsent base prep run) (fun _ => .of_holders (RunsKept.of_unsent laws run).holders) rel'
    deferred := fun rel₀ prep rel stand run => stand.same (tcp rel) (marks.deferred rel₀ prep rel stand.marked run)
      fun _ _ => .of_holders (RunsKept.of_deferred laws run).holders
    unblocked := fun rel stand run => stand.same (tcp rel) (marks.unblocked rel stand.marked run) fun _ _ =>
      .of_holders (RunsKept.of_unblocked laws run).holders
    release := fun stand run => by
      obtain rfl := Library.ok_inj ((release_eq mem _ _ _).symm.trans run)
      exact stand }

#print axioms dials_stand_keeps

end TcpTop
