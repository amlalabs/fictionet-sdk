import RfcFormTcpCalls.ResolutionAllowed
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Timers.RowUnsent.Told
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Top.Join.RowsKept
import TcpLayer.Top.Join.WaitersReturn

/-! # Every connection that waits by the log has the mark

`WaitersHeld`: a row that is not CLOSED, and whose connection waits for a next hop by the log
(`LiveWait`), is marked with that next hop. So a failed lookup finds everyone who waits for it.
`WaitersAccounted` is the other direction: who has the mark waits by the log.

The frame is `WaitersHeld.step`: a row after the step was there before it, with the same mark, or the
step logged the lookup as failed, a segment of the connection as sent, or a return to LISTEN. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopTimersRowUnsentCond

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- By the log, the last wait of the connection `nm` was for the next hop `token`; since then the
lookup did not fail, and the connection sent no segment.

The host drops the mark when a segment went or was refused (`Conn::sent`). No wait is for the token 0, which
marks a row that waits for nothing (`ResolutionEvent.valid`). -/
def LastWait (log : List (CallsEv Msg)) (nm token : Nat) : Prop :=
  ∃ before after, log = before ++ .resolution (.waiting token (some nm)) :: after ∧
    (∀ other, .resolution (.waiting other (some nm)) ∉ after) ∧
    (∀ told, .resolution (.failed token told) ∉ after) ∧ ¬ SentIn nm after

/-- Every connection that waits by the log and is not CLOSED has the mark of what it waits for. -/
structure WaitersHeld (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (log : List (CallsEv Msg)) : Prop where
  /-- Who waits is a connection of the log. -/
  named : ∀ nm token, .resolution (.waiting token (some nm)) ∈ log → nm ∈ HostForm.names (toHostLog log)
  marked : ∀ i row token, SlotSome mem s i row → row.incarnation.state ≠ .Closed →
    LiveWait log (slotRecordId i row) token → row.incarnation.wait_v6.val = token

section log

variable {log es : List (CallsEv Msg)} {nm token : Nat}

theorem LastWait.logged (waits : LastWait log nm token) : .resolution (.waiting token (some nm)) ∈ log := by
  obtain ⟨before, after, rfl, _⟩ := waits
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- A live wait satisfies the checks for a last wait. -/
theorem LiveWait.last (waits : LiveWait log nm token) : LastWait log nm token := by
  obtain ⟨before, after, split, tail, _⟩ := waits
  exact ⟨before, after, split, tail.unwaited, tail.unfailed,
    fun ⟨x, tx, more, member, sent⟩ => tail.unsent x tx more member sent⟩

/-- A wait just logged is the last one. -/
theorem LastWait.newest {asked : Nat}
    (waits : LastWait (log ++ [.resolution (.waiting asked (some nm))]) nm token) : asked = token := by
  obtain ⟨before, after, split, last, _, _⟩ := waits
  rcases List.eq_nil_or_concat after with rfl | ⟨more, e, rfl⟩
  · have same := List.append_inj_right' split rfl
    injection same with same
    injection same with same
    injection same with same
  · simp only [List.concat_eq_append] at split last
    rw [← List.cons_append, ← List.append_assoc] at split
    have same := List.append_inj_right' split rfl
    injection same with same
    exact (last asked (same ▸ List.mem_append_right _ (List.mem_singleton_self _))).elim

theorem unwaiting_of_resolutions (none_ : resolutions es = []) :
    ∀ token nm, .resolution (.waiting token (some nm)) ∉ es := fun token nm member => by
  have inside : ResolutionEvent.waiting token (some nm) ∈ resolutions es :=
    List.mem_filterMap.mpr ⟨_, member, rfl⟩
  rw [none_] at inside
  cases inside

end log

theorem WaitersHeld.nil {s : Tcp M Bf Rn Rw Ow} : WaitersHeld mem s [] where
  named _ _ member := by cases member
  marked _ _ _ _ _ waits := by cases waits.last.logged

variable {before after : Tcp M Bf Rn Rw Ow} {log es : List (CallsEv Msg)}

/-- Why the row at `i` after a step has the mark of `old`, or need not have it. -/
inductive MarkTold (es : List (CallsEv Msg)) (nm : Nat) (old next : U128) : Prop where
  | kept (same : next = old)
  | failed (names : List Nat) (event : .resolution (.failed old.val names) ∈ es)
  | sent (event : SentIn nm es)
  | returned (event : ReturnedToListen nm es)
  | listened (event : ListenerReply nm es)
  | cookie (event : ListenerCookie nm es)

/-- For a step that keeps the rows, every marker it clears on a row that
is still open has a return to LISTEN in the log. -/
def ClearsWaits (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow)
    (es : List (CallsEv Msg)) : Prop :=
  ∀ i old row, SlotSome mem before i old → SlotSome mem after i row →
    slotRecordId i row = slotRecordId i old → row.incarnation.state ≠ .Closed →
    row.incarnation.wait_v6 ≠ old.incarnation.wait_v6 →
    ReturnedToListen (slotRecordId i row) es

/-- A marker change can also be accounted for by a reply served in LISTEN. -/
def RetiresWaits (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow)
    (es : List (CallsEv Msg)) : Prop :=
  ∀ i old row, SlotSome mem before i old → SlotSome mem after i row →
    slotRecordId i row = slotRecordId i old → row.incarnation.state ≠ .Closed →
    row.incarnation.wait_v6 ≠ old.incarnation.wait_v6 →
    WaitRetired (slotRecordId i row) es

/-- Redispatch keeps the rows from the ticked host and explains any marker cleared from them. -/
def RedispatchWaits (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow)
    (es : List (CallsEv Msg)) : Prop :=
  RowsKept mem before after (fun _ => True) ∧ RetiresWaits mem before after es

theorem RedispatchWaits.after_closed_tick {start : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {closed : conn.Conn Bf Rn} (retired : RedispatchWaits mem before after es)
    (ticked : SlotSome mem before at_ closed) (ended : closed.incarnation.state = .Closed)
    (untouched : ∀ i old, i ≠ at_ → SlotSome mem start i old → SlotSome mem before i old) :
    RetiresWaits mem start after es := by
  intro i old row early late id live changed
  by_cases selected : i = at_
  · subst i
    obtain ⟨_, prior, same⟩ := retired.1.back at_ row late
    obtain rfl := SlotSome.unique ticked prior
    exact (live (same.closed ended)).elim
  · exact retired.2 i old row (untouched i old selected early) late id live changed

theorem RetiresWaits.after_reads {next : Tcp M Bf Rn Rw Ow}
    (retired : RetiresWaits mem before after es)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows)
    (same : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i) :
    RetiresWaits mem before next es := by
  intro i old row first last
  obtain ⟨n, counted, inside, read⟩ := last
  exact retired i old row first ⟨n, count.symm.trans counted, inside, (same i).symm.trans read⟩

theorem RetiresWaits.of_suffix {early : List (CallsEv Msg)}
    (retired : RetiresWaits mem before after es) : RetiresWaits mem before after (early ++ es) :=
  fun i old row first last id live changed => (retired i old row first last id live changed).of_right

/-- A marker that changes across two steps was retired by one of them. -/
theorem RetiresWaits.append {mid : Tcp M Bf Rn Rw Ow} {rest : List (CallsEv Msg)}
    (first : RetiresWaits mem before mid es) (second : RetiresWaits mem mid after rest)
    {opens : conn.Ends → Prop} (kept : RowsKept mem mid after opens) : RetiresWaits mem before after (es ++ rest) := by
  intro i old row prior final id live changed
  obtain ⟨between, found, same⟩ := kept.back i row final
  have aligned := same.toHeldAs.id_eq i
  by_cases stay : row.incarnation.wait_v6 = between.incarnation.wait_v6
  · rw [aligned]
    exact (first i old between prior found (aligned.symm.trans id)
      (fun gone => live (same.closed gone)) (fun eq => changed (stay.trans eq))).of_left
  · exact (second i between row found final aligned live stay).of_right

theorem ClearsWaits.toRetiresWaits (cleared : ClearsWaits mem before after es) : RetiresWaits mem before after es :=
  fun i old row first last id live changed => .inl (cleared i old row first last id live changed)

theorem ClearsWaits.of_stable
    (stable : RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6) before after) :
    ClearsWaits mem before after es := by
  intro i old row first last _ _ changed
  obtain ⟨prior, slot, mark⟩ := stable.back i row last
  obtain rfl := SlotSome.unique first slot
  exact (changed mark).elim

theorem ClearsWaits.of_rows (same : after.rows = before.rows) : ClearsWaits mem before after es :=
  .of_stable (.of_rows (fun _ _ => rfl) same)

theorem ClearsWaits.before_rows {prior : Tcp M Bf Rn Rw Ow}
    (cleared : ClearsWaits mem before after es) (same : prior.rows = before.rows) :
    ClearsWaits mem prior after es := by
  intro i old row first
  exact cleared i old row (by simpa only [SlotSome, same] using first)

theorem ClearsWaits.after_rows {next : Tcp M Bf Rn Rw Ow}
    (cleared : ClearsWaits mem before after es) (same : next.rows = after.rows) :
    ClearsWaits mem before next es := by
  intro i old row first last
  exact cleared i old row first (by simpa only [SlotSome, same] using last)

theorem RetiresWaits.of_stable
    (stable : RowsRel mem (fun _ old row => row.incarnation.wait_v6 = old.incarnation.wait_v6) before after) :
    RetiresWaits mem before after es :=
  (ClearsWaits.of_stable stable).toRetiresWaits

/-- When one slot is written, only its marker can change. -/
theorem ClearsWaits.of_slot {at_ : Usize} {prior current : conn.Conn Bf Rn}
    (first : SlotSome mem before at_ prior) (last : SlotSome mem after at_ current)
    (other : ∀ i, i ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i)
    (written : slotRecordId at_ current = slotRecordId at_ prior → current.incarnation.state ≠ .Closed →
      current.incarnation.wait_v6 ≠ prior.incarnation.wait_v6 → ReturnedToListen (slotRecordId at_ current) es) :
    ClearsWaits mem before after es := by
  intro i old row early late id live changed
  by_cases selected : i = at_
  · subst i
    obtain rfl := SlotSome.unique first early
    obtain rfl := SlotSome.unique last late
    exact written id live changed
  · obtain ⟨_, _, _, readEarly⟩ := early
    obtain ⟨_, _, _, readLate⟩ := late
    have read := readLate.symm.trans ((other i selected).trans readEarly)
    obtain rfl := Option.some.inj (Library.ok_inj read)
    exact (changed rfl).elim

theorem RetiresWaits.of_slot_stable {at_ : Usize} {prior current : conn.Conn Bf Rn}
    (first : SlotSome mem before at_ prior)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows)
    (written : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows at_ = ok (some current))
    (other : ∀ i, i ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i)
    (same : current.incarnation.wait_v6 = prior.incarnation.wait_v6) :
    RetiresWaits mem before after es := by
  obtain ⟨n, counted, inside, read⟩ := first
  exact (ClearsWaits.of_slot ⟨n, counted, inside, read⟩
    ⟨n, count.trans counted, inside, written⟩ other
    (fun _ _ changed => (changed same).elim)).toRetiresWaits

/-- An arrival may act on a new handshake after logging the return of its old one. -/
theorem ClearsWaits.of_slot_return {at_ : Usize} {prior : conn.Conn Bf Rn}
    (first : SlotSome mem before at_ prior)
    (other : ∀ i, i ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i)
    (returned : ReturnedToListen (slotRecordId at_ prior) es) : ClearsWaits mem before after es := by
  intro i old row early late id _ changed
  by_cases selected : i = at_
  · subst i
    obtain rfl := SlotSome.unique first early
    rwa [id]
  · obtain ⟨_, _, _, priorRead⟩ := early
    obtain ⟨_, _, _, nextRead⟩ := late
    have read := nextRead.symm.trans ((other i selected).trans priorRead)
    obtain rfl := Option.some.inj (Library.ok_inj read)
    exact (changed rfl).elim

theorem RetiresWaits.of_listener_action {at_ : Usize} {prior : conn.Conn Bf Rn}
    (first : SlotSome mem before at_ prior)
    (other : ∀ i, i ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i)
    (listened : ListenerReply (slotRecordId at_ prior) es ∨ ListenerCookie (slotRecordId at_ prior) es) :
    RetiresWaits mem before after es := by
  intro i old row early late id _ changed
  by_cases selected : i = at_
  · subst i
    obtain rfl := SlotSome.unique first early
    exact .inr (id.symm ▸ listened)
  · obtain ⟨_, _, _, priorRead⟩ := early
    obtain ⟨_, _, _, nextRead⟩ := late
    have read := nextRead.symm.trans ((other i selected).trans priorRead)
    obtain rfl := Option.some.inj (Library.ok_inj read)
    exact (changed rfl).elim

/-- Along two steps that keep the rows, a cleared marker is explained by the
step that changed it. -/
theorem ClearsWaits.append {mid : Tcp M Bf Rn Rw Ow} {rest : List (CallsEv Msg)}
    (first : ClearsWaits mem before mid es) (second : ClearsWaits mem mid after rest)
    (kept : RowsKept mem mid after) : ClearsWaits mem before after (es ++ rest) := by
  intro i old row prior final id live changed
  obtain ⟨between, found, same⟩ := kept.back i row final
  have aligned := same.toHeldAs.id_eq i
  by_cases stay : row.incarnation.wait_v6 = between.incarnation.wait_v6
  · rw [aligned]
    exact (first i old between prior found (aligned.symm.trans id)
      (fun gone => live (same.closed gone)) (fun eq => changed (stay.trans eq))).of_left
  · exact (second i between row found final aligned live stay).of_right

/-- The frame, over a step in which no connection begins to wait. -/
theorem WaitersHeld.step (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (back : ∀ i row, SlotSome mem after i row → row.incarnation.state ≠ .Closed →
      slotRecordId i row ∈ HostForm.names (toHostLog log) →
      ∃ old, SlotSome mem before i old ∧ slotRecordId i row = slotRecordId i old ∧
        old.incarnation.state ≠ .Closed ∧ MarkTold es (slotRecordId i row) old.incarnation.wait_v6 row.incarnation.wait_v6) :
    WaitersHeld mem after (log ++ es) where
  named nm token member := by
    rcases List.mem_append.mp member with old | new
    · rw [toHostLog_append]
      exact TcpLayerTopFrameToListen.mem_names_append.mpr (.inl (held.named nm token old))
    · exact (quiet token nm new).elim
  marked i row token slot live waits := by
    obtain ⟨waited, tail, stayed⟩ := waits.of_append (quiet · _)
    obtain ⟨old, prior, same, open_, why⟩ := back i row slot live (held.named _ token waited.last.logged)
    have mark := held.marked i old token prior open_ (same ▸ waited)
    cases why with
    | kept same => rw [same]; exact mark
    | failed told event => exact (tail.unfailed told (mark ▸ event)).elim
    | sent event =>
      obtain ⟨x, tx, more, seen, sent⟩ := event
      exact (tail.unsent x tx more seen sent).elim
    | returned event => exact (stayed (.inl event)).elim
    | listened event => exact (stayed (.inr (.inl event))).elim
    | cookie event => exact (stayed (.inr (.inr event))).elim

/-- A row held as before was already open. Its mark stayed, or its old
incarnation ended toward LISTEN. -/
theorem HeldStill.told {opens : conn.Ends → Prop} {old row : conn.Conn Bf Rn} (same : HeldStill old row opens) (i : Usize)
    (live : row.incarnation.state ≠ .Closed)
    (returns : row.incarnation.wait_v6 ≠ old.incarnation.wait_v6 → ReturnedToListen (slotRecordId i row) es) :
    slotRecordId i row = slotRecordId i old ∧ old.incarnation.state ≠ .Closed ∧ MarkTold es (slotRecordId i row) old.incarnation.wait_v6 row.incarnation.wait_v6 :=
  ⟨same.id_eq i, fun over => live (same.closed over), by
    by_cases kept : row.incarnation.wait_v6 = old.incarnation.wait_v6
    · exact .kept kept
    · exact .returned (returns kept)⟩

/-- The frame of a step that says of each place how its row is held. -/
theorem WaitersHeld.of_rel {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    (held : WaitersHeld mem before log) (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es)
    (rows : RowsRel mem R before after)
    (why : ∀ i old row, SlotSome mem before i old → SlotSome mem after i row → R i old row →
      row.incarnation.state ≠ .Closed → HeldAs old row ∧ MarkTold es (slotRecordId i row) old.incarnation.wait_v6 row.incarnation.wait_v6) :
    WaitersHeld mem after (log ++ es) :=
  held.step quiet fun i row slot live _ => by
    obtain ⟨old, prior, how⟩ := rows.back i row slot
    obtain ⟨same, told⟩ := why i old row prior slot how live
    exact ⟨old, prior, same.id_eq i, fun over => live (same.closed over), told⟩

theorem WaitersHeld.of_taken {taken : Usize → Nat} (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) (kept : RowsTaken mem taken before after)
    (cleared : ClearsWaits mem before after es) :
    WaitersHeld mem after (log ++ es) :=
  held.of_rel quiet kept fun i old row prior slot same live =>
    ⟨same.1.toHeldAs, (same.1.told i live (cleared i old row prior slot (same.1.id_eq i) live)).2.2⟩

theorem WaitersHeld.of_rowsKept {opens : conn.Ends → Prop} (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) (kept : RowsKept mem before after opens)
    (cleared : ClearsWaits mem before after es) :
    WaitersHeld mem after (log ++ es) :=
  held.of_rel quiet kept fun i old row prior _ same live =>
    ⟨same.toHeldAs, (same.told i live (cleared i old row prior ‹_› (same.id_eq i) live)).2.2⟩

theorem WaitersHeld.of_retired {opens : conn.Ends → Prop} (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) (kept : RowsKept mem before after opens)
    (retired : RetiresWaits mem before after es) : WaitersHeld mem after (log ++ es) := by
  refine held.of_rel quiet kept fun i old row first last same live => ⟨same.toHeldAs, ?_⟩
  by_cases stable : row.incarnation.wait_v6 = old.incarnation.wait_v6
  · exact .kept stable
  · exact (retired i old row first last (same.id_eq i) live stable).elim .returned (·.elim .listened .cookie)

/-- The frame of a step that is not in the log. -/
theorem WaitersHeld.of_same_log (held : WaitersHeld mem before log) (kept : RowsKept mem before after)
    (stable : ClearsWaits mem before after []) : WaitersHeld mem after log := by
  simpa only [List.append_nil] using held.of_rowsKept (es := []) (by simp) kept stable

/-- The row at `at_` begins to wait for `token`, and the log says so. -/
theorem WaitersHeld.of_waiting (held : WaitersHeld mem before log)
    (quiet : ∀ token nm, .resolution (.waiting token (some nm)) ∉ es) {at_ : Usize} {row : conn.Conn Bf Rn}
    {token : U128} (slot : SlotSome mem after at_ row) (mark : row.incarnation.wait_v6 = token)
    (named : slotRecordId at_ row ∈ HostForm.names (toHostLog log))
    (others : ∀ i r, i ≠ at_ → (SlotSome mem after i r ↔ SlotSome mem before i r)) :
    WaitersHeld mem after (log ++ es ++ [.resolution (.waiting token.val (some (slotRecordId at_ row)))]) where
  named nm asked member := by
    rw [List.append_assoc, toHostLog_append]
    refine TcpLayerTopFrameToListen.mem_names_append.mpr (.inl ?_)
    rcases List.mem_append.mp member with early | last
    · rcases List.mem_append.mp early with old | new
      · exact held.named nm asked old
      · exact (quiet asked nm new).elim
    · simp only [List.mem_singleton, CallsEv.resolution.injEq, ResolutionEvent.waiting.injEq,
        Option.some.injEq] at last
      rw [last.2]; exact named
  marked i found asked there live waits := by
    by_cases here : i = at_
    · subst here
      obtain rfl := SlotSome.unique there slot
      rw [mark]; exact waits.last.newest
    · have other : slotRecordId i found ≠ slotRecordId at_ row :=
        fun same => here (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
      rw [List.append_assoc] at waits
      refine held.marked i found asked ((others i found here).mp there) live (waits.of_append fun token member => ?_).1
      rcases List.mem_append.mp member with new | last
      · exact quiet token _ new
      · simp only [List.mem_singleton, CallsEv.resolution.injEq, ResolutionEvent.waiting.injEq,
          Option.some.injEq] at last
        exact other last.2

end TcpLayerTopJoin
