import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.ProgramOfTcpTable
import StackProofs.Top.Accept.TcpCallsBridge
import StackProofs.Top.Accept.TcpRunsKept

/-! # The TCP table after a call on one handle

A call on a handle writes the entry of its row, and in every other entry the reports the call took (`TcpRowWritten`).
Where the ledger changes that socket alone (`Program.SameOthers`) and says what is true of it (`TcpHandleHeld`), the
ledger with the reports written in is true of the table (`TcpTableOf.written`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (RowsHeldBut TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {set set' : p.Sockets} {g g' : Program} {r r' : Records}
  {h k : sockets.TcpHandle} {e old new : sockets.TcpEntry} {calls : List (TcpSettleCall × TcpSettleAnswer)}

/-- The entry of a row, off the entries that were read. -/
theorem tcpEntryAt_iff {es : Slice sockets.TcpEntry}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es) {row : U32} :
    TcpEntryAt set row e ↔ es[(UScalar.cast .Usize row : Usize)]? = some e := by
  constructor
  · rintro ⟨_, again, here⟩
    cases Library.ok_inj (read.symm.trans again)
    rw [← handleRow_val row] at here
    exact here
  · exact fun here => ⟨es, read, by rw [← handleRow_val row]; exact here⟩

theorem TcpEntryAt.unique {row : U32} (one : TcpEntryAt set row e) (two : TcpEntryAt set row new) : e = new := by
  obtain ⟨_, read, one⟩ := one
  obtain ⟨_, again, two⟩ := two
  cases Library.ok_inj (read.symm.trans again)
  exact Option.some.inj (one.symm.trans two)

/-- After `calls` the row of `h`, that held the entry `old`, holds `new` with the same generation, and every other row
its entry with the reports of the calls written in. -/
structure TcpRowWritten (set set' : p.Sockets) (h : sockets.TcpHandle)
    (calls : List (TcpSettleCall × TcpSettleAnswer)) (old new : sockets.TcpEntry) : Prop where
  was : TcpNamed set h old
  now : TcpEntryAt set' h.row new
  generation : new.generation = old.generation
  others : ∀ row e, row ≠ h.row → (TcpEntryAt set' row e ↔
    ∃ e₀, TcpEntryAt set row e₀ ∧ e = tcpEntryAfterCalls (UScalar.cast .Usize row) e₀ calls)
  length : ∃ es es', p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es ∧
    p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set'.tcp.entries = ok es' ∧ es'.length = es.length
  epoch : set'.tcp.epoch = set.tcp.epoch

private theorem slot_apart {row other : U32} (ne : row ≠ other) :
    (UScalar.cast .Usize row : Usize) ≠ UScalar.cast .Usize other := fun same =>
  ne (UScalar.eq_of_val_eq (by rw [← handleRow_val row, same, handleRow_val]))

/-- The entries of a row whose entry has the reports of the calls written in. -/
theorem tcpEntryAt_after {es es' : Slice sockets.TcpEntry} {row : U32}
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es)
    (read' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set'.tcp.entries = ok es')
    (length : es'.length = es.length)
    (left : ∀ e, es[(UScalar.cast .Usize row : Usize)]? = some e →
      es'[(UScalar.cast .Usize row : Usize)]? = some (tcpEntryAfterCalls (UScalar.cast .Usize row) e calls)) :
    TcpEntryAt set' row e ↔
      ∃ e₀, TcpEntryAt set row e₀ ∧ e = tcpEntryAfterCalls (UScalar.cast .Usize row) e₀ calls := by
  rw [tcpEntryAt_iff read']
  constructor
  · intro at_
    have bound := (List.getElem?_eq_some_iff.mp at_).1
    have within : (UScalar.cast .Usize row : Usize).val < es.val.length := by
      have : es'.val.length = es.val.length := length
      omega
    have was : es[(UScalar.cast .Usize row : Usize)]? = some (es.val[(UScalar.cast .Usize row : Usize).val]) :=
      List.getElem?_eq_getElem within
    exact ⟨_, (tcpEntryAt_iff read).2 was, Option.some.inj (at_.symm.trans (left _ was))⟩
  · rintro ⟨_, was, rfl⟩
    exact left _ ((tcpEntryAt_iff read).1 was)

/-- The same handles name the entries of such a row. -/
theorem tcpNamed_after (left : ∀ e, TcpEntryAt set' k.row e ↔
      ∃ e₀, TcpEntryAt set k.row e₀ ∧ e = tcpEntryAfterCalls (UScalar.cast .Usize k.row) e₀ calls) :
    TcpNamed set' k e ↔ ∃ e₀, TcpNamed set k e₀ ∧ e = tcpEntryAfterCalls (UScalar.cast .Usize k.row) e₀ calls := by
  have tags := fun e => (tcpEntryAfterCalls_keeps (UScalar.cast .Usize k.row) e calls).2.1
  constructor
  · rintro ⟨minted, at_, tag⟩
    obtain ⟨e₀, was, rfl⟩ := (left _).1 at_
    exact ⟨e₀, ⟨minted, was, (tags _).symm.trans tag⟩, rfl⟩
  · rintro ⟨e₀, ⟨minted, was, tag⟩, rfl⟩
    exact ⟨minted, (left _).2 ⟨e₀, was, rfl⟩, (tags _).trans tag⟩

/-- From what the native call leaves in the entries. -/
theorem TcpRowWritten.of_entries {slot : Usize} {es es' : Slice sockets.TcpEntry} (minted : h.tag ≠ 0#u64)
    (row : sockets.tcp.TcpSockets.row_of p.tcp set.tcp h = ok (.Ok slot))
    (read : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set.tcp.entries = ok es)
    (read' : p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref set'.tcp.entries = ok es')
    (length : es'.length = es.length)
    (others : ∀ (j : Usize) (e : sockets.TcpEntry), j ≠ slot → es[j]? = some e →
      es'[j]? = some (tcpEntryAfterCalls j e calls))
    (epoch : set'.tcp.epoch = set.tcp.epoch) :
    ∃ old, es[slot]? = some old ∧ ∀ new, es'[slot]? = some new → new.generation = old.generation →
      TcpRowWritten set set' h calls old new := by
  obtain ⟨_, old, again, rfl, here, tag⟩ := tcpSockets_row_of_ok_iff.1 row
  cases Library.ok_inj (read.symm.trans again)
  refine ⟨old, here, fun new here' generation => ⟨⟨minted, (tcpEntryAt_iff read).2 here, tag⟩,
    (tcpEntryAt_iff read').2 here', generation, fun row e ne =>
      tcpEntryAt_after read read' length fun e => others _ e (slot_apart ne), ⟨es, es', read, read', length⟩, epoch⟩⟩

/-- The reports that TCP handed up, written in the entry of a socket and in the ledger. -/
theorem TcpSocketOf.reported (is : TcpSocketOf set g h e) (epoch : set'.tcp.epoch = set.tcp.epoch)
    (events : List TcpLayerTopJoin.LayerEvSettle) :
    TcpSocketOf set' (g.reported events) h (tcpEntryTold (UScalar.cast .Usize h.row) events e) := by
  obtain ⟨_, _, kept⟩ := tcpEntryTold_keeps (UScalar.cast .Usize h.row) events e
  refine
    { named := by rw [kept]; exact is.named
      nm := by rw [kept]; exact is.nm
      listens := by rw [kept]; exact is.listens
      icmp := ?_
      abandoned := ?_
      options := by rw [kept]; exact is.options
      room := by rw [kept, epoch]; exact is.room
      dated := by rw [kept, epoch]; exact is.dated }
  all_goals
    have nm := is.nm
    cases has : e.opened with
    | none =>
      rw [has] at nm
      simp [Program.reported, nm, tcpEntryTold_unopened has, is.icmp, is.abandoned]
    | some generation =>
      rw [has] at nm
      obtain ⟨icmp, abandoned⟩ := tcpEntryTold_reports (slot := UScalar.cast .Usize h.row) has events
      have cut (a b : Nat) : min (min a U64.max + b) U64.max = min (a + b) U64.max := by omega
      simp [Program.reported, nm, icmp, abandoned, is.icmp, is.abandoned, cut]

/-- Reports on other connections change nothing of a socket. -/
theorem TcpSocketOf.unreported (is : TcpSocketOf set g h e) {events : List TcpLayerTopJoin.LayerEvSettle}
    (none_ : ∀ nm, g.nm h = some nm → reportsOn nm events = []) : TcpSocketOf set (g.reported events) h e :=
  { is with
    icmp := by rw [is.icmp]; cases nm : g.nm h <;> simp [Program.reported, nm, none_]
    abandoned := by rw [is.abandoned]; cases nm : g.nm h <;> simp [Program.reported, nm, none_] }

/-- What the ledger says of the handle `h` is true after the calls: `e` is the entry of its socket, or the program gave
the socket up and the entry is of no handle. -/
structure TcpHandleHeld (o : Offsets) (s : Settings) (set : p.Sockets) (g : Program) (r : Records)
    (h : sockets.TcpHandle) (calls : List (TcpSettleCall × TcpSettleAnswer)) (e : sockets.TcpEntry) : Prop where
  kept : h ∈ g.tcps → e.tag = h.tag ∧ TcpSocketOf set g h e
  gone : h ∉ g.tcps → e.tag = 0#u64 ∧ g.nm h = none ∧
    (e.state = .Leaving → ∃ x ∈ g.leaving, x.1 = h.row ∧ LeftRow set.tcp x)
  unreported : ∀ nm, g.nm h = some nm → reportsOn nm (tcpHostEvents calls) = []
  over : ∀ {how nm}, g.over h = some how → g.nm h = some nm → ConnectionNow o s r nm fun _ log => OverAs how log
  shown : ShownWaits o s r (g.nm h) (g.shown h)
  ahead : ∀ nm, g.nm h = some nm → RunAhead p.tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp r.tcpLog set.tcp.host nm
    (g.shown h).length e.shown.val
  runs : ∀ nm, g.nm h = some nm → RunsWith (userCalls r.tcpEvents) nm (g.options h)

/-- The TCP table after a call on the handle `h`. `over`, `shown` and `ahead` are asked of the other handles. -/
theorem TcpTableOf.written (table : TcpTableOf o s set g r) (written : TcpRowWritten set set' h calls old new)
    (held : RowsHeldBut p.tcp.fictionet_layer_tcpmemoryMemoryInst (· = UScalar.cast .Usize h.row) set.tcp.host
      set'.tcp.host)
    (places : TcpPlaces s set'.tcp) (same : Program.SameOthers h g g') (rows : g'.tcpRows = g.tcpRows)
    (once : g'.tcps.Nodup) (here : TcpHandleHeld o s set' g' r' h calls new)
    (events : r'.tcpEvents = r.tcpEvents ++ tcpHostEvents calls)
    (sets : ∀ c ∈ calls, ∀ n setting data, c.1 = .inl (.Set n setting, data) → n.row = UScalar.cast .Usize h.row)
    (over : ∀ {how} k nm, k ≠ h → g'.over k = some how → g'.nm k = some nm →
      ConnectionNow o s r' nm fun _ log => OverAs how log)
    (shown : ∀ k, k ≠ h → ShownWaits o s r' (g'.nm k) (g'.shown k))
    (ahead : ∀ k e nm, k ≠ h → TcpNamed set k e → g'.nm k = some nm →
      RunAhead p.tcp.fictionet_layer_tcpmemoryMemoryInst s.tcp r'.tcpLog set'.tcp.host nm (g'.shown k).length e.shown.val) :
    TcpTableOf o s set' (g'.reported (tcpHostEvents calls)) r' := by
  have isHeld : h ∈ g.tcps := (table.tcps h).mpr ⟨_, written.was⟩
  have keeps := fun (row : U32) e => tcpEntryAfterCalls_keeps (UScalar.cast .Usize row) e calls
  -- A handle that names an entry on the row of `h` is `h`.
  have on_row {k e} (named : TcpNamed set' k e) (row : k.row = h.row) : k = h ∧ h ∈ g'.tcps ∧ e = new := by
    obtain ⟨minted, at_, tag⟩ := named
    rw [row] at at_
    obtain rfl := at_.unique written.now
    by_cases in_ : h ∈ g'.tcps
    · refine ⟨?_, in_, rfl⟩
      have := tag.symm.trans (here.kept in_).1
      cases k; cases h; simp_all
    · exact (minted (tag.symm.trans (here.gone in_).1)).elim
  -- On the other rows the same handles name the entries, with the reports written in.
  have off_row {k : sockets.TcpHandle} {e : sockets.TcpEntry} (row : k.row ≠ h.row) := tcpNamed_after (e := e) fun e => written.others k.row e row
  refine
    { tcps := fun k => ?_
      tcpOnce := once
      unheld := fun k not_ => ?_
      tcpPlaces := places
      tcp := fun k e named => ?_
      leaving := fun row e at_ left => ?_
      tcpRows := fun row e at_ => ?_
      over := fun {how} k nm is has => ?_
      shown := fun k => ?_
      ahead := fun k e nm named has => ?_
      runs := table.runs_after isHeld events sets (fun k ne => ⟨same.nm k ne, same.options k ne⟩) here.runs }
  · change k ∈ g'.tcps ↔ _
    by_cases row : k.row = h.row
    · refine ⟨fun in_ => ?_, fun ⟨_, named⟩ => (on_row named row).1 ▸ (on_row named row).2.1⟩
      obtain rfl : k = h := by
        by_contra ne
        exact table.rows_apart isHeld ((same.tcps k ne).1 in_) ne row
      exact ⟨new, written.was.1, written.now, (here.kept in_).1⟩
    · rw [same.tcps k fun is => row (is ▸ rfl), table.tcps k]
      exact ⟨fun ⟨e, was⟩ => ⟨_, (off_row row).2 ⟨e, was, rfl⟩⟩, fun ⟨_, named⟩ =>
        ((off_row row).1 named).imp fun _ => And.left⟩
  · change k ∉ g'.tcps at not_
    by_cases is : k = h
    · subst is; exact (here.gone not_).2.1
    · exact (same.nm k is).trans (table.unheld k (mt (same.tcps k is).2 not_))
  · by_cases row : k.row = h.row
    · obtain ⟨rfl, in_, rfl⟩ := on_row named row
      exact (here.kept in_).2.unreported here.unreported
    · obtain ⟨e₀, was, rfl⟩ := (off_row row).1 named
      exact ((table.tcp k e₀ was).others same fun is => row (is ▸ rfl)).reported written.epoch (tcpHostEvents calls)
  · by_cases row_ : row = h.row
    · subst row_
      obtain rfl := at_.unique written.now
      by_cases in_ : h ∈ g'.tcps
      · cases left.symm.trans (here.kept in_).2.named
      · exact (here.gone in_).2.2 left
    · obtain ⟨e₀, was, rfl⟩ := (written.others _ _ row_).1 at_
      obtain ⟨x, mem, is, had⟩ := table.leaving row e₀ was ((keeps _ _).1.symm.trans left)
      exact ⟨x, same.leaving x mem, is, had.step held (had.1 ▸ slot_apart (is ▸ row_))⟩
  · change e.generation.val = g'.tcpRows.count row
    rw [rows]
    by_cases row_ : row = h.row
    · subst row_
      obtain rfl := at_.unique written.now
      rw [written.generation]
      exact table.tcpRows _ _ written.was.2.1
    · obtain ⟨e₀, was, rfl⟩ := (written.others _ _ row_).1 at_
      rw [(keeps _ _).2.2.1]
      exact table.tcpRows row e₀ was
  · by_cases eq : k = h
    · subst eq; exact here.over is has
    · exact over k nm eq is has
  · by_cases eq : k = h
    · subst eq; exact here.shown
    · exact shown k eq
  · by_cases row : k.row = h.row
    · obtain ⟨rfl, -, rfl⟩ := on_row named row
      exact here.ahead nm has
    · obtain ⟨e₀, was, rfl⟩ := (off_row row).1 named
      rw [(keeps _ _).2.2.2.2.2.2.2.2]
      exact ahead k e₀ nm (fun is => row (is ▸ rfl)) was has

/-- `set_options` that is taken writes the settings of the options asked for, and makes no host call but SETs on the
connection of the entry. -/
theorem tcp_options_written {asked : sockets.tcp.TcpOptions} {next : p.TcpTable} (minted : h.tag ≠ 0#u64)
    (ran : sockets.tcp.TcpSockets.set_options p.tcp set.tcp h asked = ok (.Ok (), next))
    (named : tcpSetOptionsCalls p.tcp set.tcp h asked = ok calls) :
    ∃ old settings, TcpRowWritten set { set with tcp := next } h calls old { old with settings } ∧
      SettingsOf asked settings ∧ ∀ c ∈ calls, ∃ number setting answer, old.opened = some number ∧
        c = (.inl (.Set ⟨UScalar.cast .Usize h.row, number⟩ setting, tcpNoOctets), .inl (answer, [])) := by
  obtain ⟨es, _, read, _⟩ := p.storage.tcpEntries set.tcp.entries
  obtain ⟨-, -, -, epoch, -, slot, es', settings, row, read', length, ackDelay, timestamps, nagle, hopLimit, tos,
    algorithm, timeout, keepAlive, here, others, shape⟩ :=
    public_tcp_set_options_ok_entries p.storage.tcpEntries ran named read
  obtain ⟨_, old, again, rfl, was, -⟩ := tcpSockets_row_of_ok_iff.1 row
  cases Library.ok_inj (read.symm.trans again)
  have sets : ∀ c ∈ calls, ∃ number setting answer, old.opened = some number ∧
      c = (.inl (.Set ⟨UScalar.cast .Usize h.row, number⟩ setting, tcpNoOctets), .inl (answer, [])) := by
    have shape := shape old was
    cases opened : old.opened with
    | none => rw [opened] at shape; obtain ⟨rfl, -⟩ := shape; exact List.forall_mem_nil _
    | some number =>
      rw [opened] at shape
      intro c mem
      obtain ⟨setting, answer, is⟩ := shape.2 c mem
      exact ⟨number, setting, answer, rfl, is⟩
  obtain ⟨_, was', written⟩ := TcpRowWritten.of_entries (set' := { set with tcp := next }) (calls := calls) minted row
    read read' length (fun j e ne at_ => by
      rw [others j ne, tcpEntryAfterCalls_of_no_reports j e fun c mem _ is => by
        obtain ⟨_, _, _, -, is'⟩ := sets c mem
        cases is.symm.trans (congrArg Prod.snd is')]
      exact at_) epoch
  cases Option.some.inj (was.symm.trans was')
  exact ⟨old, settings, written _ (here old was) rfl,
    { ackDelay, timestamps, nagle, hopLimit, tos, algorithm
      userTimeout := by rw [timeout]; cases asked.timeout <;> rfl
      keepAlive := by rw [keepAlive]; cases asked.keep_alive <;> rfl }, sets⟩

theorem TcpSocketOf.with_options {asked : sockets.tcp.TcpOptions} {settings : sockets.tcp.Settings}
    {answered : sockets.TcpHandle → Option Nat} {timeout : sockets.TcpHandle → Option time.Duration} (is : TcpSocketOf set g h e)
    (epoch : set'.tcp.epoch = set.tcp.epoch) (of_ : SettingsOf asked settings) :
    TcpSocketOf set' { g with options := put g.options h asked, answered, timeout } h { e with settings } :=
  { is with options := by simpa [put] using of_, room := by rw [epoch]; exact is.room
            dated := by rw [epoch]; exact is.dated }

#print axioms TcpRowWritten.of_entries
#print axioms TcpTableOf.written

end StackAccept
