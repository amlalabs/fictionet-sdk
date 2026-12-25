import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Top.Answers.Open
import TcpLayer.Top.Calls.AbortShuts
import TcpLayer.Top.Join.NumbersKept
import TcpLayer.Top.Join.RowsKeptHost

/-! # A passive OPEN refused while a name is left

"If there is no room to create a new connection, return "error: insufficient resources"" (RFC 9293 3.10.1). With a name
left the host has two causes: the row has a report its user did not take yet, or it owes the reset of its last
connection and the ring of resets is full. `ResetHeld` is the second. It is what is left when no report is pending
(`open_passive_refused_quiet`), and when the pull after the refusal finds none (`open_passive_refused_nothing`).
`ResetHeld.on_record`: the log says so too.

`NameLeft` is what the refusal, the pulls after it and an ABORT keep of the host and of the row. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpName TcpBound TcpError)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName}

/-- The host has a name left for its next connection, and the row of `nm`, which its user did not release, is in
`state`. -/
def NameLeft (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) (state : conn.State) : Prop :=
  s.generation ≠ core.num.U64.MAX ∧
    ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧ row.orphaned = false ∧
      row.incarnation.state = state

/-- The row of `nm` owes the reset of its connection, and the ring of resets is full. -/
def ResetHeld (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (nm : TcpName) : Prop :=
  ∃ row, SlotSome mem s nm.row row ∧ row.generation = nm.generation ∧ row.reset ≠ .None ∧
    ((owedLaw laws).view s.owed).length ≤ s.owed_len.val

theorem ResetHeld.on_record (held : ResetHeld laws s nm)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ st, owedState (project log) = some st ∧ (∃ reset, (tcpNameId nm, reset) ∈ st.aborts) ∧
      config.resets.val ≤ st.replies.length := by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨row, slot, named, owes, full⟩ := held
  obtain ⟨st, state, count, -, -, -, back⟩ := base.host_queue.owed_match
  cases reset : row.reset with
  | None => exact absurd reset owes
  | Owed =>
    obtain ⟨entry, member, -⟩ := back nm.row row _ _ _ _ _ _ _ slot reset
    rw [slotRecordId, named] at member
    exact ⟨st, state, ⟨entry, member⟩, count ▸ base.clock_inv.owed_room.trans full⟩

/-- A pull with no report owed changes nothing; else it steps the clock and walks the rows. -/
private theorem pull_ran (laws : TcpStorageLaws mem) {now : U64} {up} {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (run : (tcpTakes mem).pull s now = ok (up, next)) :
    (s.reports_owed = false ∧ next = s) ∨ ∃ clock rows owed, next = { s with clock, rows, reports_owed := owed } ∧
      TcpLayerTopClosePull.LoopOut mem s.rows s.reports_owed count 0#usize up rows owed := by
  have spec := run.symm.trans (TcpLayerTopClosePull.takes_pull_spec mem s now)
  split at spec
  · obtain ⟨clock, stepped⟩ : ∃ clock,
        (if s.clock.val < (clockAt now).val then { s with clock := clockAt now } else s) = { s with clock } := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨_, rows, owed, pulled, out⟩ :=
      TcpLayerTopClosePull.pull_report_spec mem laws.rows { s with clock } count counted
    rw [stepped] at spec
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (spec.trans pulled)
    exact .inr ⟨clock, rows, owed, rfl, out⟩
  next quiet => exact .inl ⟨Bool.eq_false_of_not_eq_true quiet, (Library.ok_pair_inj spec).2⟩

/-- Taking a report writes the reports of rows, and leaves the names and the ring of the host. -/
private theorem pull_keeps (laws : TcpStorageLaws mem) {now : U64} {up} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s nm.row row) (run : (tcpTakes mem).pull s now = ok (up, next)) :
    (∃ reports, SlotSome mem next nm.row { row with reports }) ∧ next.generation = s.generation ∧
      next.owed = s.owed ∧ next.owed_len = s.owed_len := by
  obtain ⟨_, late, reports, rfl⟩ := (RowsRel.of_pull laws run).forth nm.row row slot
  refine ⟨⟨reports, late⟩, ?_⟩
  obtain ⟨_, counted, -⟩ := slot
  rcases pull_ran laws counted run with ⟨-, rfl⟩ | ⟨_, _, _, rfl, -⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem NameLeft.of_pull (laws : TcpStorageLaws mem) {now : U64} {up} {state : conn.State}
    (left : NameLeft mem s nm state) (run : (tcpTakes mem).pull s now = ok (up, next)) :
    NameLeft mem next nm state := by
  obtain ⟨left, row, slot, named, owned, state⟩ := left
  obtain ⟨⟨_, late⟩, same, -⟩ := pull_keeps laws slot run
  exact ⟨same ▸ left, _, late, named, owned, state⟩

/-- A refusal steps the clock of the host alone. -/
private theorem open_passive_refused_clock (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    {place : Usize} {port : U16} {bound : TcpBound} {e : TcpError}
    (run : Tcp.host_call mem s now (.OpenPassive place port bound) = ok (.Refused e, s')) :
    s' = { s with clock := effNow s now } := by
  obtain ⟨-, _, base, -⟩ := rel
  have clock := base.clock_inv
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  dsimp only at run
  have said := open_passive_says (s := { s with clock := effNow s now }) laws clock.owed_start_lt clock.owed_cap_ok run
  obtain ⟨_, reuse, can⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws { s with clock := effNow s now } place
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem _ place port bound _ _).mp run with
  | vacant | refused | busy => rfl
  | gone read free reusable | failed read free reusable =>
    rw [TcpLayerHostOpenPassive.open_passive_refusal_eq] at free
    cases said with
    | vacant none_ => cases Library.ok_inj (none_.symm.trans read)
    | listens read' state =>
      cases Library.ok_inj (read'.symm.trans read)
      rw [show _ = conn.State.Listen from state] at free
      cases Library.ok_inj free
    | @connected row read' four =>
      cases Library.ok_inj (read'.symm.trans read)
      change HasFourTuple row.incarnation.state at four
      cases is : row.incarnation.state <;> simp_all [HasFourTuple]
    | busy read' no =>
      obtain ⟨_, read, can⟩ := can.mp (Library.ok_inj (reuse.symm.trans reusable))
      cases Library.ok_inj (read'.symm.trans read)
      exact absurd can no

/-- A refused OPEN leaves the names and the rows. -/
theorem NameLeft.of_refused {state : conn.State} (left : NameLeft mem s nm state)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64} {place : Usize} {port : U16}
    {bound : TcpBound} {e : TcpError}
    (run : Tcp.host_call mem s now (.OpenPassive place port bound) = ok (.Refused e, s')) :
    NameLeft mem s' nm state := by
  obtain rfl := open_passive_refused_clock rel run
  exact left

/-- An ABORT leaves the names, and the row of its name CLOSED (RFC 9293 3.10.5). -/
theorem NameLeft.of_abort (laws : TcpStorageLaws mem) {now : U64} {a} {state : conn.State}
    (left : NameLeft mem s nm state)
    (run : Tcp.host_call mem s now (.Abort nm) = ok (a, s')) : NameLeft mem s' nm .Closed := by
  obtain ⟨left, row, slot, named, owned, -⟩ := left
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  have abort : Tcp.host_abort mem { s with clock := effNow s now } (effNow s now) nm = ok (a, s') := run
  have closed := NameClosed.of_host_abort laws (fun _ other => SlotSome.unique slot other ▸ owned) abort
  obtain ⟨later, there, held⟩ := (rowsKept_host_abort laws abort).1.forth _ row slot
  have same := held.generation.trans named
  exact ⟨TcpLayerGeneration.host_abort_generation abort ▸ left, later, there, same, held.orphaned.trans owned,
    closed later there same⟩

/-- The refusal steps the clock of the host alone, and the row shows its cause. -/
private theorem open_passive_refused (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    {port : U16} {bound : TcpBound} {e : TcpError} (closed : NameLeft mem s nm .Closed)
    (run : Tcp.host_call mem s now (.OpenPassive nm.row port bound) = ok (.Refused e, s')) :
    e = .InsufficientResources ∧ s' = { s with clock := effNow s now } ∧
      ((∃ row, SlotSome mem s nm.row row ∧ row.reports.pending = true) ∨ ResetHeld laws s nm) := by
  have stepped := open_passive_refused_clock rel run
  obtain ⟨left, row, slot, named, -, state⟩ := closed
  obtain ⟨-, _, base, -⟩ := rel
  have clock := base.clock_inv
  obtain ⟨_, _, _, read⟩ := id slot
  rw [TcpEffect.Tcp.host_call_eq, step_clock_eq, bind_ok, uncurry_apply_pair, stepped_eq] at run
  dsimp only at run
  obtain ⟨why, cannot⟩ : e = .InsufficientResources ∧ ¬ CanReopen laws s row := by
    cases open_passive_says (s := { s with clock := effNow s now }) laws clock.owed_start_lt clock.owed_cap_ok run with
    | vacant none_ => cases Library.ok_inj (none_.symm.trans read)
    | listens read' listens =>
      cases Library.ok_inj (read'.symm.trans read)
      cases listens.symm.trans state
    | connected read' four =>
      cases Library.ok_inj (read'.symm.trans read)
      change HasFourTuple row.incarnation.state at four
      rw [state] at four
      exact four.elim
    | busy read' no =>
      cases Library.ok_inj (read'.symm.trans read)
      exact ⟨rfl, no⟩
  refine ⟨why, stepped, ?_⟩
  rcases Classical.em (row.reports.pending = true) with waits | quiet
  · exact .inl ⟨row, slot, waits⟩
  · refine .inr ⟨row, slot, named, ?_⟩
    by_contra room
    exact cannot ⟨left, Bool.eq_false_of_not_eq_true quiet,
      fun owes => Nat.lt_of_not_le fun full => room ⟨owes, full⟩⟩

/-- An OPEN refused on a CLOSED row says "insufficient resources" (RFC 9293 3.10.1). -/
theorem open_passive_refused_why (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64} {port : U16}
    {bound : TcpBound} {e : TcpError} (closed : NameLeft mem s nm .Closed)
    (run : Tcp.host_call mem s now (.OpenPassive nm.row port bound) = ok (.Refused e, s')) :
    e = .InsufficientResources := (open_passive_refused rel closed run).1

/-- Refused with no report pending, the row holds its reset. -/
theorem open_passive_refused_quiet (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    {port : U16} {bound : TcpBound} {e : TcpError} (closed : NameLeft mem s nm .Closed) (quiet : s.reports_owed = false)
    (run : Tcp.host_call mem s now (.OpenPassive nm.row port bound) = ok (.Refused e, s')) :
    ResetHeld laws s' nm := by
  obtain ⟨-, rfl, ⟨row, slot, waits⟩ | held⟩ := open_passive_refused rel closed run
  · obtain ⟨-, _, base, -⟩ := rel
    exact nomatch waits.symm.trans (base.host_queue.reports_owed_sound quiet _ row slot)
  · exact held

/-- A report pending on a row is taken: the pull does not answer that there is none. -/
private theorem no_report_pending (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now clock : U64}
    (run : (tcpTakes mem).pull { s with clock } now = ok (.Nothing, next)) {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotSome mem s i row) : row.reports.pending ≠ true := fun waits => by
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨count, counted, inside, read⟩ := id slot
  rcases pull_ran (s := { s with clock }) laws counted run with ⟨quiet, -⟩ | ⟨_, _, _, -, ⟨-, -, skimmed⟩ | out⟩
  · exact nomatch waits.symm.trans (base.host_queue.reports_owed_sound quiet i row slot)
  · obtain ⟨o, read', no, -⟩ := (skimmed.2 i).1 (Nat.zero_le _) inside
    obtain ⟨_, -, -, each, -⟩ := base.host_queue.pending_reports_match
    exact (each i row slot).mp waits ((TcpLayerTopCloseReports.firstReport_none_iff row).mp
      (no row (Library.ok_inj (read'.symm.trans read)) waits))
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, _, -, is⟩ := out
    cases is

/-- Refused, and the pull after it finds no report: the row holds its reset. -/
theorem open_passive_refused_nothing (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now later : U64}
    {port : U16} {bound : TcpBound} {e : TcpError} (closed : NameLeft mem s nm .Closed)
    (run : Tcp.host_call mem s now (.OpenPassive nm.row port bound) = ok (.Refused e, s'))
    (pulled : (tcpTakes mem).pull s' later = ok (.Nothing, next)) : ResetHeld laws next nm := by
  obtain ⟨-, rfl, ⟨row, slot, waits⟩ | ⟨row, slot, named, owes, full⟩⟩ := open_passive_refused rel closed run
  · exact absurd waits (no_report_pending rel pulled slot)
  · obtain ⟨⟨_, late⟩, -, ring, length⟩ := pull_keeps (s := { s with clock := effNow s now }) laws slot pulled
    exact ⟨_, late, named, owes, by rw [ring, length]; exact full⟩

#print axioms ResetHeld.on_record
#print axioms NameLeft.of_pull
#print axioms NameLeft.of_refused
#print axioms NameLeft.of_abort
#print axioms open_passive_refused_quiet
#print axioms open_passive_refused_nothing

end TcpTop
