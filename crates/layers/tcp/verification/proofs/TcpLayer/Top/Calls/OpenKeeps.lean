import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Top.Answers.OpenCall
import TcpLayer.Top.Calls.HostAnswers
import TcpLayer.Top.Calls.Pull
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.RowsKeptHost

/-! # What a refused OPEN leaves, and the pulls after it

A refused OPEN steps the clock of the host alone (`open_refused_clock`), and taking a report writes the reports of the
rows (`OpenKeeps.of_pull`). So the names, the connections and the resets of the host are as they were. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAnswers TcpLayerStepClock
open fictionet_interface_streams.tcp (TcpError TcpHostCall)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

structure OpenKeeps (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow) : Prop where
  rows : RowsRel mem (fun _ old row => ∃ reports, row = { old with reports }) before after
  generation : after.generation = before.generation
  owed : after.owed = before.owed
  owed_start : after.owed_start = before.owed_start
  owed_len : after.owed_len = before.owed_len

theorem OpenKeeps.of_clock (s : Tcp M Bf Rn Rw Ow) (clock : U64) : OpenKeeps mem s { s with clock } :=
  ⟨.of_rows (fun _ row => ⟨row.reports, rfl⟩) rfl, rfl, rfl, rfl, rfl⟩

theorem OpenKeeps.refl (s : Tcp M Bf Rn Rw Ow) : OpenKeeps mem s s := .of_clock s s.clock

theorem OpenKeeps.trans {a b c : Tcp M Bf Rn Rw Ow} (first : OpenKeeps mem a b) (second : OpenKeeps mem b c) :
    OpenKeeps mem a c where
  rows := first.rows.comp second.rows fun _ _ _ _ ⟨_, one⟩ ⟨reports, two⟩ => ⟨reports, by rw [two, one]⟩
  generation := second.generation.trans first.generation
  owed := second.owed.trans first.owed
  owed_start := second.owed_start.trans first.owed_start
  owed_len := second.owed_len.trans first.owed_len

/-- A pull with no report owed changes the clock alone; else it steps the clock and walks the rows. -/
private theorem pull_ran (laws : TcpStorageLaws mem) {now : U64} {up} {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (run : (tcpTakes mem).pull s now = ok (up, next)) :
    (s.reports_owed = false ∧ ∃ clock, next = { s with clock }) ∨ ∃ clock rows owed, next = { s with clock, rows, reports_owed := owed } ∧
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
  next quiet => exact .inl ⟨Bool.eq_false_of_not_eq_true quiet, _, (Library.ok_pair_inj spec).2⟩

theorem OpenKeeps.of_pull (laws : TcpStorageLaws mem) {now : U64} {up}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (run : (tcpTakes mem).pull s now = ok (up, next)) : OpenKeeps mem s next := by
  have rows := RowsRel.of_pull laws run
  obtain ⟨_, counted⟩ := counted
  rcases pull_ran laws counted run with ⟨-, _, rfl⟩ | ⟨_, _, _, rfl, -⟩ <;> exact ⟨rows, rfl, rfl, rfl, rfl⟩

/-- A refused OPEN steps the clock of the host alone. -/
theorem open_refused_clock (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now : U64}
    {call : TcpHostCall} {e : TcpError} (opens : opensCall call = true)
    (run : Tcp.host_call mem s now call = ok (.Refused e, s')) : s' = { s with clock := effNow s now } := by
  obtain ⟨-, _, base, -⟩ := rel
  cases call with
  | OpenPassive => exact (call_open_passive_says base.toRel run).2 e rfl
  | OpenActive => exact (call_open_active_says base.toRel run).2.1 e rfl
  | _ => cases opens

/-- A refused OPEN gives no report. -/
theorem open_refused_keeps_none (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now t : U64}
    {call : TcpHostCall} {e : TcpError} (opens : opensCall call = true)
    (run : Tcp.host_call mem s now call = ok (.Refused e, s')) (none_ : (tcpTakes mem).pull s t = ok (.Nothing, s)) :
    ∃ last, (tcpTakes mem).pull s' t = ok (.Nothing, last) := by
  rw [open_refused_clock rel opens run]
  exact ⟨_, pull_nothing mem (TcpLayerTopClosePull.pull_nothing_owed mem laws.rows none_ :)⟩

/-- An OPEN is answered with a name or refused. -/
theorem open_refused_or_named {now : U64} {call : TcpHostCall} {answer} (opens : opensCall call = true)
    (run : Tcp.host_call mem s now call = ok (answer, s')) : (∃ nm, answer = .Named nm) ∨ ∃ e, answer = .Refused e := by
  cases call with
  | OpenPassive => exact (host_call_open_passive_answer run).imp_left fun ⟨_, is⟩ => ⟨_, is⟩
  | OpenActive => exact (host_call_open_active_answer run).imp_left fun ⟨_, is⟩ => ⟨_, is⟩
  | _ => cases opens

/-- The user has taken every report. -/
def NoReports (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → row.reports.pending = false

/-- A report pending on a row is taken: a pull that answers there is none finds none. -/
theorem NoReports.of_pull (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) {now clock : U64}
    (run : (tcpTakes mem).pull { s with clock } now = ok (.Nothing, next)) : NoReports mem s := fun i row slot => by
  by_contra quiet
  have waits := Bool.eq_true_of_not_eq_false quiet
  obtain ⟨-, _, base, -⟩ := rel
  obtain ⟨count, counted, inside, read⟩ := id slot
  rcases pull_ran (s := { s with clock }) laws counted run with ⟨none_, -⟩ | ⟨_, _, _, -, ⟨-, -, skimmed⟩ | out⟩
  · exact quiet (base.host_queue.reports_owed_sound none_ i row slot)
  · obtain ⟨o, read', no, -⟩ := (skimmed.2 i).1 (Nat.zero_le _) inside
    obtain ⟨_, -, -, each, -⟩ := base.host_queue.pending_reports_match
    exact (each i row slot).mp waits ((TcpLayerTopCloseReports.firstReport_none_iff row).mp
      (no row (Library.ok_inj (read'.symm.trans read)) waits))
  · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, _, -, is⟩ := out
    cases is

#print axioms OpenKeeps.of_pull
#print axioms open_refused_clock
#print axioms open_refused_keeps_none
#print axioms NoReports.of_pull

end TcpTop
