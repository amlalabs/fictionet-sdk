import RfcFormTcpHeldEveryReading
import TcpLayer.Lemmas.Late.RowBefore
import TcpLayer.Lemmas.Row.Reads.ZeroWindow
import TcpLayer.Lemmas.Timers.Tick.Frame.Log
import TcpLayer.Top.Join.RowsKept
import TcpLayer.Top.Wake.TextSince

/-! # Text that waited through a call

`WaitedOn` says that the text of a connection waited through every entry that a call added to the log. Then the row
of the connection had nothing in flight before the call (`Resting`) and has nothing in flight after it, with something
that waits (`Waiting`). A call that keeps the time of such a row keeps `TextSince`. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {nm since : Nat}

/-- The connection `nm` is open after the log `l ++ es`, and its text waited after `l` and after every entry since. -/
def WaitedOn (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (l es : List TcpSettleEv) (nm : Nat) : Prop :=
  ∃ cs : Nat → List (Inc Msg), HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project (l ++ es))) cs (tcpCookieTags cookieKey) ∧
    nm ∈ names (toHostLog (project (l ++ es))) ∧
    ∃ (c : Inc Msg) (before after : List (Ev Msg)),
      current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, before) ∧
      current (cs nm) (subLog nm (toHostLog (project (l ++ es)))).length = some (c, after) ∧
      ended (proj (entries after)) = false ∧
      (∃ option : List Nat → Nat, (∀ v vs, option (v :: vs) = v) ∧
        TookScale option c.agreed (proj (entries after))) ∧
      StoodFrom (TextWaits c.agreed) (entries after) (entries before).length

/-- The connection stands with nothing in flight before an open window. TIME-WAIT reads no window. -/
structure Resting (row : conn.Conn Bf Rn) : Prop where
  four : HasFourTuple row.state
  past : row.send.iss.val < row.send.una.val
  una_next : row.send.una.val ≤ row.send.next.val
  next_max : row.send.next.val ≤ row.send.max.val
  idle : row.send.max = row.send.una
  window : row.state ≠ .TimeWait → row.send.window ≠ 0#u64

/-- And something waits. -/
structure Waiting (row : conn.Conn Bf Rn) : Prop extends Resting row where
  live : row.state ≠ .TimeWait
  waits : TcpLayerTopTimersWaits.Waits row

/-- A connection rests in its log as its row does. -/
private theorem resting {l : List (CallsEv Msg)} {own : Nat → List (Inc Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (rested : RestedWith false inc.agreed (entries inc.log)) : Resting row := by
  have wf := (rows.slot_wf _ _ active.1).connected four
  obtain ⟨past, idle, -⟩ := TcpLayerNothingLeft.row_acked active.2.2.2 four wf
    ((Bool.and_eq_true _ _).mp rested.1.1).2 rested.1.2
  exact ⟨four, past, wf.una_le_next, wf.next_le_max, idle.symm, fun live => of_decide_eq_false
    ((TcpLayerTopDataArriveQuietResidual.zeroWindowRegime_of_row_snd_sync (deviceMtu := deviceMtu) (l := l)
      (nm := slotRecordId i row) (lwB := bufLaw laws) (lwE := runsLaw laws) active.2.2.2.snd_sync four live past
      (wf.una_le_next.trans wf.next_le_max)).symm.trans rested.2)⟩

/-- The row of the connection before the call. -/
theorem WaitedOn.before (waited : WaitedOn config key cookieKey deviceMtu l es nm)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') {i : Usize} {old : conn.Conn Bf Rn}
    (slot : SlotSome mem s i old) (called : slotRecordId i old = nm) : Resting old := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨-, _, inv', -⟩ := rel'
  obtain ⟨cs, reads, named, c, _, _, before_, now_, live, ⟨option, first, took⟩, stood⟩ := waited
  have waited := stood.2 _ le_rfl stood.1
  obtain ⟨member, rfl⟩ := open_now reads named now_
  rw [project_append] at reads named inv' now_
  obtain ⟨-, _, whole⟩ := Uniq.current_mem _ _ _ _ before_
  rw [← whole, Uniq.entries_append, List.take_left' rfl] at waited
  obtain ⟨own, reads₀, rows, -, -⟩ := inv.witness
  obtain ⟨own', reads', rows', -, -⟩ := inv'.witness
  obtain ⟨_, _, inc₀, active, called₀, four, rested⟩ :=
    TcpLayerLate.row_before reads₀ rows.rows inv'.toRel reads' rows'.rows reads named member live stood.now.1.1 first took
      before_ ⟨⟨waited.1.1, waited.1.2.1⟩, waited.2.2⟩
  obtain rfl := TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff (called₀.trans called.symm)
  obtain rfl := SlotSome.unique slot active.1
  exact resting rows.rows active four rested

/-- The row of the connection after the call. -/
theorem WaitedOn.after (waited : WaitedOn config key cookieKey deviceMtu l es nm)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') :
    ∃ i row, SlotSome mem s' i row ∧ slotRecordId i row = nm ∧ Waiting row := by
  obtain ⟨-, _, inv, -⟩ := rel'
  obtain ⟨cs, reads, named, c, _, _, -, now_, live, ⟨option, first, took⟩, stood⟩ := waited
  obtain ⟨member, rfl⟩ := open_now reads named now_
  obtain ⟨own, reads₀, rows, -, -⟩ := inv.witness
  obtain ⟨i, row, inc, active, called, four, text, -⟩ :=
    text_row inv.toRel reads₀ rows.rows reads named member live first took stood.now
  obtain ⟨waits, open_⟩ := TcpLayerLate.waits_open inv.toRel rows.rows active four text.1
  exact ⟨i, row, active.1, called, { resting rows.rows active four ⟨⟨text.1.1, text.1.2.1⟩, text.2.2⟩ with
    live := by rcases open_ with is | is | is | is | is | is <;> rw [is] <;> nofun
    waits }⟩

/-- A call keeps `TextSince` when the row whose text waited through it still counts from the same time. -/
theorem TextSince.of_rows (from_ : TextSince mem s nm since)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm)
    (step : ∀ i old row, SlotSome mem s i old → SlotSome mem s' i row → slotRecordId i old = nm →
      slotRecordId i row = nm → Waiting row → TextWaitsFrom old since → TextWaitsFrom row since) :
    TextSince mem s' nm since := by
  obtain ⟨i, old, slot, called, from_⟩ := from_
  obtain ⟨_, row, slot', called', waiting⟩ := waited.after rel'
  obtain rfl := TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff (called'.trans called.symm)
  exact ⟨_, row, slot', called', step _ old row slot slot' called called' waiting from_⟩

end TcpTop
