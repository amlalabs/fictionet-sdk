import TcpLayer.Lemmas.Late.Rest.Plan
import TcpLayer.Lemmas.Late.Rest.Resting
import TcpLayer.Lemmas.Late.Rest.Tick
import TcpLayer.Lemmas.Late.Rest.Waits
import TcpLayer.Top.Calls.Relation
import TcpLayer.Top.Join.PrepareSteps

/-! # The time text waits from, over many writes of a row

`rest_steps`: each write of the planner to a row keeps it. `rows_resting` reads that at a host in the relation. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {since : Nat}

/-- Each write of `prepare` to a row keeps the time its text waits from. -/
theorem rest_steps (laws : TcpStorageLaws mem) {t : U64} : PrepareSteps mem t (RestKept (runsLaw laws)) where
  refl _ := .refl
  trans := .trans
  walked marked row := by
    unfold TcpLayerTopTimersDeferred.walkRow TcpLayerTopTimersDeferred.clrRow
    split
    · split
      · exact .of_frame {} fun _ _ waits => waits.of_frame fun _ => .inl rfl
      · exact .refl row
    · exact .refl row
  ticked _ _ := .of_tick
  planned _ := .of_plan_row
  reset row owes same := by
    by_cases closed : row.incarnation.state = .Closed
    · exact .of_ended (by simp [TcpEffect.Opened, closed])
    · exact .of_frame {} fun _ _ waits => waits.of_frame (.imp_left (same closed).trans)

/-- What the invariant says of a row whose text rests. -/
private theorem textCounts (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (rests : TextRests row) (from_ : TextFrom row since) :
    TextCounts (runsLaw laws) row since := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨own, reads, rows, -, due⟩ := inv.witness
  obtain ⟨inc, active, four, live, waits, -⟩ := rests_waits rows.rows slot rests
  obtain ⟨-, -, last, matched⟩ := id active
  have whole := rows.rows.slot_wf i row slot
  have wf := whole.connected four
  have row_reads := rows.reads slot last
  have notFast := TcpLayerTopTimersOfferRow.notFast_of_idle reads last matched four wf rests.una waits.1
  have quiet : ¬ Probes row := fun probes =>
    rests.window (TcpEffect.probing_iff.mp ((matched.window_probe_sync.asks four live).probing probes)).1
  exact {
    from_ with
    counted := (due.window_waits i row inc active).counted live ⟨waits.1, waits.2.1⟩
    sack := whole.sack_board
    mss := wf.congestion_wf.1
    retry_end := whole.flight.bounds.retry_end_le
    not_fast := notFast
    smss_pos := row_reads.mss_pos four
    cwnd_pos := (row_reads.mss_pos four).trans_le ((row_reads.cwnd_floor four).2 notFast)
    unprobed := (no_probe quiet).1
    unowed := (no_probe quiet).2
    mss_pos := (row_reads.mss_pos four).trans_le (matched.smss_le_send_mss four)
    initial := whole.initial_none }

/-- Rows that keep it so rest as before. -/
theorem rows_resting (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rows : RowsRel mem (fun _ => RestKept (runsLaw laws)) s s') : RowsRel mem (fun _ => Resting) s s' :=
  have one {i : Usize} {old row : conn.Conn Bf Rn} (slot : SlotSome mem s i old)
      (kept : RestKept (runsLaw laws) old row) : Resting old row := fun rests =>
    have ⟨before, keeps⟩ := kept rests
    ⟨before, fun since waits => (keeps since (textCounts rel slot before waits)).toTextFrom⟩
  ⟨fun i row slot => (rows.back i row slot).imp fun _ prior => ⟨prior.1, one prior.1 prior.2⟩,
    fun i old slot => (rows.forth i old slot).imp fun _ next => ⟨next.1, one slot next.2⟩, rows.count⟩

end TcpTop
