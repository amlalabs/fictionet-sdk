import TcpLayer.Lemmas.Flight.MovedRetry
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.RowsInvPlus.Kit

/-! # A row whose table moved keeps its clauses -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerFlight

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem}

/-- The record of a row does not read the table. -/
theorem rowMatches_flight {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    (flight : flight.Flight Rn) {inc : Inc Msg} :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { row with flight } inc ↔
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc :=
  ⟨fun h => { h with window_probe_sync := h.window_probe_sync.row_frame And.intro rfl rfl },
    fun h => { h with window_probe_sync := h.window_probe_sync.row_frame And.intro rfl rfl }⟩

theorem Moved.slot {row : conn.Conn Bf Rn} {flight : flight.Flight Rn}
    (moved : Moved (runsLaw laws) row.flight flight) {config : RowPlaces}
    {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    (slot : RowSlotWf deviceMtu laws config last l nm row) :
    RowSlotWf deviceMtu laws config last l nm { row with flight } := by
  have matched : ∀ {goal : Inc Msg → Prop}, (∃ inc, last = some inc ∧
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc ∧ goal inc) →
      ∃ inc, last = some inc ∧
        RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { row with flight } inc ∧ goal inc :=
    fun ⟨inc, here, same, rest⟩ => ⟨inc, here, (rowMatches_flight flight).mpr same, rest⟩
  exact { slot with
    listener := fun listens => ⟨(slot.listener listens).1, matched (slot.listener listens).2⟩
    connected := fun four =>
      { slot.connected four with matched := matched (slot.connected four).matched }
    flight := ⟨moved.wf slot.flight.bounds, by
      have same := slot.flight.beforeSyn
      rw [moved.marks]
      exact same⟩ }

/-- The row records read only the marks of a path retry. -/
private theorem Moved.row_records {row : conn.Conn Bf Rn} {flight : flight.Flight Rn}
    (moved : Moved (runsLaw laws) row.flight flight) {inc : Inc Msg}
    (h : RowRecords deviceMtu (runsLaw laws) row inc) :
    RowRecords deviceMtu (runsLaw laws) { row with flight } inc := by
  obtain ⟨start, stop, fin⟩ : flight.retry_at = row.flight.retry_at ∧
      flight.retry_end = row.flight.retry_end ∧ flight.retry_fin = row.flight.retry_fin := by
    rw [moved.marks]; exact ⟨rfl, rfl, rfl⟩
  exact TcpLayerTopRowsInvPlusSteps.rowRecords_of_append
    (may := fun h => by
      simpa only [TcpLayerTopRowRecovery.MaySendUna, TcpLayerTopRowRecovery.RetryOwesUna, start,
        stop, fin] using h) (iwRow := fun h =>
    h.of_same id rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (TcpLayerTopRowIwCount.IwLogKept.rfl _)) (es := []) h rfl rfl rfl rfl
    (TcpLayerTopRowsInvPlusSteps.SendColdKept.of_eq rfl) rfl rfl rfl rfl rfl (Nat.le_refl _) rfl
    (fun st => TcpLayerTopRowReads.synSent_of_same h.2.1.syn_sent id id rfl rfl rfl rfl rfl rfl rfl id
      rfl rfl (Nat.le_refl _) rfl rfl rfl id rfl rfl
      (fun os => TcpLayerTopRowReads.ourSynIss_of_send os rfl) rfl rfl id id id (fun _ => id) st)
    rfl rfl rfl id id id id rfl rfl rfl (by simp) (by simp) (by simp) id
    rfl rfl rfl rfl rfl rfl id rfl rfl rfl rfl id rfl rfl rfl rfl rfl rfl

theorem Moved.records {row : conn.Conn Bf Rn} {flight : flight.Flight Rn}
    (moved : Moved (runsLaw laws) row.flight flight) {L : List (Inc Msg)}
    (records : LastRecords deviceMtu (runsLaw laws) row L) :
    LastRecords deviceMtu (runsLaw laws) { row with flight } L :=
  records.of_kept (fun _ _ => moved.row_records) (retry := fun old four inc here =>
    moved.retry (old four inc here))

end TcpLayerFlight
