import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath

/-! The row's match and its records, aside from the path congestion
facts, are preserved by a write to the path MSS or IPv6 wait marker. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSentFrame (SendFields)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem RowMatchesInc.sendFields {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) (fields : SendFields) :
    RowMatchesInc deviceMtu lwB lwE l nm (fields.row row) inc := by
  have probes : WindowProbeSync (fields.row row) inc.agreed (entries inc.log) :=
    h.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl (TcpEffect.probing_frame rfl rfl)
  cases h; constructor <;> assumption

theorem RowMatchesInc.setPath {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) (pm : U64) :
    RowMatchesInc deviceMtu lwB lwE l nm (TcpLayerSentFrame.setPath pm row) inc :=
  RowMatchesInc.sendFields h { pathMss := some pm }

theorem DeferredOriginRowInv.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc) (fields : SendFields) :
    TcpLayerTopRowRecovery.DeferredOriginRowInv (fields.row row) inc := by
  cases h; constructor <;> assumption

theorem R1Row.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.R1Row row inc) (fields : SendFields) :
    TcpLayerTopRowRecovery.R1Row (fields.row row) inc := by
  cases h; constructor <;> assumption

theorem TimerStart.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.TimerStart row inc) (fields : SendFields) :
    TcpLayerTopRowRecovery.TimerStart (fields.row row) inc := by
  cases h; constructor <;> assumption

theorem HoldStart.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.HoldStart row inc) (fields : SendFields) :
    TcpLayerTopRowRecovery.HoldStart (fields.row row) inc := by
  cases h; constructor <;> assumption

theorem RowRecovery.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.RowRecovery row inc) (fields : SendFields) :
    TcpLayerTopRowRecovery.RowRecovery (fields.row row) inc := by
  cases h; constructor <;>
    first
    | assumption
    | solve_by_elim [DeferredOriginRowInv.sendFields, TimerStart.sendFields, HoldStart.sendFields,
        R1Row.sendFields]

theorem SynUnackedCong.sendFields {row : conn.Conn Bf Rn}
    (h : TcpLayerTopRowReads.SynUnackedCong row) (fields : SendFields) :
    TcpLayerTopRowReads.SynUnackedCong (fields.row row) := by
  cases h; constructor <;> assumption

theorem SynRecvCong.sendFields {row : conn.Conn Bf Rn}
    (h : TcpLayerTopRowReads.SynRecvCong row) (fields : SendFields) :
    TcpLayerTopRowReads.SynRecvCong (fields.row row) := by
  cases h; constructor <;> assumption

theorem SynRecvFresh.sendFields {row : conn.Conn Bf Rn}
    (h : TcpLayerTopRowReads.SynRecvFresh row) (fields : SendFields) :
    TcpLayerTopRowReads.SynRecvFresh (fields.row row) :=
  fun state => SynRecvCong.sendFields (h state) fields

theorem Fw1SynCong.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowReads.Fw1SynCong row inc) (fields : SendFields) :
    TcpLayerTopRowReads.Fw1SynCong (fields.row row) inc := fun state iss =>
  ⟨SynUnackedCong.sendFields (h state iss).1 fields, (h state iss).2⟩

theorem SynSentFresh.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowReads.SynSentFresh row inc) (fields : SendFields) :
    TcpLayerTopRowReads.SynSentFresh (fields.row row) inc := by
  cases h; constructor <;> assumption

theorem RowReads.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowReads.RowReads deviceMtu row inc) (fields : SendFields) :
    TcpLayerTopRowReads.RowReads deviceMtu (fields.row row) inc := by
  cases h; constructor <;>
    first
    | assumption
    | solve_by_elim [SynSentFresh.sendFields, SynRecvFresh.sendFields, Fw1SynCong.sendFields]

theorem RowSackCong.sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowSack.RowSackCong lwE row inc) (fields : SendFields) :
    TcpLayerTopRowSack.RowSackCong lwE (fields.row row) inc :=
  { h with cursor := fun four => (h.cursor four).of_same id rfl rfl rfl }

theorem FlightAtWireCut.sendFields {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry Msg)}
    (h : TcpLayerTopHandshakeIcmpSpecs.FlightAtWireCut lwE row a tr) (fields : SendFields) :
    TcpLayerTopHandshakeIcmpSpecs.FlightAtWireCut lwE (fields.row row) a tr := by
  cases h; constructor <;> assumption

theorem ArmedCut.sendFields {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry Msg)}
    (h : TcpLayerPathRetry.ArmedCut lwE row a tr) (fields : SendFields) :
    TcpLayerPathRetry.ArmedCut lwE (fields.row row) a tr := by
  obtain ⟨j, limit, armed⟩ := h
  refine ⟨j, limit, ?_⟩
  cases armed; constructor <;> assumption

theorem RowRetry.sendFields {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : TcpLayerPathRetry.RowRetry lwE row L) (fields : SendFields) :
    TcpLayerPathRetry.RowRetry lwE (fields.row row) L := by
  intro four inc last
  have old := h four inc last
  exact ⟨FlightAtWireCut.sendFields old.history fields, old.marked,
    fun armed => ArmedCut.sendFields (old.armed armed) fields, old.pending,
    old.once.of_row rfl rfl rfl, old.cursor⟩

theorem orphanDeadlineStep_sendFields {row : conn.Conn Bf Rn} {inc : Inc Msg} (fields : SendFields) :
    OrphanDeadlineStep row (fields.row row) inc inc := fun h => h

end TcpLayerSizeRefusal
