import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath

/-! # Row facts that read no path MSS

The row's match against its log (`RowMatchesInc`) and its records but the
path facts (`RowRecovery`, `RowReads`, `RowSackCong`, the path retry and the
orphan deadline) read no `send_cold.path_mss`: they hold of the row with its
path MSS set (`setPath`) when they hold of the row. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSentFrame (setPath)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerSizeRefusal

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

theorem RowMatchesInc.setPath {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) (pm : U64) :
    RowMatchesInc deviceMtu lwB lwE l nm (setPath pm row) inc := by
  cases h; constructor <;> assumption

theorem DeferredOriginRowInv.setPath {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.DeferredOriginRowInv row inc) (pm : U64) :
    TcpLayerTopRowRecovery.DeferredOriginRowInv (setPath pm row) inc := by
  cases h; constructor <;> assumption

theorem R1Row.setPath {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.R1Row row inc) (pm : U64) :
    TcpLayerTopRowRecovery.R1Row (setPath pm row) inc := by
  cases h; constructor <;> assumption

theorem RowRecovery.setPath {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowRecovery.RowRecovery row inc) (pm : U64) :
    TcpLayerTopRowRecovery.RowRecovery (setPath pm row) inc := by
  cases h; constructor <;>
    first
    | assumption
    | solve_by_elim [DeferredOriginRowInv.setPath, R1Row.setPath]

theorem SynUnackedCong.setPath {row : conn.Conn Bf Rn}
    (h : TcpLayerTopRowReads.SynUnackedCong row) (pm : U64) :
    TcpLayerTopRowReads.SynUnackedCong (setPath pm row) := by
  cases h; constructor <;> assumption

theorem SynRecvCong.setPath {row : conn.Conn Bf Rn}
    (h : TcpLayerTopRowReads.SynRecvCong row) (pm : U64) :
    TcpLayerTopRowReads.SynRecvCong (setPath pm row) := by
  cases h; constructor <;> assumption

theorem SynRecvFresh.setPath {row : conn.Conn Bf Rn}
    (h : TcpLayerTopRowReads.SynRecvFresh row) (pm : U64) :
    TcpLayerTopRowReads.SynRecvFresh (setPath pm row) :=
  fun state => SynRecvCong.setPath (h state) pm

theorem Fw1SynCong.setPath {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowReads.Fw1SynCong row inc) (pm : U64) :
    TcpLayerTopRowReads.Fw1SynCong (setPath pm row) inc := fun state iss =>
  ⟨SynUnackedCong.setPath (h state iss).1 pm, (h state iss).2⟩

theorem SynSentFresh.setPath {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowReads.SynSentFresh row inc) (pm : U64) :
    TcpLayerTopRowReads.SynSentFresh (setPath pm row) inc := by
  cases h; constructor <;> assumption

theorem RowReads.setPath {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowReads.RowReads deviceMtu row inc) (pm : U64) :
    TcpLayerTopRowReads.RowReads deviceMtu (setPath pm row) inc := by
  cases h; constructor <;>
    first
    | assumption
    | solve_by_elim [SynSentFresh.setPath, SynRecvFresh.setPath, Fw1SynCong.setPath]

theorem RowSackCong.setPath {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowSack.RowSackCong lwE row inc) (pm : U64) :
    TcpLayerTopRowSack.RowSackCong lwE (setPath pm row) inc := by
  cases h; constructor <;> assumption

theorem FlightAtWireCut.setPath {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry Msg)}
    (h : TcpLayerTopHandshakeIcmpSpecs.FlightAtWireCut lwE row a tr) (pm : U64) :
    TcpLayerTopHandshakeIcmpSpecs.FlightAtWireCut lwE (setPath pm row) a tr := by
  cases h; constructor <;> assumption

theorem ArmedCut.setPath {row : conn.Conn Bf Rn} {a : Agreed} {tr : List (Entry Msg)}
    (h : TcpLayerPathRetry.ArmedCut lwE row a tr) (pm : U64) :
    TcpLayerPathRetry.ArmedCut lwE (setPath pm row) a tr := by
  obtain ⟨j, limit, armed⟩ := h
  refine ⟨j, limit, ?_⟩
  cases armed; constructor <;> assumption

theorem RowRetry.setPath {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    (h : TcpLayerPathRetry.RowRetry lwE row L) (pm : U64) :
    TcpLayerPathRetry.RowRetry lwE (setPath pm row) L := by
  intro four inc last
  have old := h four inc last
  exact ⟨FlightAtWireCut.setPath old.history pm, old.marked,
    fun armed => ArmedCut.setPath (old.armed armed) pm, old.pending⟩

theorem orphanDeadlineStep_setPath {row : conn.Conn Bf Rn} {inc : Inc Msg} (pm : U64) :
    OrphanDeadlineStep row (setPath pm row) inc inc := fun h => h

end TcpLayerSizeRefusal
