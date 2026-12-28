import RfcFormTcpHeldReadings
import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Lemmas.Timers.Finished.WakeFarFacts

/-! # The settings of a connection are the same in every reading of its log

The user's calls set them, and every reading has the calls of the record. R2 of the row is a count and a time. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {own cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv}

/-- The log of the row has the settings of the other reading, and its R2 is a count and a time. -/
theorem settings_of_row (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {i : Usize} {row : conn.Conn Bf Rn} {inc inc₀ : Inc Msg} (active : ActiveRowInc deviceMtu mem laws s own l i row inc₀)
    (named : slotRecordId i row ∈ names (toHostLog l)) (member : inc ∈ cs (slotRecordId i row))
    (live : ended inc.proto = false) (tcb₀ : Uniq.tcbsOf inc₀ ≠ []) (tcb : Uniq.tcbsOf inc ≠ []) :
    settingsNow tcpEndpointConfig (entries inc₀.log) = settingsNow tcpEndpointConfig (entries inc.log) ∧
      ∀ r2, r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig (entries inc₀.log)) = some r2 →
        ∃ n ms, r2 = .timeoutsAndElapsed n ms := by
  have last := TcpLayerTopTimersFinished.getLast?_of_not_ended (reads.1 _ named).2.1 member live
  refine ⟨(Uniq.settingsNow_of_held reads₀ named (rel.opened.first _) active.2.2.1
      (.inl (by rwa [Uniq.recordAt_tcbs (reads₀.1 _ named) active.2.2.1]))).trans
    (Uniq.settingsNow_of_held reads named (rel.opened.first _) last
      (.inl (by rwa [Uniq.recordAt_tcbs (reads.1 _ named) last]))).symm, fun r2 is_ => ?_⟩
  rw [active.2.2.2.settings_sync.2.2.1] at is_
  split at is_
  · cases is_
  · exact ⟨_, _, (Option.some.inj is_).symm⟩

end TcpLayerLate
