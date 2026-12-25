import RfcFormTcpCalls
import TcpLayer.Lemmas.Late.DeferredAlike
import TcpLayer.Lemmas.Late.Resend
import TcpLayer.Lemmas.Recoverable.ConnLogs

/-! # Every reading of the log says alike whether a connection's retransmission timer runs

`timerRuns_in_readings`: a row whose timer runs in the invariant's own reading has it running in every reading, also
in one that takes another Window Scale. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {own cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv}

/-- A row whose retransmission timer runs in the invariant's own reading has it running in every reading. -/
theorem timerRuns_in_readings (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc₀ : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l at_ row inc₀)
    (runs : (earliestRtoPosition inc₀.agreed (entries inc₀.log)).isSome = true)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey)) :
    timerRuns cs (toHostLog l) (slotRecordId at_ row) = true := by
  have named := active.2.2.2.in_names
  have last₀ := active.2.2.1
  have member₀ := List.mem_of_getLast? last₀
  obtain ⟨_, waits⟩ := Option.isSome_iff_exists.mp runs
  have tcb₀ := holds_of_waits rel reads₀ rows reads₀ named member₀ active.2.2.2.not_ended waits
  obtain ⟨inc, last⟩ : ∃ inc, (cs (slotRecordId at_ row)).getLast? = some inc := by
    obtain ⟨⟨_, _, is, -⟩, -⟩ := reads.1 _ named
    exact ⟨_, List.getLast?_eq_some_getLast (by rw [is]; exact List.cons_ne_nil _ _)⟩
  have tcb : Uniq.tcbsOf inc ≠ [] := by
    rwa [← Uniq.recordAt_tcbs (reads.1 _ named) last, recordAt_same_reading rel reads₀ rows reads named,
      Uniq.recordAt_tcbs (reads₀.1 _ named) last₀]
  obtain ⟨same, front₁, front₂, tail, log₁, log₂, -, -, start⟩ :=
    fronts_alike rel reads₀ rows reads named last₀ last tcb₀ tcb
  obtain ⟨_, _, _, trace⟩ := (reads₀.1 _ named).2.2.2.2.2.2.2.2 inc₀ member₀
  have shape : ShapeOk (entries inc₀.log) := trace.1
  have events : ∀ pe ∈ withPrefix (proj (entries inc₀.log)), _ := trace.events_ok
  have segments : proj (entries inc₀.log) = proj (entries inc.log) := same
  rw [log₁] at runs shape events segments
  rw [log₂, SendStream.proj_append, SendStream.proj_append] at segments
  unfold timerRuns
  rw [TcpLayerTopRecoverable.current_of_recReads_last (reads.1 _ named) last]
  change (earliestRtoPosition inc.agreed (entries inc.log)).isSome = true
  rw [log₂, ← earliestRtoPosition_alike (List.append_cancel_right segments) start.origin
    (fun e member => shape e (List.mem_append_right _ member)) events]
  exact runs

end TcpLayerLate
