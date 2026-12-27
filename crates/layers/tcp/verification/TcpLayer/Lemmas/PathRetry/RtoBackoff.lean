import TcpLayer.Lemmas.PathRetry.Cancel
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Cond.TimeoutStepOk
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Quiet
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.OnTimeBackoffOfStep
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Cookie.Tag

/-! # The path retry across an RTO backoff

`retransmit_timeout` cancels the path retry first (`Flight::cancel_retry`)
and keeps SND.UNA, SND.MAX, the sent FIN and the state; the record's last log
grows by the backoff entries (`rtoEntries`), none a segment of ours or a path
confirmation, and they keep the send state (`proj_backoff`, `sndState_cw`).
So the retry of the row against the new log holds in every state the backoff
runs in (`retry_rto_backoff`), from the shape of the run (`tick_rto_shape`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot (SlotInv)
open TcpLayerTopTimersTickRtoShape (TickRtoBackoff tick_rto_shape)
open TcpLayerTopTimersTickRtoCond (rtoEntries)
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerTopTimersTickRtoRmiLog (mem_backoff)
open TcpLayerTopFrame
open TcpLayerTopDataGeneralGoLog (entries_map_entry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerPathRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The path retry across an RTO backoff**: `retransmit_timeout` cancels
the retry and keeps SND.UNA, SND.MAX, the sent FIN and the state; the log
grows by the backoff entries, none a segment of ours. -/
theorem retry_rto_backoff
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {slot : Usize}
    {row row1 : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hinv : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao slot row)
    (hbr : TickRtoBackoff row clk)
    (hrun : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row clk = ok row1)
    (oldRetry : RowRetry (runsLaw laws) row (init ++ [inc])) :
    let es := rtoEntries inc row row1.congestion clk
    RowRetry (runsLaw laws) row1 (init ++ [Inc.appendOwn inc (es.map Ev.entry)]) := by
  show RowRetry (runsLaw laws) row1
    (init ++ [Inc.appendOwn inc ((rtoEntries inc row row1.congestion clk).map Ev.entry)])
  obtain ⟨_, backoffRun⟩ :=
    tick_rto_shape
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      hinv rfl hbr hrun
  have kept := backoffRun.effects.preserved
  have una : row1.send.una = row.send.una := by exact kept .sendUna (by decide)
  have max : row1.send.max = row.send.max := by exact kept .sendMax (by decide)
  have state : row1.state = row.state := by exact kept .state (by decide)
  have logEq : (Inc.appendOwn inc ((rtoEntries inc row row1.congestion clk).map Ev.entry)).proto =
      cwOpt (!TcpLayerTopTimersTickRtoShape.rtoProbe row && ectEver inc.proto) clk.val
        inc.proto := by
    change proj (entries (Inc.appendOwn inc ((rtoEntries inc row row1.congestion clk).map Ev.entry)).log) = _
    rw [appendOwn_entries, entries_map_entry, rtoEntries, proj_backoff]
    rfl
  refine RowRetry.cancelled (es := rtoEntries inc row row1.congestion clk) oldRetry
    backoffRun.effects.flight una max
    (by exact kept .sendFin (by decide)) (fun four => by rwa [state] at four) rfl
    (by rw [appendOwn_entries, entries_map_entry]) ?_ ?_ ?_
  · intro four pos low high
    have before := (oldRetry (by rwa [state] at four) inc (by simp)).history.outstanding pos
      (by rwa [una] at low) (by rwa [max] at high)
    change TcpProtoSpec.outstanding (sndState (Inc.appendOwn inc ((rtoEntries inc row row1.congestion clk).map Ev.entry)).agreed
      (Inc.appendOwn inc ((rtoEntries inc row row1.congestion clk).map Ev.entry)).proto) _ = true
    rw [logEq, sndState_cw]
    exact before
  · intro e found z m same
    change e ∈ rtoEntries inc row row1.congestion clk at found
    rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases same
  · intro e found t' n same
    change e ∈ rtoEntries inc row row1.congestion clk at found
    rcases mem_backoff found with rfl | ⟨_, rfl⟩ | rfl | rfl | rfl <;> cases same

end TcpLayerPathRetry
