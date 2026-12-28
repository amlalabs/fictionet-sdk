import TcpLayer.Lemmas.Late.Window.Open
import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Lemmas.Row.Recovery.ProbeTimer
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Backoff.Persist
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Due
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet

/-! # What waits for the window over the back-off of a segment that was put off

`WaitingRowFields.window_waits` read on the row's own log: the log says what the row says of a closed window, and the
retransmission timer that ran out for a probe counts for it (`RowRecovery.put_off_of_begun`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersTickCloseLog (CloseEntry closeEntry_time closeEntry_waitQuiet)

set_option autoImplicit false

namespace TcpLayerTopTimersTickDeferredReceipt

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-- The back-off logs what a closing tick may log, at the time of the tick. -/
theorem waitingBackoff_closeEntry {row : conn.Conn Bf Rn} {now : U64} :
    ∀ e ∈ (waitingBackoffEntries row now : List (Entry Msg)), CloseEntry now.val e := by
  have all (advice report : Bool) : ∀ e ∈ (TcpLayerTopTimersRtoRfc.rtoBackoffEntries now.val none false advice report :
      List (Entry Msg)), CloseEntry now.val e := by
    cases advice <;> cases report <;>
      simp [TcpLayerTopTimersTickRtoRmiLog.rtoBackoffEntries_eq, TcpLayerTopTimersTickRtoRmiLog.backoffRest, CloseEntry]
  exact all _ _

/-- The back-off of a segment that the layer below put off keeps the clause on what waits for the window. -/
theorem backoff_window_waits {l l' : List (CallsEv Msg)} {nm : Nat} {P : Prop} {row rowI row1 marked : conn.Conn Bf Rn}
    {inc : Inc Msg} {rtt : fictionet_core.rtt.Tcp} {deadline now : U64}
    (fields : WaitingRowFields row rowI row1 marked rtt deadline now) (kept : WindowWaits row inc.agreed (entries inc.log))
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (after : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm row1
      (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)))
    (recovery : RowRecovery row inc) (waits : TcpLayerTopTimersTickRow.WaitsAgree row inc)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) (wf : ConnectedRowWfWith laws P row)
    (put : row.retrans.first_handoff = .Deferred) (later : row.now.val ≤ now.val)
    (una_since : row1.retrans.una_since = row.retrans.una_since)
    (reached : row.timers.retransmit.val ≤ now.val ∧ row.timers.retransmit.val < seq.FAR.val)
    (doubled : rtt.rto.val = min 60000 (2 * row.rtt.rto.val))
    (dead : deadline.val = min (now.val + rtt.rto.val) seq.FAR.val) :
    WindowWaits row1 inc.agreed (entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log) := by
  have log : entries (Inc.appendOwn inc ((waitingBackoffEntries row now).map Ev.entry)).log =
      entries inc.log ++ waitingBackoffEntries row now := by
    rw [appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have whole := (after.rto_sync (by rw [fields.state]; exact four)).2.2
  rw [appendOwn_agreed, log] at whole
  rw [log]
  have logged := waitingBackoff_closeEntry (row := row) (now := now)
  obtain ⟨advice, report, form⟩ : ∃ advice report, (waitingBackoffEntries row now : List (Entry Msg)) =
      TcpLayerTopTimersRtoRfc.rtoBackoffEntries now.val none false advice report := ⟨_, _, rfl⟩
  rw [form] at whole logged ⊢
  have stall := matched.window_probe_sync.stall four open_
  refine fields.window_waits kept (fun e found => closeEntry_waitQuiet (logged e found))
    (fun e found => (wf.una_since.trans later).trans_eq (closeEntry_time (logged e found)).symm) later wf.una_since una_since
    reached wf.rto_max doubled dead
    (by_contra fun probed => nomatch put.symm.trans ((matched.window_probe_sync.asks four open_).handoff probed))
    (TcpLayerNothingLeft.not_dataWaits matched four wf) (fun rested => rested.window matched four wf open_)
    (fun rested begun => (rested.1.windowWaits.mp ((waits.window open_).trans ((stall rested.shut).waits begun))).1)
    fun waiting counts => ?_
  have rested : RestedWith true inc.agreed (entries inc.log) := ⟨⟨waiting.1.1, waiting.1.2.1⟩, waiting.2⟩
  exact againBy_backoff (rested.1.windowWaits.mpr waiting)
    (recovery.put_off_of_begun matched.window_probe_sync waits four open_ rested.shut put
      (fields.probe_since ▸ counts.2.1))
    (by rw [fields.timers_retransmit, dead, fields.rtt]; exact Nat.min_le_left _ _) whole

end TcpLayerTopTimersTickDeferredReceipt
