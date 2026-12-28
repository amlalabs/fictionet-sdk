import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Idle
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # TcpLayerTopHandshakeSynRecvDuePlus: RowRecords and LastRecords across a SYN-RECEIVED calm tick -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeRowSpecs (TcpRowsEquiv)
open TcpLayerStepClock (effNow stepped stepped_clock step_clock_eq)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowsInvPlusSteps
open TcpLayerTopFrame
open TcpLayerTopTimersTickRtoRmiQuiet
open TcpLayerArrive (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvDuePlus

/-! ## Section 2: `RowRecords` and `LastRecords` across a `SYN-RECEIVED` calm tick -/

/-- Across the calm-tick branch of `Conn::tick` on a `SYN-RECEIVED` row, either
the delayed-ACK timer fires (`a' = true`, discharging `FinAckOwed` via
`finAckOwed_of_owed`) or it stays (`a' = row.ack_owed` and `at' = row.timers.ack`,
preserving `FinAckOwed` via `finAckOwed_of_same`), so `rowRecords_of_append_finAckOwed`
carries `RowRecords` unconditionally. -/
theorem rowRecords_synRecv_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {inc : Inc Msg}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : RowRecords deviceMtu lwE row inc)
    (hsr : row.state = .SynReceived)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } })
    (hpt : pt' = seq.FAR ∨ pt' = rowI.timers.persist) :
    RowRecords deviceMtu lwE row1 inc := by
  have fields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have quiet := old.2.1.syn_timers_quiet (Or.inr hsr)
  have state : row1.state = row.state := by rw [hrow1]; exact fields.state
  have send : row1.send = row.send := by rw [hrow1]; exact fields.send
  have hnss : row1.state ≠ .SynSent := by rw [state, hsr]; exact conn.State.noConfusion
  obtain ⟨ack, timer⟩ : rowI.ack_owed = row.ack_owed ∧ rowI.timers.ack = row.timers.ack :=
    fields.delayed_ack.kept_of (fun h => by
      rcases h.1 with hs | hs | hs <;> (change row.state = _ at hs; rw [hsr] at hs; cases hs))
  have notDue : ¬ (rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val) := by
    rw [timer, quiet.1]
    exact fun h => Nat.lt_irrefl _ h.2
  rw [ite_eq_right notDue] at hack_s
  have owed : row.ack_owed = true → row1.ack_owed = true := fun h => by
    rw [hrow1, hack_s.1, ack, h]
  have hfinAck : TcpLayerTopRowReads.FinAckOwed row → TcpLayerTopRowReads.FinAckOwed row1 := fun oldFin =>
    TcpLayerTopRowReads.finAckOwed_of_same oldFin state
      (by rw [hrow1]; exact congrArg (·.fin) fields.recv)
      (by rw [hrow1, hack_s.2, timer]) owed
  have hsynack : TcpLayerTopRowReads.SynAckAckOwed row inc → TcpLayerTopRowReads.SynAckAckOwed row1 inc :=
    fun first => TcpLayerTopRowReads.synAckAck_of_step first state id
      (by rw [send]) (by rw [send]) owed (by rw [send])
      (by rw [hrow1]; exact congrArg (·.first_syn_ack) fields.send_cold)
      (fun _ _ flag => .inr ⟨by simpa only [hrow1, hack_s.1, ack] using flag, fun _ => id⟩)
  have hsynT : TcpLayerTopRowReads.SynTimersQuiet row1 := fun _ => by
    rw [hrow1]
    refine ⟨hack_s.2.trans (timer.trans quiet.1), ?_, fields.probes_unanswered.trans quiet.2.2⟩
    exact hpt.elim id (fun same => same.trans (fields.timers_persist.trans quiet.2.1))
  subst hrow1
  rcases hk with rfl | ⟨r1, _, rfl, rearmed⟩
  all_goals try rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩
  all_goals apply rowRecords_of_append_finAckOwed (es := []) (synTimers := fun _ => hsynT) old
  all_goals first
    | exact fun o => o.append_quiet (es := []) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)
    | exact fun u => u.of_same id rfl rfl rfl rfl rfl
    | rfl
    | exact SendColdKept.of_eq rfl
    | exact RetransKept.of_eq rfl
    | exact hle_now
    | exact fun st => absurd st hnss
    | exact hfinAck
    | exact hsynack
    | exact fun o => TcpLayerTopRowReads.rtoArmed_of_same o rfl rfl rfl rfl rfl rfl hle_now
    | exact id
    | simp

/-- `LastRecords` across the calm-tick branch of `Conn::tick` on a `SYN-RECEIVED` row. -/
theorem lastRecords_synRecv_calm_tick {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row rowI row1 : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now : U64} {a' : Bool} {at' pt' wt' : U64}
    (old : LastRecords deviceMtu lwE row L)
    (hsr : row.state = .SynReceived)
    (hle_now : row.now.val ≤ now.val)
    (hk : TcpLayerTopTimersTickCalmIdle.IdleKept
      ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } : conn.Conn Bf Rn)
      rowI now)
    (hack_s : if rowI.timers.ack.val ≤ now.val ∧ rowI.timers.ack.val < seq.FAR.val
      then a' = true ∧ at' = seq.FAR
      else a' = rowI.ack_owed ∧ at' = rowI.timers.ack)
    (hrow1 : row1 = { rowI with
      incarnation.ack_owed := a',
      incarnation.timers := { rowI.timers with ack := at', persist := pt', wake := wt' } })
    (hpt : pt' = seq.FAR ∨ pt' = rowI.timers.persist) :
    LastRecords deviceMtu lwE row1 L := by
  have fields := TcpLayerTopTimersTickCalmIdle.idleKept_fields hk
  have hst : row1.state = row.state := by
    rw [hrow1]; exact fields.state
  exact old.of_kept
    (fun _ _ r => rowRecords_synRecv_calm_tick r hsr hle_now hk hack_s hrow1 hpt)
    (fun _ => OrphanDeadlineRead.of_noClosingTimer (Or.inl (by rw [hst, hsr]; exact conn.State.noConfusion)))
    (fun retry => retry.of_send (by rw [hrow1]; exact fields.flight) (by rw [hrow1]; exact fields.send)
      (by rw [hrow1]; exact fields.agreed) hst)
    (expiry := fun expiry => expiry.frame hst (by rw [hrow1]; exact fields.timers_retransmit))

#print axioms rowRecords_synRecv_calm_tick

#print axioms lastRecords_synRecv_calm_tick

end TcpLayerTopHandshakeSynRecvDuePlus
