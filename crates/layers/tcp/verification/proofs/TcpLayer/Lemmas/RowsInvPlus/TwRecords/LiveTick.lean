import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Inv.PathRetry.Kept

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopCloseArriveCommon TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowsInvPlusSteps

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusClose

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}

/-! ## TIME-WAIT tick that logs nothing (`TwPreserved`)

The arrival tick on a live TIME-WAIT row whose deadline is not reached (the calm
`Conn::tick` branch or no timer due) keeps every field the records read
(`TwPreserved`), but for the clock, which only moves forward, and the unanswered
probes, which can only drop from TIME-WAIT's zero. The log is unchanged. -/

/-- `RowRecords` across a TIME-WAIT tick that keeps `TwPreserved`, against the same record. -/
theorem rowRecords_tw_preserved
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row r1 : conn.Conn Bf Rn} {inc : Inc Msg} {now1 : U64}
    (old : RowRecords deviceMtu lwE row inc)
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    RowRecords deviceMtu lwE r1 inc := by
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hst : r1.state = row.state := keeps.state.trans htw.symm
  have notSynRecv : r1.state ≠ .SynReceived := by rw [keeps.state]; exact conn.State.noConfusion
  have hfh : row.retrans.first_handoff = .None :=
    (old.1.deferred_origin h4t).non_live_no_handoff (Or.inr (Or.inr htw))
  have hprobes : r1.probes_unanswered = row.probes_unanswered := by
    have zero : row.incarnation.probes_unanswered = 0#u8 := old.2.1.tw_probes_zero htw
    have bound := keeps.probes_le
    change r1.incarnation.probes_unanswered.val ≤ row.incarnation.probes_unanswered.val at bound
    change r1.incarnation.probes_unanswered = row.incarnation.probes_unanswered
    rw [zero] at bound ⊢
    apply UScalar.eq_of_val_eq
    exact Nat.eq_zero_of_le_zero bound
  have over (f : TcpLayerTopRowRecovery.Timed r1) : False := f.2 keeps.state
  exact rowRecords_of_append_finAckOwed
    (timerStart := fun _ => ⟨fun f => (over f).elim, fun f => (over f).elim, fun f => (over f).elim⟩)
    (holdStart := fun _ => .of_not_timed over)
    (iwRow := fun _ => TcpLayerTopRowIwCount.IwCount.of_tw keeps.state)
    (ltRow := fun _ => TcpLayerTopRowIwCount.LtCredit.of_tw keeps.state)
    (inc' := inc) (es := [])
    (may := (·.of_same keeps.send keeps.flight))
    (advisedKept := fun run => by
      rcases run with lt | held
      · rw [keeps.send, huna_max] at lt; exact absurd lt (Nat.lt_irrefl _)
      · rw [keeps.retrans, hfh] at held; cases held)
    (rxtEq := by rw [keeps.send_cold]) (fsaEq := by rw [keeps.send_cold]) (earlyEq := keeps.early)
    (resendEq := keeps.resend) (creditEq := by rw [keeps.send_cold]) (limitedEq := fun h => by rw [keeps.cold_limited]; exact h) (budgetEq := by rw [keeps.send_cold])
    (sentEq := by rw [keeps.send_cold]) (partialEq := by rw [keeps.send_cold])
    (isnDue := fun _ => isnDuePassive_of_tw keeps.state)
    (fastRu := fun o => fastRecoverLtRu_of_same o hst keeps.agreed keeps.congestion keeps.ecn_red)
    (isnKept := fun h => by rw [keeps.state] at h; rcases h with h | h <;> cases h)
    (unheld := fun _ => synRecvUnheld_of_state notSynRecv)
    (synTimers := fun _ => synTimersQuiet_of_state ⟨by rw [keeps.state]; exact conn.State.noConfusion,
      notSynRecv⟩)
    (cursor := fun _ => timeoutResendCursor_of_not_timeout (by
      rw [keeps.congestion]
      exact old.1.resent_sync.not_timeout h4t (Nat.le_of_eq (congrArg UScalar.val huna_max.symm))))
    old hst keeps.send keeps.congestion
    (.of_eq keeps.retrans) (SendColdKept.of_eq keeps.send_cold) keeps.agreed keeps.ends keeps.keep_alive_ms
    hprobes keeps.ecn_ece (by rw [keeps.now]; exact hle) keeps.challenge
    (fun hss => absurd hss (by rw [keeps.state]; exact conn.State.noConfusion))
    (by rw [keeps.retrans]) keeps.probe_answered rfl
    (fun _ => crossingTaken_of_not_synRecv notSynRecv)
    (fun _ => crossingAwaited_of_not_synRecv notSynRecv)
    (fun before _ => by
      rw [show r1.agreed = row.agreed from keeps.agreed, show r1.karn = row.karn from keeps.karn,
        show r1.send = row.send from keeps.send]
      exact before h4t)
    (fun est => rtoEst_of_same est (fun _ => h4t) keeps.rtt rfl)
    keeps.last_send (by rw [keeps.sacked]) rfl (List.append_nil _).symm
    (fun _ he => by simp at he) (fun _ he => by simp at he) id
    (by rw [keeps.recv]) (by rw [keeps.recv]) (by rw [keeps.recv]) (by rw [keeps.reopen])
    (fun _ => finAckOwed_of_tw keeps.state) keeps.last_ack_sent
    (by simp only [TcpLayerUser.connSynTimestampOffer, conn.Conn.offer_timestamps, keeps.send_cold,
      keeps.settings])
    (by rw [keeps.send_cold]) (by rw [keeps.send_cold])
    (fun _ => closingNoText_of_not_closing (by rw [keeps.state]; exact conn.State.noConfusion))
    (fun origin => DeferredOriginRowInv.of_timeWait keeps.state (by rw [keeps.retrans]; exact hfh)
      origin.syn_prefix_sync
      (origin.idle_probe_far.of_send (fun _ => h4t) keeps.send (by rw [keeps.retrans])))
    (fun _ _ hcase _ => by
      exfalso
      rcases hcase with hlt | hd
      · rw [keeps.send, huna_max] at hlt
        exact Nat.lt_irrefl _ hlt
      · rw [keeps.retrans, hfh] at hd
        cases hd)
    (fun _ => synAckAck_of_tw keeps.state) (fun _ => seatReads_of_tw keeps.state)
    (fun _ => rtoArmed_of_una_eq_max (by rw [keeps.send]; exact huna_max))
    (fun _ => issGuard_of_tw keeps.state)
    (by rw [keeps.recv_cold]) (by rw [keeps.recv])

/-- `LastRecords` across a TIME-WAIT tick that keeps `TwPreserved`, against the same records. -/
theorem lastRecords_tw_preserved
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row r1 : conn.Conn Bf Rn} {L : List (Inc Msg)} {now1 : U64}
    (old : LastRecords deviceMtu lwE row L)
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    LastRecords deviceMtu lwE r1 L := by
  refine { last := fun inc hlast => rowRecords_tw_preserved (old.last inc hlast) htw keeps hle huna_max
           orphan_deadline := ?_
           retry := old.retry.of_send keeps.flight keeps.send keeps.agreed (keeps.state.trans htw.symm)
           expiry := old.expiry.frame (keeps.state.trans htw.symm) keeps.timer_retransmit }
  intro _ _ _ state
  rw [keeps.state] at state
  cases state

/-- `RecordsInv` across a single-slot TIME-WAIT tick that keeps `TwPreserved`; the records
`cs` are unchanged. -/
theorem recordsInv_tw_preserved {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row r1 : conn.Conn Bf Rn} {now1 : U64}
    (hold : RecordsInv deviceMtu laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some r1))
    (htw : row.state = .TimeWait)
    (keeps : TwPreserved row r1 now1)
    (hle : row.now.val ≤ now1.val)
    (huna_max : row.send.una = row.send.max) :
    RecordsInv deviceMtu laws s' cs := by
  have hid : slotRecordId at_ r1 = slotRecordId at_ row :=
    by unfold slotRecordId; rw [keeps.generation]
  refine recordsInv_step hold count other (fun _ _ => rfl) hslot at_row (fun last => ?_)
    (fun _ => .of_four (by rw [keeps.state]; trivial))
  rw [hid]
  exact lastRecords_tw_preserved last htw keeps hle huna_max

#print axioms recordsInv_tw_preserved

end TcpLayerTopRowsInvPlusClose
