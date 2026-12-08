import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Reopen.Rfc.ReopenCarriedTransport
import TcpLayer.Lemmas.Close.Arrive.Spec.ReopenFromTimeWaitFrameSpec
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Rel.SendBufWf
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.DeferredOrigin.Rx.OfTimeWait
import TcpLayer.Lemmas.Row.IdleProbeFar
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.FirstSynAck
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.FastGate.Frames.OfSameOrNo
import TcpLayer.Lemmas.Row.Recovery.FastGate.Idle
import TcpLayer.Lemmas.Row.Recovery.R1.Rx
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Round
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.Steps
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.RecvColdEmpty
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Conn.TimersNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseArriveTwClassify

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusClose

section PureLogHelpers

variable {M Bf Rn Rw Ow : Type}

/-- Every `TIME-WAIT` row matched to `inc` has `established inc.agreed inc.proto = true`. -/
theorem established_of_timeWait_row
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l)
    (hact : ActiveRowInc mem laws s cs l i row inc)
    (htw : row.state = .TimeWait) :
    established inc.agreed inc.proto = true := by
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hnss : row.state ≠ .SynSent := by rw [htw]; exact conn.State.noConfusion
  have ⟨_, _, hlast, hrmi⟩ := hact
  obtain ⟨huna_max, -, -, -, -, -, -, hiss_lt_una, -⟩ :=
    TcpLayerTopCloseArriveCommon.timeWait_send_facts hR hRows hNb hact htw
  obtain ⟨rs, hrs, _⟩ := hrmi.rcv_sync h4t hnss
  have hinc_mem := List.mem_of_getLast? hlast
  obtain ⟨_, _, _, het_inc⟩ :=
    (hR.1 (slotRecordId i row) hrmi.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hpeer : (peerSyn inc.proto).isSome = true := by
    have trace := TcpLayerTopCloseArriveTwSpec.receiveState_isSome_iff_peerSyn_of_valid
      het_inc.events_ok
    change (receiveState inc.agreed inc.proto).isSome = (peerSyn inc.proto).isSome at trace
    rw [hrs] at trace
    exact trace.symm
  have hiss_lt : row.send.iss.val < row.send.max.val := by rw [← huna_max]; exact hiss_lt_una
  have hack := (hrmi.snd_sync h4t hiss_lt).2.2.2.1
  simp [established, hpeer, hack, hiss_lt_una]

end PureLogHelpers

section TwStay
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## TIME-WAIT stay (`TwStayRel`) -/

/-- `RowRecovery` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowRecovery_tw_stay {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecovery row inc)
    (oldHandoff : row.state = .TimeWait → row.retrans.first_handoff = .None)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (fastUna : TcpLayerTopRowReads.FastUnaLe row)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val) :
    RowRecovery c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have h4t : HasFourTuple row.state := four_of_timeWait htw
  have hag : inc'.agreed = inc.agreed := rfl
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, closeEntries_snoc_entry]
  have hidle_p : (sndState inc.agreed (proj (entries inc.log))).una =
      (sndState inc.agreed (proj (entries inc.log))).nxt := by
    change (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt
    rw [hu, hnxt, huna_max]
  have hu'_p : (sndState inc.agreed (proj (entries inc.log) ++ [.received x])).una =
      (sndState inc.agreed (proj (entries inc.log))).una := by
    change (sndState inc.agreed (inc.proto ++ [.received x])).una = (sndState inc.agreed inc.proto).una
    rw [hu', hu]
  have hno_ack : acksNew inc.agreed (proj (entries inc.log)) x = false :=
    acksNew_false_of_una_eq inc.agreed _ x hu'_p
  have hno_dup : isDuplicateAck inc.agreed (proj (entries inc.log)) x = false :=
    isDuplicateAck_false_of_idle inc.agreed _ x hidle_p
  refine
    TcpLayerTopRowRecovery.RowRecovery.of_idle (Nat.le_of_eq (by rw [stay.send_max, stay.send_una, huna_max]))
    { r1 := fun _ => TcpLayerTopRowRecovery.R1Row.of_idle_append hag hent (by simp)
        (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
        ((old.handoff_sync h4t huna_max).2 (oldHandoff htw))
        (Nat.le_of_eq (by rw [stay.send_max, stay.send_una, huna_max]))
        (by rw [stay.retrans]; exact oldHandoff htw)
      iw_count := TcpLayerTopRowIwCount.IwCount.of_tw stay.state
      lt_credit := TcpLayerTopRowIwCount.LtCredit.of_tw stay.state
      newreno_sync := fun _ hsyn => by
        rw [stay.send_iss, stay.send_max] at hsyn
        have hnre : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
            newRenoRecoveryEnd inc.agreed (entries inc.log) := by
          rw [hag, hent, newRenoRecoveryEnd_snoc_received, hno_ack, hno_dup]
          simp
        rw [hnre, stay.congestion, stay.send_una, stay.send_max]
        exact old.newreno_sync h4t hsyn
      limited_sync := fun _ _ hep hdup => by
        have hlim : limitedSent inc'.agreed (entries inc'.log) =
            limitedSent inc.agreed (entries inc.log) := by
          rw [hag, hent, limitedSent_snoc_received_old inc.agreed _ x m hno_ack]
        have hlep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          rwa [hag, hent, lossEpisode_fst_snoc_received_old inc.agreed _ x m hno_ack] at hep
        have hda : dupAcks inc.agreed (entries inc.log) < 3 := by
          rwa [hag, hent, dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu'_p] at hdup
        rw [hlim, stay.send_cold]
        exact old.limited_sync h4t hest hlep hda
      rto_sync := fun _ hsyn rp hrp => by
        rw [stay.send_iss, stay.send_max] at hsyn
        have hrto : rtoRecoveryPoint inc'.agreed (entries inc'.log) =
            rtoRecoveryPoint inc.agreed (entries inc.log) := by
          rw [hag, hent, rtoRecoveryPoint_snoc_received, hno_ack]
          cases rtoRecoveryPoint inc.agreed (entries inc.log) <;> simp
        rw [hrto] at hrp
        rw [stay.congestion, stay.send_una, stay.send_max]
        exact old.rto_sync h4t hsyn rp hrp
      handoff_sync := fun _ _ => by
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        have hfh' : c'.retrans.first_handoff = .None := by rw [stay.retrans]; exact hfh0
        have hdef0 : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
          (old.handoff_sync h4t huna_max).2 hfh0
        have hdef' : deferredRtoOrigin inc'.agreed (entries inc'.log) = none := by
          rw [hag, hent]
          exact deferredRtoOrigin_snoc_received_none inc.agreed _ x m
            (earliestOutstanding_none_of_idle inc.agreed _ hidle_p) hdef0
        rw [hfh']
        exact ⟨(fun h => by cases h), fun _ => hdef'⟩
      syn_resent_timeout := fun hss => absurd hss (by rw [stay.state]; exact conn.State.noConfusion)
      karn_unsampled := karnUnsampled_snoc old.karn_unsampled (fun _ => h4t) (by rw [stay.agreed]) stay.karn
        stay.send_una stay.send_max hag hent (fun _ _ h => by cases h)
      rto_est_sync := rtoEst_of_same old.rto_est_sync (fun _ => h4t) stay.rtt
        (by rw [hag, hent, rtoAfter_estimate_snoc _ _ _ _ (fun _ _ h => by cases h)
              (fun _ h => by cases h)])
      last_send_sync := lastSendLe_of old.last_send_sync (fun _ => h4t) hlast_send
        (fun t0 ht0 => Or.inl (by rw [hent, lastTextSendAt_snoc_received] at ht0; exact ht0))
      deferred_origin := fun _ =>
        have hfh0 : row.retrans.first_handoff = .None := oldHandoff htw
        DeferredOriginRowInv.of_timeWait
          stay.state
          (by rw [stay.retrans]; exact hfh0)
          (by
            rw [hag, hent]
            exact TcpLayerTopRowDeferredOriginRx.syn_prefix_sync_snoc_none inc.agreed _ _
              (old.deferred_origin h4t).syn_prefix_sync
              (deferredRtoOrigin_snoc_received_none inc.agreed _ x m
                (earliestOutstanding_none_of_idle inc.agreed _ hidle_p)
                ((old.handoff_sync h4t huna_max).2 hfh0)))
          ((old.deferred_origin h4t).idle_probe_far.of_same (fun _ => h4t) stay.send_una
            stay.send_max stay.send_iss stay.send_window (by rw [stay.retrans])
            (by rw [stay.retrans]))
      una_since_far := fun _ hcase _ => by
        rcases hcase with hflt | hd
        · rw [stay.send_una, stay.send_max, huna_max] at hflt
          exact absurd hflt (Nat.lt_irrefl _)
        · rw [stay.retrans, oldHandoff htw] at hd; cases hd
      fast_gate := TcpLayerTopRowRecovery.FastGate.of_kept_not_fast old.fast_gate (fun _ => h4t)
        (by rw [stay.state, htw]) stay.send_next stay.send_max (by rw [stay.congestion])
        (by rw [stay.congestion]) (by rw [stay.agreed])
        (fun hl => hl.of_bit (by rw [stay.send_cold]) stay.cold_lim_eq)
        (by
          rw [stay.congestion]
          exact TcpLayerTopRowRecovery.not_fast_of_idle_row old fastUna h4t hiss_max
            (congrArg UScalar.val huna_max))
      dup_idle := TcpLayerTopRowRecovery.dupIdle_of_zero (by
        rw [hag, hent, dupAcks_snoc_received_idle inc.agreed _ x m hidle_p hu'_p]
        exact old.dup_idle h4t huna_max)
      spec_round := by
        intro _ _ _ fast
        rw [stay.congestion] at fast
        exact (TcpLayerTopRowRecovery.not_fast_of_idle_row old fastUna h4t hiss_max
          (congrArg UScalar.val huna_max) fast).elim
      resent_sync := old.resent_sync.received_idle (fun _ => h4t) stay.send_iss stay.send_una
        stay.send_max (by rw [stay.send_cold]) (by rw [stay.congestion])
        (Nat.le_of_eq (by rw [huna_max])) hag (by rw [hent]) (fun _ h => by cases h) hno_ack }

/-- `RowRecords` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowRecords_tw_stay
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecords lwE row inc)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    RowRecords lwE c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, closeEntries_snoc_entry]
  have hfour := four_of_timeWait htw
  have historyEmpty : sackedBlocksSinceRto inc.agreed (entries inc.log) = [] :=
    old.2.2.2.hist_nil_of_una_eq_max hfour (by rw [huna_max])
  refine ⟨rowRecovery_tw_stay old.1 old.2.1.tw_no_handoff htw stay hest huna_max hiss_max
      old.2.1.fast_una_le hu hnxt hu' hlast_send,
    rowReads_tw_stay old.2.1 htw stay hnow_le hmay hchal huna_max
      (old.1.resent_sync.not_timeout (four_of_timeWait htw)
        (Nat.le_of_eq (congrArg UScalar.val huna_max.symm))),
    RowPathCong.of_idle (fun _ => stay.state),
    old.2.2.2.of_hist_nil (fun _ => hfour) (by rw [stay.sacked]) (fun _ => historyEmpty) ?_
      (TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [stay.send_una, stay.send_max, huna_max]))⟩
  intro _
  have agreed : inc'.agreed = inc.agreed := rfl
  rw [hent, agreed, sackedBlocksSinceRto_snoc, historyEmpty]
  unfold sackHistStep
  dsimp only
  rw [show proj (entries inc.log) = inc.proto from rfl]
  split
  · rw [List.nil_append]
    apply List.filter_eq_nil_iff.mpr
    intro block member
    rw [hu', huna_max]
    split at member
    · have valid := (List.mem_filter.mp member).2
      simp only [Bool.and_eq_true] at valid
      rw [hnxt] at valid
      rw [TcpLayerTopRowSackMerge.lt32_ofNat_false_of_le32 block.right valid.2]
      exact Bool.false_ne_true
    · cases member
  · rfl

/-- `LastRecords` preserved across `TwStayRel` onto `pre ++ [extendLast inc (.entry (.received x m))]`. -/
theorem lastRecords_tw_stay
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : LastRecords lwE row (pre ++ [inc]))
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    LastRecords lwE c' (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))]) :=
  old.of_snoc
    (ReopenKept.of_not_synReceived (by rw [stay.state]; exact conn.State.noConfusion))
    (fun r => rowRecords_tw_stay r htw stay hest huna_max hiss_max hu hnxt hu' hnow_le hlast_send hmay hchal)
    (.of_state (by rw [stay.state]; exact conn.State.noConfusion))

/-- `RecordsInv` preserved across a single-slot `TwStayRel` update. -/
theorem recordsInv_tw_stay {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    (hcs_nm : cs (slotRecordId at_ row) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) =
      pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hu : (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val)
    (hnxt : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val)
    (hu' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat row.send.una.val)
    (hnow_le : row.now.val ≤ now1.val)
    (hlast_send : row.incarnation.last_send.val ≤ c'.incarnation.last_send.val)
    (hmay : TcpProtoSpec.ecnMayMark inc.proto = true →
      TcpProtoSpec.ecnMayMark (inc.proto ++ [.received x]) = true)
    (hchal : c'.challenge = row.challenge ∨
      (c'.challenge.window_ms.val ≤ c'.now.val ∧
        ∀ (rb : Usize) (k : Std.Array U8 32#usize), c'.challenge.count.val ≤
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row :=
    recordId_of_generation stay.generation
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_stay last htw stay hest huna_max hiss_max hu hnxt hu' hnow_le hlast_send hmay hchal

end TwStay

section TwReopen
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Unconditional `RowRecovery` for the reopened `SYN-RECEIVED` row (`RowRecovery.of_presyn`). -/
theorem rowRecovery_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = [])
    (hnext_rtt : live.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT) :
    RowRecovery c' cNew := by
  obtain ⟨hent, hproto⟩ := reopen_cNew_proto old y_syn m cNew hc hown
  let tr0 := (entries old).filter Entry.setting
  have hquiet0 : ∀ e ∈ tr0, Quiet e := by
    intro e he
    have hs := (List.mem_filter.mp he).2
    cases e with
    | user _ call =>
      cases call <;> simp [Entry.setting, UserCall.isSetting] at hs
      all_goals exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
    | _ => simp [Entry.setting] at hs
  have hlim0 : limitedSent cNew.agreed tr0 = 0 := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (limitedSent cNew.agreed)
      (limitedSent_snoc_reaction cNew.agreed) [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h
    exact h
  have hpre_proj : proj tr0 = [] := by
    change proj ((entries old).filter Entry.setting) = []
    rw [← TcpLayerTopCloseArriveReopenRfc.entries_settingsCarried]
    exact settingsCarried_proj old
  have huna_rx : (sndState cNew.agreed (proj tr0 ++ [.received y_syn])).una =
      (sndState cNew.agreed (proj tr0)).una := by
    rw [hpre_proj, List.nil_append]
    simp [sndState, sndStep, SndState.init, withPrefix, withPrefixAux]
  have hlim : limitedSent cNew.agreed (entries cNew.log) = 0 := by
    rw [hent, limitedSent_snoc_received_old cNew.agreed tr0 y_syn m
      (acksNew_false_of_una_eq cNew.agreed _ y_syn huna_rx), hlim0]
  have hdef0 : deferredRtoOrigin cNew.agreed tr0 = none := by
    have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (deferredRtoOrigin cNew.agreed)
      (fun tr e hr => by
        rcases hr with hq | ⟨_, _, rfl⟩
        · exact deferredRtoOrigin_snoc_quiet cNew.agreed tr e hq
        · unfold deferredRtoOrigin
          rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil])
      [] tr0 (fun e he => Or.inl (hquiet0 e he))
    rw [List.nil_append] at h
    exact h
  have hdef : deferredRtoOrigin cNew.agreed (entries cNew.log) = none := by
    rw [hent]
    exact deferredRtoOrigin_snoc_received_none cNew.agreed tr0 y_syn m
      (by rw [hpre_proj]; rfl) hdef0
  have hrtoEst : RtoEst c' cNew := by
    intro _
    have hc_none : (RttProofs.tcp c'.rtt).estimate = none := by
      rw [facts.rtt hnext_rtt]; rfl
    have hl_none : (rtoAfter tcpEndpointConfig.rto cNew.agreed (entries cNew.log)).estimate = none := by
      have happ := rtoAfter_estimate_append tcpEndpointConfig.rto cNew.agreed [] (entries cNew.log)
        (fun e he => by
          rw [hent, List.mem_append, List.mem_singleton] at he
          rcases he with hset | rfl
          · have hs := (List.mem_filter.mp hset).2
            cases e with
            | rtt _ _ => simp [Entry.setting] at hs
            | rttCleared _ => simp [Entry.setting] at hs
            | _ => exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩
          · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h)⟩)
      rw [List.nil_append] at happ
      exact happ
    rw [hc_none, hl_none]
    trivial
  have hlastSend : LastSendLe c' cNew :=
    lastSendLe_of_none (by
      unfold lastTextSendAt
      change ((txs cNew.proto).filter _).getLast?.map _ = none
      rw [hproto]; rfl)
  exact RowRecovery.of_presyn
    (by rw [facts.send_max, facts.send_iss])
    hlim
    (by rw [facts.send_max, facts.send_una])
    hhandoff
    hdef
    (by rw [hproto]; exact Nat.zero_le 1)
    (karnUnsampled_of_no_sends (by
      rw [hent]
      intro e he z m' h'
      rcases List.mem_append.mp he with h | h
      · exact (hquiet0 e h).not_sent z m' h'
      · simp only [List.mem_singleton] at h
        subst h
        cases h'))
    hrtoEst
    hlastSend
    (DeferredOriginRowInv.of_clear hhandoff
      (Or.inl (by simp [facts.timers, conn.Timers.NONE_eq]))
      (by
        intro pre hpre
        rw [hent] at hpre
        rcases prefix_snoc_cases hpre with hp | rfl
        · obtain ⟨suf, hsuf⟩ := hp
          have h := append_quiet_of_snoc (deferredRtoOrigin cNew.agreed)
            (deferredRtoOrigin_snoc_quiet cNew.agreed) [] pre
            (fun e he => hquiet0 e (by
              change e ∈ (entries old).filter Entry.setting
              rw [← hsuf]
              exact List.mem_append_left suf he))
          rw [List.nil_append] at h
          rw [h]
          simp [deferredRtoOrigin, prefixes, prefixesAux]
        · rw [← hent]; exact hdef)
      (IdleProbeFar.of_far facts.probe_since))
    (UnaSinceFar.of_disarmed (by simp [facts.timers, conn.Timers.NONE_eq]))
    (ResentSync.of_fresh (by rw [facts.send_max, facts.send_una])
      (by rw [facts.send_cold]; simp [conn.SendCold.EMPTY_eq])
      (by rw [hent]; exact timerResentPosition_bit_quiet_received _ _ _ _ hquiet0 _)
      (by rw [facts.cong_recovery]; exact fun h0 => nomatch h0))
    (TcpLayerTopRowRecovery.dupIdle_of_zero (by
      have hdup0 : dupAcks cNew.agreed tr0 = 0 := by
        have h := TcpLayerTopRowRecovery.append_reaction_of_snoc (dupAcks cNew.agreed)
          (TcpLayerTopRowRecovery.dupAcks_snoc_reaction cNew.agreed) [] tr0
          (fun e he => Or.inl (hquiet0 e he))
        rw [List.nil_append] at h
        rw [h]; rfl
      rw [hent, TcpProtoSpec.dupAcks_snoc_received cNew.agreed tr0 y_syn m,
        acksNew_false_of_una_eq cNew.agreed _ y_syn huna_rx,
        isDuplicateAck_false_of_idle cNew.agreed _ y_syn (by rw [hpre_proj]; rfl), hdup0]
      rfl))
    (TcpLayerTopRowRecovery.FastGate.of_not_fast
      (fun _ hne => (hne (by rw [facts.send_next, facts.send_max])).elim)
      (fun _ _ ho => facts.sack_repair ho)
      (fun _ => TcpLayerTopRowRecovery.LimitedOk.of_zero (by rw [facts.send_cold]; simp [conn.SendCold.EMPTY_eq]))
      (by rw [facts.cong_recovery]; exact fun h0 => nomatch h0))
    (by
      intro _ _ _ fast
      rw [facts.cong_recovery] at fast
      cases fast)
    (by
      have noIss := TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil cNew.agreed cNew.proto
        (by rw [hproto]; rfl)
      unfold earliestOutstanding
      simp [noIss])
    (by rw [hproto]; simp [established, sndState, withPrefix, withPrefixAux, SndState.init]; intro _; simp [sndStep])

/-- Read the reopened SYN-RECEIVED row with its native unscaled SYN window. It has not
sent its SYN,ACK (SND.MAX = ISS), so `ecn_may_mark` does not apply yet. -/
theorem rowReads_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) (usable : c'.agreed.send_mss ≠ 0#u64) :
    RowReads c' cNew := by
  have hproto := (reopen_cNew_proto old y_syn m cNew hc hown).2
  have noInitial : (ourSyns cNew.proto).any (·.isInitialSyn) = false := by
    rw [hproto]; simp [ourSyns, txs, Event.tx?]
  have notAwaited : c'.incarnation.send_cold.crossing ≠ .Awaited := by
    change c'.send_cold.crossing ≠ .Awaited
    rw [facts.send_cold]
    simp [conn.SendCold.EMPTY_eq]
  obtain ⟨wnd, marker⟩ := unsent_of_fields window notAwaited
  -- The reopened row is in SYN-RECEIVED.
  refine RowReads.of_states [.SynReceived] (state_mem_single facts.state) ?_
  states_rest
  case first_syn_ack =>
    exact firstSynAck_of_gone_unsent (by rw [facts.send_cold]; simp [conn.SendCold.EMPTY_eq])
      (Or.inr (facts.send_max.trans facts.send_iss.symm))
  case fin_past_iss =>
    exact finPastIss_of_not_sent (fun at' h => by rw [facts.send_fin] at h; cases h)
  case fast_recover_lt_ru =>
    exact fastRecoverLtRu_of_not_fast (by rw [facts.cong_recovery]; intro h; cases h)
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_not_timeout (by rw [facts.cong_recovery]; intro h; cases h)
  case fast_una_le =>
    exact fastUnaLe_of_not_fast (by rw [facts.cong_recovery]; intro h; cases h)
  case iss_guard =>
    -- the reopened row holds no hold and opens with the initial window of its send MSS
    refine issGuard_of_iw (by rw [facts.ecn]; simp [conn.EcnState.OFF_eq]) ?_ ?_
    · rw [facts.cong_mss]
      exact Nat.pos_of_ne_zero (fun z => usable (UScalar.eq_of_val_eq z))
    · rw [facts.cong_cwnd, facts.cong_mss]
      unfold initialWindow initialWindowSegments
      split_ifs <;> omega
  case mss_pos =>
    -- the reopen kept a usable (nonzero) send MSS, the congestion MSS
    intro _
    rw [facts.cong_mss]
    exact Nat.pos_of_ne_zero (fun z => usable (UScalar.eq_of_val_eq z))
  case cwnd_le_largest =>
    intro _
    have hm := facts.cg_wf.1
    rw [facts.cong_mss] at hm
    refine ⟨?_, by rw [facts.cong_ssthresh]⟩
    rw [facts.cong_cwnd]
    split_ifs <;> omega
  case cwnd_floor =>
    -- the reopened row opens with ssthresh at the largest window and cwnd at the initial window
    intro _
    have hm := facts.cg_wf.1
    rw [facts.cong_mss] at hm
    refine ⟨by rw [facts.cong_ssthresh, facts.cong_mss]; omega, fun _ => ?_,
      Or.inl facts.probe_at⟩
    rw [facts.cong_cwnd, facts.cong_mss]
    split_ifs <;> omega
  case ka_off_probes =>
    exact kaOffProbes_of_zero facts.probes_unanswered
  case ecn_off_quiet =>
    exact ecnOffQuiet_of_clear (by rw [facts.ecn]; simp [conn.EcnState.OFF_eq])
  case ecn_may_mark =>
    exact fun _ _ ready _ => absurd (ready facts.state)
      (by rw [facts.send_iss, facts.send_max]; exact Nat.lt_irrefl _)
  case challenge_sync =>
    exact challengeSync_of_zero
      (by rw [facts.challenge]; simp [conn.ChallengeLimit.DEFAULT_eq])
      (by rw [facts.challenge]; simp [conn.ChallengeLimit.DEFAULT_eq])
  case probe_sync =>
    exact fun _ => by
      rw [facts.probe_seen, facts.probe_answered, hproto]
      exact ⟨by simp [withPrefix, withPrefixAux], fun h => by cases h⟩
  case crossing_taken =>
    exact crossingTaken_of_no_initialSyn noInitial
  case crossing_awaited =>
    exact crossingAwaited_of_not_awaited notAwaited
  case unsent_wnd =>
    exact wnd
  case unsent_crossing =>
    exact marker
  case awaited_syns =>
    exact awaitedSyns_of_not_awaited notAwaited
  case reopened_settled =>
    exact reopenedSettled_of_not_awaited notAwaited
  case fin_ack_owed =>
    exact finAckOwed_of_far (by rw [facts.timers]; simp [conn.Timers.NONE_eq])
  case awaited_fresh =>
    exact awaitedFresh_of_not_awaited notAwaited
  case synrecv_max =>
    exact synRecvMaxLe_of_le (by rw [facts.send_max, facts.send_iss]; omega)
  case awaited_open =>
    exact awaitedOpen_of_not_awaited notAwaited
  case awaited_quiet =>
    exact awaitedQuiet_of_not_awaited notAwaited
  case syn_unseen =>
    exact synUnseen_of_probe_false facts.probe_seen
  case synack_head =>
    exact synackHead_of_head (by
      unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
      rw [hproto]
      exact TcpLayerTopRowSynUnacked.head_single_received _ _)
  case shift_off =>
    exact fun _ _ => by
      rw [facts.agreed_send_shift, facts.agreed_scaling]
      cases decoded.options.window_scale <;> simp
  case synack_ack =>
    exact synAckAck_of_max (facts.send_max.trans facts.send_iss.symm)
  case isn_due_passive =>
    exact isnDuePassive_of_reopened (by rw [facts.reopen])
  case syn_recv_unheld =>
    exact synRecvUnheld_of_clear (by rw [facts.ecn]; simp [conn.EcnState.OFF_eq])
  case syn_timers_quiet =>
    exact synTimersQuiet_of_vals (by rw [facts.timers]; simp [conn.Timers.NONE_eq])
      (by rw [facts.timers]; simp [conn.Timers.NONE_eq])
      facts.probes_unanswered
  case seat_reads =>
    exact seatReads_of_zero (by rw [facts.ecn]; simp [conn.EcnState.OFF_eq]) hhandoff
      (by rw [facts.ecn]; simp [conn.EcnState.OFF_eq]) (by
        -- the reopen carries setting calls and the SYN: no reduction (`reopenCarried`)
        have hent : entries cNew.log = entries (settingsCarried old) ++ [.received y_syn m] := by
          show entries (cNew.carried ++ cNew.own) = _
          rw [hc, hown, List.append_nil, reopenCarried, HostCalls.Uniq.entries_append]
          all_goals rfl
        rw [hent]
        refine TcpLayerTopRowReads.lastReductionOffset_append_noRed _ _ _ ?_
          (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil)
        have h0 := TcpLayerTopRowReads.lastReductionOffset_append_noRed cNew.agreed []
          (entries (settingsCarried old)) rfl (noRed_entries_settingsCarried old)
        rw [List.nil_append] at h0
        exact h0) (by
        rw [facts.cong_cwnd, facts.cong_mss]
        have hp := Nat.pos_of_ne_zero (fun z => usable (UScalar.eq_of_val_eq z))
        split_ifs <;> omega)
  case syn_recv_fresh =>
    exact synRecvFresh_of_cong
      { mss_eq := facts.cong_mss
        not_fast := by rw [facts.cong_recovery]; intro h; cases h
        prev_loss_zero := by rw [facts.send_cold]; simp [conn.SendCold.EMPTY_eq]
        iw_cap := by
          rw [facts.cong_cwnd, facts.cong_mss]
          unfold initialWindow initialWindowSegments
          split_ifs <;> omega
        early_far := by rw [facts.recv_cold]; simp [conn.RecvCold.EMPTY_eq]
        recover_unsent := fun _ _ => facts.cong_recover }
  case rto_armed =>
    exact rtoArmed_of_una_eq_max (by rw [facts.send_una, facts.send_max])
  case syn_recv_lost =>
    exact synRecvLost_of_fresh (by rw [hproto]; rfl)
      (by rw [hproto]; exact synLost_single _) 

/-- `RowRecords` for the reopened `SYN-RECEIVED` row. -/
theorem rowRecords_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {old : List (Ev Msg)} {y_syn : Rx} {m : RecvMore} {cNew : Inc Msg}
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried old y_syn m) (hown : cNew.own = []) (usable : c'.agreed.send_mss ≠ 0#u64)
    (hnext_rtt : live.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT) :
    RowRecords lwE c' cNew :=
  ⟨rowRecovery_tw_reopen facts hhandoff hc hown hnext_rtt,
   rowReads_tw_reopen facts hhandoff window hc hown usable,
   rowPathCong_tw_reopen facts hc hown,
   rowSackCong_tw_reopen facts hc hown⟩

/-- `LastRecords` for the reopened `SYN-RECEIVED` row against
`pre ++ [extendLast inc (.entry (.received x_reop m)), cNew]`, combining `rowRecords_tw_reopen`
and `savedEst_tw_reopen`. -/
theorem lastRecords_tw_reopen
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg}
    {x_reop y_syn : Rx} {m : RecvMore}
    (old : LastRecords lwE row (pre ++ [inc]))
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts lwB live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried inc.log y_syn m) (hown : cNew.own = []) (usable : c'.agreed.send_mss ≠ 0#u64)
    (hnext_rtt : live.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT) :
    LastRecords lwE c'
      (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew]) where
  last := fun inc' hlast => by
    have hlast_eq : (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)),
        cNew]).getLast? = some cNew := by simp
    rw [hlast_eq] at hlast
    obtain rfl := Option.some.inj hlast.symm
    exact rowRecords_tw_reopen facts hhandoff window hc hown usable hnext_rtt
  saved := savedEst_tw_reopen (old.last inc (by simp)) htw hunaMax hnow hls pres facts
  orphan_deadline := .of_noClosingTimer (Or.inl (by rw [facts.state]; exact conn.State.noConfusion))

/-- `RecordsInv` preserved across `TIME-WAIT` reopen -> `SYN-RECEIVED` (`csReopen`). -/
theorem recordsInv_tw_reopen {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row live c' : conn.Conn Bf Rn} {now1 : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends}
    {pre : List (Inc Msg)} {inc cNew : Inc Msg}
    {x_reop y_syn : Rx} {m : RecvMore}
    (hold : RecordsInv laws s cs)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hslot : SlotSome mem s at_ row)
    (at_row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    (hcs_nm : cs (slotRecordId at_ row) = pre ++ [inc])
    (hcs'_nm : cs' (slotRecordId at_ row) =
      pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x_reop m)), cNew])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (htw : row.state = .TimeWait)
    (hunaMax : row.send.una = row.send.max)
    (hnow : row.now.val ≤ now1.val)
    (hls : live.incarnation.last_send = row.incarnation.last_send)
    (pres : TwPreserved row live now1)
    (facts : ReopenNativeFacts (bufLaw laws) live c' decoded seg ends now1)
    (hhandoff : c'.retrans.first_handoff = conn.FirstHandoff.None)
    (window : c'.recv.edge.val - c'.recv.next.val ≤ 65535)
    (hc : cNew.carried = reopenCarried inc.log y_syn m) (hown : cNew.own = []) (usable : c'.agreed.send_mss ≠ 0#u64)
    (hnext_rtt : live.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT) :
    RecordsInv laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row :=
    recordId_of_generation (facts.generation.trans pres.generation)
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_reopen last htw hunaMax hnow hls pres facts hhandoff window hc hown usable hnext_rtt

end TwReopen
end TcpLayerTopRowsInvPlusClose
