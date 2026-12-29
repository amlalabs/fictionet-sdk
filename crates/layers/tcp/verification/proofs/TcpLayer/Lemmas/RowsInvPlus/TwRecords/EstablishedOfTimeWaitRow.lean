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
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusClose

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PureLogHelpers

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- Every `TIME-WAIT` row matched to `inc` has `established inc.agreed inc.proto = true`. -/
theorem established_of_timeWait_row
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNb : NotBeforeInv deviceMtu mem laws s cs l)
    (hact : ActiveRowInc deviceMtu mem laws s cs l i row inc)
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

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## TIME-WAIT stay (`TwStayRel`) -/

/-- `RowRecovery` preserved across `TwStayRel` onto `extendLast inc (.entry (.received x m))`. -/
theorem rowRecovery_tw_stay {row c' : conn.Conn Bf Rn} {now1 : U64}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : RowRecovery row inc)
    (oldHandoff : row.state = .TimeWait → row.retrans.first_handoff = .None)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel deviceMtu row c' now1 inc x)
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
            stay.send_max stay.send_iss (by rw [stay.retrans]))
      timer_start := ⟨fun f => absurd stay.state f.2, fun f => absurd stay.state f.2, fun f => absurd stay.state f.2⟩
      hold_start := .of_not_timed fun f => f.2 stay.state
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
    (old : RowRecords deviceMtu lwE row inc)
    (htw : row.state = .TimeWait)
    (stay : TwStayRel deviceMtu row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max) (empty : row.sacked.len.val = 0)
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
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    RowRecords deviceMtu lwE c' (TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))) := by
  let inc' := TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))
  have hent : entries inc'.log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, closeEntries_snoc_entry]
  have hfour := four_of_timeWait htw
  refine ⟨rowRecovery_tw_stay old.1 old.2.1.tw_no_handoff htw stay hest huna_max hiss_max
      old.2.1.fast_una_le hu hnxt hu' hlast_send,
    rowReads_tw_stay old.2.1 htw stay hnow_le hmay hchal huna_max
      (old.1.resent_sync.not_timeout (four_of_timeWait htw)
        (Nat.le_of_eq (congrArg UScalar.val huna_max.symm))),
    old.2.2.1.of_append (fun _ live => (live stay.state).elim) (by rw [stay.ends])
      (by rw [stay.send_cold]) (by rw [stay.congestion]) (by rw [stay.agreed]) hent
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩)
      (by rw [stay.agreed]) (fun s => by rw [stay.state] at s; cases s) (fun _ => hfour),
    TcpLayerTopRowSack.RowSackCong.of_empty (by rw [stay.sacked]; exact empty) ?_
      (TcpLayerTopRowSack.FirstOwed.of_none_out (by rw [stay.send_una, stay.send_max, huna_max]))
      (fun _ => by
        rw [stay.send_cold]
        exact old.2.2.2.sack_dups_idle hfour (Nat.le_of_eq (congrArg UScalar.val huna_max.symm)))
      (fun _ => .of_answered (by unfold TcpLayerSackInv.Unanswered; rw [stay.state]; nofun)
        (by rw [stay.send_cold, stay.send_next]; exact (old.2.2.2.cursor hfour).mark))⟩
  intro _
  obtain ⟨blocks, runs⟩ := Prod.mk.inj (old.2.2.2.report_nil hfour (by rw [huna_max]) empty)
  -- the segment cannot report text past SND.NXT, and SND.UNA is there
  have valid : validSackBlocks inc.agreed (entries inc.log) x = [] := by
    unfold validSackBlocks
    dsimp only
    split
    · refine List.filter_eq_nil_iff.mpr fun block _ valid => ?_
      rw [show proj (entries inc.log) = inc.proto from rfl, hu', huna_max, hnxt] at valid
      simp only [Bool.and_eq_true] at valid
      rw [TcpLayerTopRowSackMerge.lt32_ofNat_false_of_le32 block.right valid.2] at valid
      exact Bool.false_ne_true valid.1.2
    · rfl
  rw [stay.sacked, hent]
  show (sackedBlocksSinceRto inc.agreed _, sackedRuns _ inc.agreed _) = _
  rw [sackedBlocksSinceRto_snoc, sackedRuns_snoc, blocks, runs]
  simp [sackHistStep, sackRunsStep, valid]

/-- `LastRecords` preserved across `TwStayRel` onto `pre ++ [extendLast inc (.entry (.received x m))]`. -/
theorem lastRecords_tw_stay
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row c' : conn.Conn Bf Rn} {now1 : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (old : LastRecords deviceMtu lwE row (pre ++ [inc]))
    (htw : row.state = .TimeWait)
    (stay : TwStayRel deviceMtu row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max) (empty : row.sacked.len.val = 0)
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
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    LastRecords deviceMtu lwE c' (pre ++ [TcpLayerTopRecoverable.extendLast inc (.entry (.received x m))]) :=
  old.of_snoc
    (fun r => rowRecords_tw_stay r htw stay hest huna_max empty hiss_max hu hnxt hu' hnow_le hlast_send hmay hchal)
    (.of_state (by rw [stay.state]; exact conn.State.noConfusion))
    (fun r => r.of_quiet stay.flight stay.send_una stay.send_max stay.send_fin
      (by rw [stay.agreed]) (fun _ => four_of_timeWait htw) rfl
      (by
        show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
          entries (inc.carried ++ inc.own) ++ [.received x m]
        rw [← List.append_assoc, closeEntries_snoc_entry])
      (fun _ pos low high => by
        rw [stay.send_una, huna_max] at low
        rw [stay.send_max] at high
        omega)
      (fun e member z m' same => by
        rw [List.mem_singleton.mp member] at same
        cases same)
      (fun e member t n same => by
        rw [List.mem_singleton.mp member] at same
        cases same))
    (expiry := fun _ => .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive (by
      show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
        entries (inc.carried ++ inc.own) ++ [.received x m]
      rw [← List.append_assoc, closeEntries_snoc_entry])))

/-- `RecordsInv` preserved across a single-slot `TwStayRel` update. -/
theorem recordsInv_tw_stay {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {now1 : U64}
    {pre : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hold : RecordsInv deviceMtu laws s cs)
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
    (stay : TwStayRel deviceMtu row c' now1 inc x)
    (hest : established inc.agreed inc.proto = true)
    (huna_max : row.send.una = row.send.max) (empty : row.sacked.len.val = 0)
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
          TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu k) inc.agreed
            (entries inc.log ++ [.received x m]) c'.challenge.window_ms.val)) :
    RecordsInv deviceMtu laws s' cs' := by
  have hid : slotRecordId at_ c' = slotRecordId at_ row :=
    recordId_of_generation stay.generation
  refine recordsInv_step hold count other hcs'_other hslot at_row (fun last => ?_)
    (fun _ => .of_four (by rw [stay.state]; trivial))
  rw [hid, hcs'_nm]
  rw [hcs_nm] at last
  exact lastRecords_tw_stay last htw stay hest huna_max empty hiss_max hu hnxt hu' hnow_le hlast_send hmay hchal

end TwStay

end TcpLayerTopRowsInvPlusClose
