import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.Row.Recovery.Base.RetryOwedKept
import TcpLayer.Effect.Arrive.RetryPassiveSyn

/-! # Row records across the passive SYN retry

The passive SYN retry (`classify_synReceived`'s `retrySynAck` outcome) answers a repeated SYN
at IRS on a SYN-RECEIVED row whose SYN,ACK went out: the row becomes
`TcpEffect.passiveSynRetryRow`, which is the answered row (`owing`, owing output, the pace clock
restarted) with SND.NXT back at the ISS; the log gains `.received x` for the decision
`openRx … .replyAck`, whose owed reply the specification reads as `.synAck`
(`passiveSynRetry`).

* `passiveSynRetryRow_eq`: that reading of the row, the advice flag raised past R1.
* `rowRecovery_synRecv_retry`: the answered row's records (`rowRecovery_synRecv_nonProc`),
  then the frame across SND.NXT: `go_back` caught, `go_back_pending` by the passive-retry
  reason (ruling Q), `fast_gate` from `recover + 1 = SND.MAX`, `r1` as given.
* `rowReads_synRecv_retry`: the reads across the arrival and the rewind.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvRetry

open TcpLayerTopRowsInvPlusArriveSynRecv

variable {Bf Rn : Type}

/-- The rewound row is the answered row with SND.NXT back at the ISS, its negative advice owed
once R1 is reached. -/
theorem passiveSynRetryRow_eq (row : conn.Conn Bf Rn) (eff : U64) :
    TcpEffect.passiveSynRetryRow { row with now := eff } =
      { TcpEffect.rearmed { owing { row with now := eff } row.ack_owed true row.challenge row.ecn.ece_owed
          row.cold_mask eff with incarnation.send.next := row.send.iss } with
        incarnation.retrans.negative_advice_owed :=
          if row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS then true
          else row.incarnation.retrans.negative_advice_owed } := rfl

/-- **`RowRecovery` across the passive SYN retry.** -/
theorem rowRecovery_synRecv_retry {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {m : RecvMore} (eff : U64) (old : RowRecovery row inc)
    (hact : x.d.action = .replyAck)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hnest : established inc.agreed inc.proto = false)
    (una : row.send.una = row.send.iss) (hsent : row.send.iss.val < row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1)
    (sent : (ourSyns inc.proto).any (·.isSynAck) = true)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto)
    (notFast : row.congestion.recovery ≠ .Fast)
    (recoverMax : row.congestion.recover.val + 1 = row.send.max.val)
    (r1 : R1Row (TcpEffect.passiveSynRetryRow { row with now := eff }) inc')
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecovery (TcpEffect.passiveSynRetryRow { row with now := eff }) inc' := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have answered := rowRecovery_synRecv_nonProc (flag := flag) (inc' := inc') (x := x) (m := m) eff row.ack_owed
    true row.challenge row.ecn.ece_owed row.cold_mask eff old hne (.inr (.inl hact)) hag hlog rfl
    hnest
  rw [passiveSynRetryRow_eq] at r1 ⊢
  refine rowRecovery_frame answered [.sendNext] (by rr_parts_by []) RFld.all
    (fun f _ => RFld.logKept_same rfl f) ?_
  rr_fields
  case fast_gate =>
    intro four
    obtain ⟨-, c2, c3, -⟩ := answered.fast_gate four
    exact ⟨fun _ => recoverMax, c2, c3, fun fast => absurd fast notFast⟩
  case go_back =>
    exact GoBackCover.of_caught (by
      show row.send.iss.val ≤ row.send.una.val
      rw [una])
  case go_back_pending =>
    intro _ z hz1 hzu hz2
    change row.send.iss.val ≤ z at hz1
    change z < row.send.max.val at hz2
    refine Or.inr (Or.inr ⟨by show z = row.send.iss.val; omega, ?_, owed⟩)
    show (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = true
    rw [hlog]
    exact ourSyns_synAck_append sent
  case r1 => exact r1

/-- **`RowReads` across the passive SYN retry.** -/
theorem rowReads_synRecv_retry {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {m : RecvMore} (eff : U64) (old : RowReads deviceMtu row inc)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .replyAck)
    (hnc : crossingSynAck inc.proto x = false)
    (heard : row.agreed.ecn = .On → TcpLayerEcnRefused.refusesEcn inc.proto x = false)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (una : row.send.una = row.send.iss) (hsent : row.send.iss.val < row.send.max.val)
    (sent : (ourSyns inc.proto).any (·.isSynAck) = true)
    (noFin : ourFinSeq inc.proto = none) :
    RowReads deviceMtu (TcpEffect.passiveSynRetryRow { row with now := eff }) inc' := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  rw [passiveSynRetryRow_eq]
  let c' : conn.Conn Bf Rn :=
    { TcpEffect.rearmed { owing { row with now := eff } row.ack_owed true row.challenge row.ecn.ece_owed
        row.cold_mask eff with incarnation.send.next := row.send.iss } with
      incarnation.retrans.negative_advice_owed :=
        if row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS then true
        else row.incarnation.retrans.negative_advice_owed }
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hours : ourSyns inc'.proto = ourSyns inc.proto := by
    rw [hproto, TcpLayerTopDataRfcRx.ourSyns_snoc_received]
  have hpeers : peerSyns inc'.proto = peerSyns inc.proto := by
    rw [hproto, TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc]
  have hpassive : passiveOpen inc'.proto = passiveOpen inc.proto := by
    rw [hproto]; unfold passiveOpen
    rw [TcpLayerTopDataArriveRfcCore.peerSyn_snoc_nonProcess _ _ hne]
  have hcas : crossingAckSeen inc'.proto = crossingAckSeen inc.proto := by
    rw [hproto, TcpLayerTopDataArriveRfcCore.crossingAckSeen_snoc_nonProcess _ _ hne]
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have unacked : SynUnackedState row.state := by rw [hsr]; exact Or.inl rfl
  have gone : row.send_cold.first_syn_ack = .Gone := by
    have first := (old.first_syn_ack hft).1 unacked una hsent
    rw [sent] at first
    exact first
  -- The row changes in its clock, what it owes and SND.NXT; the log gains one answered arrival.
  refine RowReads.frame old [.ackOwed, .ecnState, .recvColdInvalidAck, .sendNext] (by parts_same)
    [.challenge, .eceOwed] (by xparts_same) [] RObs.kept_nil [.SynReceived]
    (state_mem_single hsr) ?_
  reads_rest
  case ecn_off_quiet =>
    exact ecnOffQuiet_of_same old.ecn_off_quiet rfl rfl rfl
  case ecn_may_mark =>
    intro four notSynSent ready on
    rw [hproto, TcpLayerEcnRefused.ecnMayMark_snoc_kept
      (TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc) (heard on)]
    exact old.ecn_may_mark four notSynSent ready on
  case ecn_unrefused =>
    intro _ on
    rw [hproto, TcpLayerEcnRefused.ecnRefused_snoc_kept
      (TcpLayerTopDataArriveRfcCore.peerSyns_snoc_nonProcess _ _ hne hnc) (heard on)]
    exact old.ecn_unrefused hsr on
  case challenge_sync =>
    rw [hag, hlog]
    exact challengeSync_of_append (row' := c') old.challenge_sync rfl hle rfl
  case probe_sync =>
    exact probeSync_of_same old.probe_sync rfl rfl rfl (by
      rw [hag, hproto, TcpLayerTopRowReads.effProbeSent_snoc_received_quiet _ _ _ (by simp [hne])])
  case crossing_taken =>
    exact crossingTaken_of_same old.crossing_taken rfl rfl (by rw [hours])
      (by rw [hpeers]; exact id)
  case first_syn_ack =>
    exact firstSynAck_of_step old.first_syn_ack rfl rfl rfl rfl rfl (by rw [hours])
  case crossing_awaited =>
    exact crossingAwaited_of_same old.crossing_awaited rfl rfl hpassive
      (by rw [hpeers, hcas]; exact id)
  case awaited_syns =>
    exact awaitedSyns_of_same old.awaited_syns rfl rfl hpassive (fun ⟨hp, ho⟩ =>
      ⟨by rw [hproto]; exact peerSynIrs_snoc_nonProcess inc.proto x hne hp,
       ourSynIss_of_same ho rfl rfl (by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx])⟩)
  case fin_ack_owed =>
    exact finAckOwed_of_same old.fin_ack_owed rfl rfl rfl id
  case awaited_fresh =>
    exact fun st act aw off on => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        old.awaited_fresh st (hpassive ▸ act) aw off on
      refine ⟨h1, h2,
        fun t => by rw [hproto, TcpLayerTopHandshakePreEstRxTrace.bytesSent_snoc_rx]; exact h3 t,
        h4, Nat.le_trans h5 hle,
        by rw [hag, hproto]; exact tsState_none_snoc_nonProcess inc.agreed inc.proto x hne hnc h6,
        by rw [hours]; exact h7⟩
  case awaited_open =>
    exact awaitedOpen_of_same old.awaited_open rfl rfl rfl rfl (fun h => by
      rw [hproto]
      apply awaitedLogOk_append [.received x] _ h
      intro y hy hp
      simp [rxs, Event.rx?] at hy
      subst y
      exact (hne hp).elim)
  case awaited_quiet =>
    exact awaitedQuiet_of_same old.awaited_quiet rfl rfl hpassive rfl
      (by rw [hproto, TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received])
  case synack_head =>
    intro four ntw
    unfold TcpLayerTopRowSynUnacked.SynAckOwedHead
    rw [hag, hproto]
    exact TcpLayerTopRowSynUnacked.head_snoc_received
      (fun _ _ => ⟨noFin, fun none => absurd (none.symm.trans sent) (by decide)⟩)
      (old.synack_head hft (by rw [hsr]; nofun))
  case synack_ack =>
    intro _ _
    refine ⟨fun _ owedFirst => (nomatch gone.symm.trans owedFirst),
      fun past _ _ flag => ?_⟩
    obtain ⟨n, member⟩ := (old.synack_ack unacked una).2 past gone hsr flag
    refine ⟨n, ?_⟩
    rw [hag, hproto, TcpProtoSpec.ResetProgress.owedReplies_append,
      TcpProtoSpec.Replies.owedStep_replyAck _ hact]
    exact mem_queueDemand.mpr (.inl member)
  case isn_chosen =>
    exact old.isn_chosen.of_same rfl rfl rfl rfl rfl rfl hle (created_of_append _ hlog)
  case seat_reads =>
    exact seatReads_of_append old.seat_reads rfl rfl rfl rfl rfl rfl id rfl hag _ hlog
      (fun _ _ _ => (TcpLayerTopRowReads.noRed_cons True.intro TcpLayerTopRowReads.noRed_nil))
  case syn_recv_lost =>
    exact synRecvLost_of_same old.syn_recv_lost rfl rfl rfl rfl rfl
      (by rw [hproto]; exact synLost_snoc_received _ _ (by rw [beq_false_of_ne hne, Bool.false_and]))
      (by rw [hours])
  case timer_resend_cursor =>
    exact timeoutResendCursor_of_unacked old.timer_resend_cursor hft una una rfl id

/-- **`RowRecords` across the passive SYN retry**, given the R1 facts of the rewound row. -/
theorem rowRecords_synRecv_retry
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx} {m : RecvMore}
    (eff : U64) (old : RowRecords deviceMtu lwE row inc) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .replyAck)
    (hnc : crossingSynAck inc.proto x = false)
    (heard : row.agreed.ecn = .On → TcpLayerEcnRefused.refusesEcn inc.proto x = false)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hnest : established inc.agreed inc.proto = false)
    (una : row.send.una = row.send.iss) (hsent : row.send.iss.val < row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1)
    (sent : (ourSyns inc.proto).any (·.isSynAck) = true)
    (owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto)
    (noFin : ourFinSeq inc.proto = none)
    (r1 : R1Row (TcpEffect.passiveSynRetryRow { row with now := eff }) inc')
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecords deviceMtu lwE (TcpEffect.passiveSynRetryRow { row with now := eff }) inc' := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  obtain ⟨recovery, reads, path, sack⟩ := old
  have fresh := reads.syn_recv_fresh hsr
  have recoverMax : row.congestion.recover.val + 1 = row.send.max.val := by
    have r := congrArg UScalar.val (fresh.recover_iss (Or.inr hsent))
    omega
  refine ⟨rowRecovery_synRecv_retry (flag := flag) eff recovery hact hag hlog hnest una hsent maxOne sent owed
      fresh.not_fast recoverMax r1,
    rowReads_synRecv_retry eff reads hsr hle hact hnc heard hag hlog una hsent sent noFin, ?_, ?_⟩
  · rw [passiveSynRetryRow_eq]
    exact path.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hlog
      (fun e he _ _ => by rw [List.mem_singleton] at he; subst he; exact ⟨nofun, nofun⟩)
  · rw [passiveSynRetryRow_eq]
    exact sack.of_same_hist id rfl (fun _ places => by
      rw [hag, hlog, sackReport_dropped _ _ _ hne]) rfl (Nat.le_refl _)
      (fun _ _ _ => Or.inr ⟨fresh.not_fast, by
        show row.send.iss.val ≤ row.send.una.val
        rw [una]⟩)
      (fun four => by
        rw [hag, hlog, TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process _ _ _ _ hne]
        exact sack.sack_dups_le four)
      (Nat.le_refl _) fun cursor => cursor.of_repeated_syn board (.inr hsr) una rfl rfl rfl rfl rfl

/-- The R1 facts of the rewound row: those of the answered row, which do not read SND.NXT, and
the advice clause, which the rewind (SND.NXT = SND.UNA) makes read the log. -/
theorem r1Row_synRecv_retry {row : conn.Conn Bf Rn} {inc inc' : Inc Msg} {x : Rx}
    {m : RecvMore} (eff : U64) (old : RowRecovery row inc)
    (hact : x.d.action = .replyAck)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ [.received x m])
    (hnest : established inc.agreed inc.proto = false)
    (advice : R1Advice (TcpEffect.passiveSynRetryRow { row with now := eff }) inc')
    (flag : inc.own.any Ev.isRebuilt = inc'.own.any Ev.isRebuilt := by cookie_flag) :
    R1Row (TcpEffect.passiveSynRetryRow { row with now := eff }) inc' := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have answered := rowRecovery_synRecv_nonProc (flag := flag) (inc' := inc') (x := x) (m := m) eff row.ack_owed
    true row.challenge row.ecn.ece_owed row.cold_mask eff old hne (.inr (.inl hact)) hag hlog rfl
    hnest
  rw [passiveSynRetryRow_eq] at advice ⊢
  exact ⟨answered.r1.guard, advice, answered.r1.report, answered.r1.advised, answered.r1.clock⟩

/-- Below R1 the advice clause holds of any row. -/
theorem r1Advice_of_below {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (below : retransmissionTimeouts inc.agreed (entries inc.log) (r1Pos row) < 3) :
    R1Advice row inc :=
  fun _ _ reached => absurd reached (Nat.not_le.mpr below)

/-- Negative advice as the last entry follows every send. -/
theorem adviceSince_snoc_advice {a : Agreed} {tr : List (Entry Msg)} {y : UInt32} {t : Nat} :
    AdviceSince a (tr ++ [.negativeAdvice t]) y := by
  intro i s n hi _ _ _
  have hlt : i < tr.length := by
    have bound := (List.getElem?_eq_some_iff.mp hi).1
    rw [List.length_append, List.length_singleton] at bound
    by_contra hge
    have heq : i = tr.length := by omega
    subst heq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    cases hi
  refine ⟨tr.length, t, hlt, by simp, ?_⟩
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

end TcpLayerTopRowsInvPlusArriveSynRecvRetry

#print axioms TcpLayerTopRowsInvPlusArriveSynRecvRetry.rowRecovery_synRecv_retry
#print axioms TcpLayerTopRowsInvPlusArriveSynRecvRetry.rowReads_synRecv_retry
#print axioms TcpLayerTopRowsInvPlusArriveSynRecvRetry.rowRecords_synRecv_retry
