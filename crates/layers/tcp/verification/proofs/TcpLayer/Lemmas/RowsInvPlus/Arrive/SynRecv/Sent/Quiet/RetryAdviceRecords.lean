import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Quiet.RetryRecords
import TcpLayer.Lemmas.Advice.LogKept
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict

/-! # Row records across the passive SYN retry that reaches R1

Past R1 the passive SYN retry owes negative advice (RFC 9293 section 3.8.3 (b)): the row's
advice flag is raised, and the log gains `.received x` and then `.negativeAdvice t`.
`rowRecords_synRecv_retry_advice` gives the rewound row's records against that log: the
answered row's records (`rowRecovery_synRecv_nonProc`), across the quiet advice entry
(`RowRecovery.append_quiet`), then the frame across SND.NXT and the flag, with the R1 advice
clause read off the advice entry (`adviceSince_snoc_advice`); the reads across the arrival
(`rowReads_synRecv_retry`) and the advice entry (`RObs.kept_of_quiet`).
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

/-- **`RowRecovery` across the passive SYN retry past R1**: the log gains the arrival and the
negative advice. -/
theorem rowRecovery_synRecv_retry_advice {row : conn.Conn Bf Rn} {inc inc1 inc2 : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} (eff : U64) (old : RowRecovery row inc)
    (hact : x.d.action = .replyAck)
    (hag : inc1.agreed = inc.agreed)
    (hlog : entries inc1.log = entries inc.log ++ [.received x m])
    (hag2 : inc2.agreed = inc1.agreed)
    (hlog2 : entries inc2.log = entries inc1.log ++ [.negativeAdvice t])
    (hnest : established inc.agreed inc.proto = false)
    (una : row.send.una = row.send.iss) (hsent : row.send.iss.val < row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1)
    (sent : (ourSyns inc.proto).any (·.isSynAck) = true)
    (owed : Reply.synAck ∈ owedReplies inc1.agreed inc1.proto)
    (notFast : row.congestion.recovery ≠ .Fast)
    (recoverMax : row.congestion.recover.val + 1 = row.send.max.val)
    (flag1 : inc.own.any Ev.isRebuilt = inc1.own.any Ev.isRebuilt := by cookie_flag)
    (flag2 : inc1.own.any Ev.isRebuilt = inc2.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecovery (TcpEffect.passiveSynRetryRow { row with now := eff }) inc2 := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  have answered := rowRecovery_synRecv_nonProc (flag := flag1) (inc' := inc1) (x := x) (m := m) eff row.ack_owed
    true row.challenge row.ecn.ece_owed row.cold_mask eff old hne (.inr (.inl hact)) hag hlog rfl
    hnest
  have quietL : ∀ e ∈ [Entry.negativeAdvice t], Quiet e := fun e he => by
    rw [List.mem_singleton] at he; subst he; exact TcpLayerTopAdviceEntry.quiet t
  have advised := answered.append_quiet (es := [.negativeAdvice t]) id rfl rfl rfl rfl rfl rfl rfl
    (fun _ => rfl) rfl hag2 hlog2 quietL id rfl
    (fun prior => karnUnsampled_snoc (flag := flag2) prior id rfl rfl rfl rfl hag2 hlog2 (fun _ _ => nofun))
    (fun prior => rtoEst_of_same prior id rfl (by
      rw [hag2, hlog2, TcpLayerTopAdviceEntry.rtoAfter_snoc]))
    (fun prior => lastSendLe_of_same prior id rfl (by
      rw [hlog2]; exact lastTextSendAt_append_quiet _ _ quietL))
    (fun prior => prior.append_quiet rfl rfl rfl rfl rfl rfl hag2 hlog2 quietL)
    (fun prior => prior.of_same id rfl rfl rfl rfl rfl)
    (fun prior => flightCover_of_same prior id rfl rfl hag2 ⟨_, hlog2⟩)
    rfl
    (fun prior => FastGate.append_quiet prior id Iff.rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl hag2 hlog2 quietL)
    (iwRow := id) (ltRow := id)
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.received x]
    rw [hlog, TcpLayerTopRowRecovery.proj_snoc_received]
  have hproto2 : inc2.proto = inc1.proto := by
    show proj (entries inc2.log) = proj (entries inc1.log)
    rw [hlog2, TcpLayerTopAdviceEntry.proj_snoc]
  rw [passiveSynRetryRow_eq]
  refine rowRecovery_frame advised [.sendNext] (by rr_parts_by []) RFld.all
    (fun f _ => RFld.logKept_same rfl f) ?_
  rr_fields
  case fast_gate =>
    intro four
    obtain ⟨-, c2, c3, -⟩ := advised.fast_gate four
    exact ⟨fun _ => recoverMax, c2, c3, fun fast => absurd fast notFast⟩
  case go_back =>
    exact GoBackCover.of_caught (by
      show row.send.iss.val ≤ row.send.una.val
      rw [una])
  case go_back_pending =>
    intro _ z hz1 hzu hz2
    change row.send.iss.val ≤ z at hz1
    change z < row.send.max.val at hz2
    refine Or.inr (Or.inr ⟨by show z = row.send.iss.val; omega, ?_, ?_⟩)
    · show (ourSyns (proj (entries inc2.log))).any (·.isSynAck) = true
      rw [hlog2, TcpLayerTopAdviceEntry.proj_snoc, hlog]
      exact ourSyns_synAck_append sent
    · show Reply.synAck ∈ owedReplies inc2.agreed inc2.proto
      rw [hag2, hproto2]
      exact owed
  case r1 =>
    refine ⟨advised.r1.guard, ?_, advised.r1.report, advised.r1.advised, advised.r1.clock⟩
    intro _ _ _ _ _
    rw [hlog2]
    exact adviceSince_snoc_advice

/-- **`RowRecords` across the passive SYN retry past R1.** -/
theorem rowRecords_synRecv_retry_advice
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc inc1 inc2 : Inc Msg} {x : Rx} {m : RecvMore} {t : Nat}
    (eff : U64) (old : RowRecords deviceMtu lwE row inc) (board : TcpLayerSackInv.SackBoardInv lwE row)
    (hsr : row.state = .SynReceived)
    (hle : row.now.val ≤ eff.val)
    (hact : x.d.action = .replyAck)
    (hnc : crossingSynAck inc.proto x = false)
    (heard : row.agreed.ecn = .On → TcpLayerEcnRefused.refusesEcn inc.proto x = false)
    (hag : inc1.agreed = inc.agreed)
    (hlog : entries inc1.log = entries inc.log ++ [.received x m])
    (hag2 : inc2.agreed = inc1.agreed)
    (hlog2 : entries inc2.log = entries inc1.log ++ [.negativeAdvice t])
    (hnest : established inc.agreed inc.proto = false)
    (una : row.send.una = row.send.iss) (hsent : row.send.iss.val < row.send.max.val)
    (maxOne : row.send.max.val ≤ row.send.iss.val + 1)
    (sent : (ourSyns inc.proto).any (·.isSynAck) = true)
    (owed : Reply.synAck ∈ owedReplies inc1.agreed inc1.proto)
    (noFin : ourFinSeq inc.proto = none)
    (flag1 : inc.own.any Ev.isRebuilt = inc1.own.any Ev.isRebuilt := by cookie_flag)
    (flag2 : inc1.own.any Ev.isRebuilt = inc2.own.any Ev.isRebuilt := by cookie_flag) :
    RowRecords deviceMtu lwE (TcpEffect.passiveSynRetryRow { row with now := eff }) inc2 := by
  have hne : x.d.action ≠ .process := by rw [hact]; decide
  obtain ⟨recovery, reads, path, sack⟩ := old
  have fresh := reads.syn_recv_fresh hsr
  have recoverMax : row.congestion.recover.val + 1 = row.send.max.val := by
    have r := congrArg UScalar.val (fresh.recover_iss (Or.inr hsent))
    omega
  have hproto2 : inc2.proto = inc1.proto := by
    show proj (entries inc2.log) = proj (entries inc1.log)
    rw [hlog2, TcpLayerTopAdviceEntry.proj_snoc]
  have hboth : entries inc2.log = entries inc.log ++ [.received x m, .negativeAdvice t] := by
    rw [hlog2, hlog, List.append_assoc]; rfl
  have reads1 := rowReads_synRecv_retry eff reads hsr hle hact hnc heard hag hlog una hsent sent noFin
  refine ⟨rowRecovery_synRecv_retry_advice eff recovery hact hag hlog hag2 hlog2 hnest una hsent
      maxOne sent owed fresh.not_fast recoverMax flag1 flag2, ?_, ?_, ?_⟩
  · refine RowReads.frame reads1 [] (by parts_same) [] (by xparts_same) RObs.all
      (RObs.kept_of_quiet hag2 _ hlog2 hproto2 (fun e he => by
        rw [List.mem_singleton] at he; subst he; exact True.intro))
      allStates (mem_allStates _) ?_
    reads_rest
  · rw [passiveSynRetryRow_eq]
    exact path.of_append (RowPathCong.same_state rfl) rfl rfl rfl rfl hboth
      (fun e he _ _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> exact ⟨nofun, nofun⟩)
  · rw [passiveSynRetryRow_eq]
    exact sack.of_same_hist id rfl (fun _ places => by
      rw [hag2, hag, hlog2, sackReport_append _ _ _ _ (fun e member _ => by rw [List.mem_singleton.mp member]; nofun)
        (fun e member _ _ => by rw [List.mem_singleton.mp member]; nofun), hlog, sackReport_dropped _ _ _ hne])
      rfl (Nat.le_refl _)
      (fun _ _ _ => Or.inr ⟨fresh.not_fast, by
        show row.send.iss.val ≤ row.send.una.val
        rw [una]⟩)
      (fun four => by
        rw [hag2, hag, hlog2, TcpLayerTopRowSackDup.sackDupAcks_snoc_nonrx _ _ _ (fun _ _ h => by cases h) (fun _ h => by cases h),
          hlog, TcpLayerTopRowSackDup.sackDupAcks_snoc_received_not_process _ _ _ _ hne]
        exact sack.sack_dups_le four)
      (Nat.le_refl _) fun cursor => cursor.of_repeated_syn board (.inr hsr) una rfl rfl rfl rfl rfl

#print axioms rowRecovery_synRecv_retry_advice
#print axioms rowRecords_synRecv_retry_advice

end TcpLayerTopRowsInvPlusArriveSynRecvRetry
