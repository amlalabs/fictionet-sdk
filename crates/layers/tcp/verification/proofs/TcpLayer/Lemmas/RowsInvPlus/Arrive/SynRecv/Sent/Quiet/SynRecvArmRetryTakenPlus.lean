import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.QuietWaits
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.RetryR1
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.HeardRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Quiet.RetryAdviceRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun
import TcpLayer.Inv.PathRetry.Kept
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Cookie.Tag

/-! # The passive SYN retry over the carried relation

`synRecv_arm_retry_taken_plus`: the taken obligation with the row records
(`TakenArriveOblPlus`) for the `retrySynAck` outcome. Below R1 the take, `TcpTopRel`, `At`,
`OnTime` and the witness with `RowsInv`, `NotBeforeInv` and `DueInv` come from
`synRecv_arm_retry_step`, the records of the rewound row from `rowRecords_synRecv_retry` (the
R1 advice clause holds below R1: the counted timeouts are the row's retransmissions,
`retrans_origin_sync`). Past R1 they come from `synRecv_arm_retry_r1_step`, the log also
gaining the negative advice, and the records from `rowRecords_synRecv_retry_advice`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeArriveBase
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopRowsInvPlus TcpLayerTopRowRecovery
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenQuietWaits clears_waits_of_write rowRecords_heard unrefused_of_on)
open TcpLayerTopHandshakeSynRecvHeard (heardRow HeardMask)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArriveSynRecvRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The passive SYN retry on a sent SYN-RECEIVED row, carried.** -/
theorem synRecv_arm_retry_taken_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsPlus : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {rs : ReceiveState}
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    {off : Bool} {mask : U8}
    (refusal : off = TcpLayerEcnRefused.refusesEcn inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (kept : HeardMask off mask { row with now := eff })
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce
      (TcpEffect.rowSynOffer row sg) = ok (TcpEffect.passiveSynRetryReply { row with now := eff },
        TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff }))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed
      inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (retry : passiveSynRetry inc.agreed inc.proto (openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .replyAck false rs.queued none) = true)
    (prior : (ourSyns inc.proto).any (·.isSynAck) = true)
    (unpaced : TcpEffect.invalidAckWithinPace { row with now := eff } = false)
    (hnc : crossingSynAck inc.proto (openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .replyAck false rs.queued none) = false) :
    TakenQuietWaits mem laws config key cookieKey deviceMtu s l h now (.Upward (.Transport proto dg)) := by
  let x : Rx := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
    .replyAck false rs.queued none
  let nm := slotRecordId at_ row
  let row' := TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff }
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x segIn.ip)] }
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hlast : (cs nm).getLast? = some inc := by rw [hcs_nm]; simp
  have quiet := ((hRowsPlus.reads hslot hlast).awaited_quiet hsr).1
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have hent : entries inc'.log = entries inc.log ++ [.received x segIn.ip] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x segIn.ip)])) =
      entries (inc.carried ++ inc.own) ++ [.received x segIn.ip]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
  have hproto : inc'.proto = inc.proto ++ [.received x] := by
    show proj (entries inc'.log) = proj (entries inc.log) ++ [.received x]
    rw [hent, TcpLayerTopRowRecovery.proj_snoc_received]
  have hnest : established inc.agreed inc.proto = false :=
    TcpLayerTopRowsInvPlusArriveSynRecv.established_false_of_synReceived inc.agreed inc.proto env.phase
  have owed : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto := by
    show Reply.synAck ∈ owedReplies inc.agreed inc'.proto
    rw [hproto, TcpProtoSpec.ResetProgress.owedReplies_append,
      TcpProtoSpec.Replies.owedStep_replyAck _ rfl, ite_eq_left retry]
    exact mem_queueDemand.mpr (.inr rfl)
  have noFin : ourFinSeq inc.proto = none := (hm.fin_sent_iff hft).2 env.fin
  have hne : x.d.action ≠ .process := by
    show RxAction.replyAck ≠ RxAction.process
    decide
  have notWait : row.state ≠ .FinWait2 := by rw [hsr]; exact conn.State.noConfusion
  -- The retried SYN is not processed, so the send state of the log is the one before.
  have sndKept : sndState inc'.agreed (proj (entries inc'.log)) =
      sndState inc.agreed (proj (entries inc.log)) := by
    show sndState inc.agreed inc'.proto = sndState inc.agreed inc.proto
    rw [hproto]
    exact TcpLayerTopDataArriveRfcCore.sndState_snoc_nonProcess _ _ _ hne
  by_cases reached : row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS
  · -- Past R1: the arrival and the negative advice.
    have advise : TcpEffect.passiveSynRetryReply { row with now := eff } = .Advise := by
      unfold TcpEffect.passiveSynRetryReply
      exact ite_eq_left reached
    rw [advise] at hopen
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let inc2 : Inc Msg := { inc' with own := inc'.own ++ [.entry (.negativeAdvice t)] }
    obtain ⟨⟨sfT, harr, hobsT⟩, hR1, hAt, hOT, cs', hcs', hR', hRows', hNB', hDue'⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRetry.synRecv_arm_retry_r1_step F hRel hR hRowsPlus.1 hNB
        hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env refusal kept quiet hopen
        hrecvN retry unpaced hnc reached
    have hent2 : entries inc2.log = entries inc'.log ++ [.negativeAdvice t] := by
      show entries (inc'.carried ++ (inc'.own ++ [.entry (.negativeAdvice t)])) =
        entries (inc'.carried ++ inc'.own) ++ [.negativeAdvice t]
      rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
    have hRec' := recordsInv_step (cs' := cs')
      (ends := fun _ => .of_four (by change HasFourTuple row.state; exact hft)) (s' :=
        { ({ s2 with rows := back2 (some row') } : Tcp M Bf Rn Rw Ow) with
          reports_owed := row'.reports.pending || s2.reports_owed, advice_owed := true })
      hRowsPlus.2 (F.back_count _) (F.back_other _)
      (fun n hn => by rw [hcs' n]; exact ite_eq_right hn) hslot (F.back_at _)
      (fun old => by
        change LastRecords deviceMtu (runsLaw laws) row' (cs' nm)
        rw [hcs' nm, ite_eq_left rfl]
        rw [hcs_nm] at old
        exact old.of_snoc (row' := row') (inc' := inc2)
          (expiry := fun _ => .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive
            (hent2.trans (congrArg (· ++ [.negativeAdvice t]) hent) |>.trans (List.append_assoc _ _ _))))
          (fun hold =>
          rowRecords_synRecv_retry_advice (inc1 := inc') (inc2 := inc2) eff
            (rowRecords_heard hold hsr kept.limited kept.iw) (hRowsPlus.1.slot_wf at_ row hslot).sack_board hsr hle rfl
            hnc (unrefused_of_on refusal)
            rfl hent rfl hent2 hnest
            env.una_iss hsent sendMax prior owed noFin)
          (OrphanDeadlineStep.of_state notWait)
          (fun r => (r.of_received (row' := row') (inc' := inc') rfl rfl rfl rfl rfl id rfl hent
            sndKept).of_silent_one rfl rfl rfl rfl rfl id rfl hent2 rfl))
    exact ⟨_, _, harr, TcpLayerFlow.tcpTopInvPlus_of_flowsObs hobsT ⟨hR1.kept, hR1.clock_inv, hR1.host_queue,
      ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩,
      hR1.only_logged, hR1.opened⟩, hAt, hOT,
      clears_waits_of_write hslot ((hobsT.2.2 at_).trans (F.back_at row'))
        (fun j ne => (hobsT.2.2 j).trans (F.back_other row' j ne)) (fun _ => rfl)⟩
  · -- Below R1: the arrival only.
    have silent : TcpEffect.passiveSynRetryReply { row with now := eff } = .None := by
      unfold TcpEffect.passiveSynRetryReply
      exact ite_eq_right reached
    rw [silent] at hopen
    obtain ⟨⟨sfT, harr, hobsT⟩, hR1, hAt, hOT, cs', hcs', hR', hRows', hNB', hDue'⟩ :=
      TcpLayerTopHandshakeSynRecvArmOtherRetry.synRecv_arm_retry_step F hRel hR hRowsPlus.1 hNB hDue
        hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env refusal kept quiet hopen hrecvN
        retry unpaced hnc reached
    -- Below R1 the counted timeouts of SND.UNA are below three (`retrans_origin_sync`).
    have below3 : ∀ hold : RowRecords deviceMtu (runsLaw laws) row inc,
        retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos row') < 3 := by
      intro hold
      have flight : row.send.una.val < row.send.max.val := by rw [env.una_iss]; exact hsent
      obtain ⟨_, _, count⟩ := hold.1.retrans_origin_sync hft flight
      have few : row.incarnation.retrans.retransmissions.val < conn.R1_RETRANSMISSIONS.val :=
        Nat.lt_of_not_le reached
      rw [conn.R1_RETRANSMISSIONS_val] at few
      have old : retransmissionTimeouts inc.agreed (entries inc.log)
          (UInt32.ofNat row.send.una.val) < 3 := by
        change row.retrans.retransmissions.val = _ at count
        have hmax : U8.max = 255 := by scalar_tac
        rw [count, Nat.min_def, hmax] at few
        split at few <;> omega
      show retransmissionTimeouts inc.agreed (entries inc'.log) (UInt32.ofNat row.send.una.val) < 3
      rw [hent, retransmissionTimeouts_snoc_received]
      split
      · omega
      · split
        · omega
        · exact old
    have hRec' := recordsInv_step (cs' := cs')
      (ends := fun _ => .of_four (by change HasFourTuple row.state; exact hft)) (s' := { ({ s2 with rows := back2 (some row') } :
        Tcp M Bf Rn Rw Ow) with reports_owed := row'.reports.pending || s2.reports_owed })
      hRowsPlus.2 (F.back_count _) (F.back_other _)
      (fun n hn => by rw [hcs' n]; exact ite_eq_right hn) hslot (F.back_at _)
      (fun old => by
        change LastRecords deviceMtu (runsLaw laws) row' (cs' nm)
        rw [hcs' nm, ite_eq_left rfl]
        rw [hcs_nm] at old
        exact old.of_snoc (row' := row') (inc' := inc')
          (expiry := fun _ => .of_not_silent (TcpLayerSynExpiry.not_silent_of_appended_receive hent))
          (fun hold =>
          rowRecords_synRecv_retry eff (rowRecords_heard hold hsr kept.limited kept.iw)
            (hRowsPlus.1.slot_wf at_ row hslot).sack_board hsr hle rfl hnc
            (unrefused_of_on refusal) rfl hent hnest env.una_iss hsent
            sendMax prior owed noFin
            (r1Row_synRecv_retry eff (rowRecords_heard hold hsr kept.limited kept.iw).1 rfl rfl hent hnest (r1Advice_of_below (below3 hold))))
          (OrphanDeadlineStep.of_state notWait)
          (fun r => r.of_received (row' := row') (inc' := inc') rfl rfl rfl rfl rfl id rfl hent
            sndKept))
    exact ⟨_, _, harr, TcpLayerFlow.tcpTopInvPlus_of_flowsObs hobsT ⟨hR1.kept, hR1.clock_inv, hR1.host_queue,
      ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩,
      hR1.only_logged, hR1.opened⟩, hAt, hOT,
      clears_waits_of_write hslot ((hobsT.2.2 at_).trans (F.back_at row'))
        (fun j ne => (hobsT.2.2 j).trans (F.back_other row' j ne)) (fun _ => rfl)⟩

end TcpLayerTopRowsInvPlusArriveSynRecvRetry
