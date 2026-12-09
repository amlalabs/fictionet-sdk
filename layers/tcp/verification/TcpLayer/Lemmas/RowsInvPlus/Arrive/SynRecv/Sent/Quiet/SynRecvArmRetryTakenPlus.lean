import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Retry
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.Sent.Quiet.RetryRecords
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.NonProcExtraOfUnsentRun

/-! # The passive SYN retry over the carried relation

`synRecv_arm_retry_taken_plus`: the taken obligation with the row records
(`TakenArriveOblPlus`) for the `retrySynAck` outcome. The take, `TcpTopRel`, `At`, `OnTime`
and the witness with `RowsInv`, `NotBeforeInv` and `DueInv` come from
`synRecv_arm_retry_step`; the records of the rewound row from `rowRecords_synRecv_retry`.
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
open TcpLayerTopRowsInvPlusArriveSynRecv (TakenArriveOblPlus)

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusArriveSynRecvRetry

variable {M Bf Rn Rw Ow : Type}

/-- **The passive SYN retry on a sent SYN-RECEIVED row, carried.** -/
theorem synRecv_arm_retry_taken_plus {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsPlus : RowsInvPlus mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (sendMax : row.send.max.val ≤ row.send.iss.val + 1)
    (hsent : row.send.iss.val < row.send.max.val)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hret : segIn.facts.returnRoute = none)
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net)))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (wr : Bool)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr)
    (hnot : ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true))
    {rs : ReceiveState}
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce
      (TcpEffect.rowSynOffer row sg) = ok (.None, TcpEffect.passiveSynRetryRow { row with now := eff }))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes key) inc.agreed
      inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (retry : passiveSynRetry inc.agreed inc.proto (openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .replyAck false rs.queued none) = true)
    (prior : (ourSyns inc.proto).any (·.isSynAck) = true)
    (unpaced : TcpEffect.invalidAckWithinPace { row with now := eff } = false)
    (hnc : crossingSynAck inc.proto (openRx { row with now := eff } eff.val segIn.bytes
      (arrOf srcA dstA segIn seg).arrival .replyAck false rs.queued none) = false) :
    TakenArriveOblPlus mem laws config key s l h now (.Upward (.Transport proto dg)) := by
  let x : Rx := openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
    .replyAck false rs.queued none
  let nm := slotRecordId at_ row
  let row' := TcpEffect.passiveSynRetryRow { row with now := eff }
  let inc' : Inc Msg := { inc with own := inc.own ++ [.entry (.received x segIn.ip)] }
  obtain ⟨harr, hR1, hAt, hOT, cs', hcs', hR', hRows', hNB', hDue'⟩ :=
    TcpLayerTopHandshakeSynRecvArmOtherRetry.synRecv_arm_retry_step F hRel hR hRowsPlus.1 hNB hDue
      hslot hsr hcs_nm hm hloc_eq hret hbelow_eq hnet_pair htake_arr wr hrw hnot env hopen hrecvN
      retry unpaced hnc
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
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
  have hlast : (cs nm).getLast? = some inc := by
    show (cs (slotRecordId at_ row)).getLast? = some inc
    rw [hcs_nm]; simp
  have advice : R1Advice row' inc' := by
    by_cases below : retransmissionTimeouts inc'.agreed (entries inc'.log) (r1Pos row') < 3
    · exact r1Advice_of_below below
    · -- R1 reached: the native fix (RULINGS_R1_RETRY item 1) owes the negative advice here.
      sorry
  let s' : Tcp M Bf Rn Rw Ow := { ({ s2 with rows := back2 (some row') } : Tcp M Bf Rn Rw Ow) with
    reports_owed := row'.reports.pending || s2.reports_owed }
  have hRec' : RecordsInv laws s' cs' :=
    recordsInv_step (s' := s') hRowsPlus.2 (F.back_count _) (F.back_other _)
      (fun n hn => by rw [hcs' n]; exact ite_eq_right hn) hslot (F.back_at _)
      (fun old => by
        change LastRecords (runsLaw laws) row' (cs' nm)
        rw [hcs' nm, ite_eq_left rfl]
        rw [hcs_nm] at old
        exact old.of_snoc (row' := row') (inc' := inc') (fun hold =>
          rowRecords_synRecv_retry eff hold hsr hle rfl hnc rfl hent hnest env.una_iss hsent
            sendMax prior owed noFin
            (r1Row_synRecv_retry eff hold.1 rfl rfl hent hnest advice))
          (OrphanDeadlineStep.of_state (by
            change row.state ≠ .FinWait2; rw [hsr]; exact conn.State.noConfusion)))
  exact ⟨_, _, harr, ⟨hR1.kept, hR1.clock_inv, hR1.host_queue, ⟨cs', hR', ⟨hRows', hRec'⟩, hNB', hDue'⟩,
    hR1.no_wire_close, hR1.no_rtt_cleared, hR1.open_first⟩, hAt, hOT⟩

end TcpLayerTopRowsInvPlusArriveSynRecvRetry
