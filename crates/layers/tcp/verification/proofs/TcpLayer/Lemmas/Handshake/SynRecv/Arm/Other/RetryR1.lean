import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Retry
import TcpLayer.Lemmas.Flow.FlowsObs
import TcpLayer.Lemmas.Advice.Rel
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.RowsInvPlus.Arrive.SynRecv.RowRecordsSynRecvNonProc
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Waited

/-! # The passive SYN retry past R1

Once R1 is reached, the SYN,ACK the retry sends again owes negative advice before it (RFC 9293
section 3.8.3 (b), ruling R1 retry): the native retry raises the row's advice flag and answers
`Advise`, which raises the host's (`synRecv_take_advise`). `synRecv_arm_retry_r1_step`: the arrival logs
`.received x` (`synRecv_arm_retry_rewound`, the rewound row) and then
`.negativeAdvice t` at the same time (`TcpLayerTopAdviceEntry.rel_snoc_advice`, the row's and
the host's flags raised).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeArriveBase
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopHandshakeSynRecvClassifyEnv TcpLayerTopHandshakeSynRecvArmOtherRx
open TcpLayerTopHandshakeSynRecvHeard (heardRow HeardMask)
open TcpLayerTopTimersTickFrame (SlotUpdate)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvArmOtherRetry

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **The passive SYN retry past R1**: the take, the relation after the arrival and the negative
advice, and the witness of the grown log. -/
theorem synRecv_arm_retry_r1_step {mem : memory.Memory M Bf Rn Rw Ow}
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
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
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
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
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
    (quiet : ectEver inc.proto = false)
    (hopen : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ce (TcpEffect.rowSynOffer row sg) =
        ok (.Advise, TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff }))
    (hrecvN : RecvOk (netSwap (netOf net)) (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none))
    (retry : passiveSynRetry inc.agreed inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none) = true)
    (unpaced : TcpEffect.invalidAckWithinPace { row with now := eff } = false)
    (hnc : crossingSynAck inc.proto (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none) = false)
    (reached : row.incarnation.retrans.retransmissions >= conn.R1_RETRANSMISSIONS) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let x : Rx := (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        .replyAck false rs.queued none)
    let nm := slotRecordId at_ row
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn nm ⟨some inc.pair, none, .entry (.received x segIn.ip)⟩)
    let adv : CallsEv Msg := .negativeAdvice nm inc.pair t
    let row' := TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff }
    let s' : Tcp M Bf Rn Rw Ow := { ({ s2 with rows := back2 (some row') } : Tcp M Bf Rn Rw Ow) with
        reports_owed := row'.reports.pending || s2.reports_owed, advice_owed := true }
    let inc1 : Inc Msg := { inc with own := inc.own ++ [.entry (.received x segIn.ip)] }
    (∃ sf, (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, sf) ∧
      TcpLayerTopDataGeneralDefs.TcpObsEq mem { sf with flows := s'.flows } s') ∧
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ [ev, adv]) (h ++ [.below (.Upward (.Transport proto dg))]) ∧
    r.At t [ev, adv] ∧
    OnTime r l [ev, adv] t t ∧
    ∃ cs', (∀ n, cs' n = if n = nm then
        init ++ [{ inc1 with own := inc1.own ++ [.entry (.negativeAdvice t)] }] else cs n) ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [ev, adv])) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ [ev, adv]) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ [ev, adv]) ∧ DueInv deviceMtu mem laws s' cs' (l ++ [ev, adv]) := by
  intro r x nm t ev adv row' s' inc1
  have hrow : row' = TcpLayerTopAdviceEntry.advised (rewoundRow (heardRow off mask row) eff) :=
    passiveSynRetryRow_of_reached reached
  have hne : x.d.action ≠ .process := by
    show RxAction.replyAck ≠ RxAction.process
    decide
  -- The take writes the advised row back and raises the host's advice flag.
  obtain ⟨sfT, htkT, hobsT⟩ := synRecv_take_advise F hsr wr hrw hnot hopen
  rw [waitedRow_syn (row := TcpEffect.passiveSynRetryRow { heardRow off mask row with now := eff }) (by
    change row'.send.una = row'.send.iss; rw [hrow]; exact env.una_iss)] at hobsT
  have harr := htake_arr _ _ htkT
  -- The arrival, the rewound row written back.
  obtain ⟨hRel1, hAt1, hOT1, cs1, hcs1, hR1, hRows1, hNB1, hDue1⟩ :=
    synRecv_arm_retry_rewound F hRel hR hRows hNB hDue hslot hsr hcs_nm hm hloc_eq hret hbelow_eq
      hnet_pair env refusal kept quiet hrecvN retry unpaced hnc
  let rw0 := rewoundRow (heardRow off mask row) eff
  let s1 : Tcp M Bf Rn Rw Ow := { ({ s2 with rows := back2 (some rw0) } : Tcp M Bf Rn Rw Ow) with
    reports_owed := rw0.reports.pending || s2.reports_owed }
  have hslot1 : SlotSome mem s1 at_ rw0 := by
    obtain ⟨n, hn, hlt, _⟩ := hslot
    exact ⟨n, by rw [F.back_count]; exact hn, hlt, F.back_at _⟩
  have hup : SlotUpdate mem s1 s' at_ (TcpLayerTopAdviceEntry.advised rw0) :=
    { clock := rfl, owed := rfl, owed_start := rfl, owed_len := rfl, key_eq := rfl, turn := rfl,
      deferred_mask := rfl, deferred_at := rfl
      count := (F.back_count _).trans (F.back_count _).symm
      other := fun j hj => (F.back_other _ j hj).trans (F.back_other _ j hj).symm
      at_row := by
        show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back2 (some row')) at_ = _
        rw [F.back_at, hrow] }
  have hro : s'.reports_owed = s1.reports_owed := by
    show (row'.reports.pending || s2.reports_owed) = (rw0.reports.pending || s2.reports_owed)
    rw [hrow]; rfl
  have hao : s'.advice_owed = true := rfl
  have hft : HasFourTuple rw0.state := by
    show HasFourTuple row.state
    rw [hsr]; trivial
  have hcs1_nm : cs1 (slotRecordId at_ rw0) = init ++ [inc1] := by
    rw [hcs1]
    exact ite_eq_left rfl
  have hproto1 : inc1.proto = inc.proto ++ [.received x] := by
    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x segIn.ip)]))) =
      proj (entries (inc.carried ++ inc.own)) ++ [.received x]
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry,
      TcpLayerTopRowRecovery.proj_snoc_received]
  have started : phase inc1.agreed inc1.proto ≠ .start := by
    show phase inc.agreed inc1.proto ≠ .start
    rw [hproto1, TcpLayerTopDataArriveRfcCore.phase_snoc_nonProcess _ _ _ hne, env.phase]
    decide
  have hnest : established inc1.agreed inc1.proto = false := by
    show established inc.agreed inc1.proto = false
    rw [hproto1, TcpLayerTopDataArriveRfcCore.established_snoc_nonProcess _ _ _ hne]
    exact TcpLayerTopRowsInvPlusArriveSynRecv.established_false_of_synReceived inc.agreed inc.proto
      env.phase
  have htime : s1.clock.val = t := by
    show s2.clock.val = _
    rw [F.clock2]; exact F.clock_eq.symm
  -- The negative advice, the advised row and the host's flag.
  obtain ⟨hRel2, hAt2, hOT2, cs2, hcs2, hR2, hRows2, hNB2, hDue2⟩ :=
    TcpLayerTopAdviceEntry.rel_snoc_advice hRel1 hR1 hRows1 hNB1 hDue1 hslot1 hup hro hao hft
      hcs1_nm started hnest htime
  have hlog : l ++ [ev, adv] = (l ++ [ev]) ++ [adv] := by simp
  rw [hlog]
  refine ⟨⟨sfT, harr, hobsT⟩, hRel2, ?_, ?_, cs2, fun n => ?_, hR2, hRows2, hNB2, hDue2⟩
  · intro e he
    rcases List.mem_cons.mp he with he | he
    · exact hAt1 e (List.mem_singleton.mpr he)
    · exact hAt2 e he
  · intro recoverable
    have later := hOT2 (hOT1 recoverable)
    rw [hlog]
    exact later
  · rw [hcs2 n]
    show (if n = nm then init ++ [{ inc1 with own := inc1.own ++ [.entry (.negativeAdvice t)] }]
      else cs1 n) = _
    by_cases hn : n = nm
    · rw [ite_eq_left hn, ite_eq_left hn]
    · rw [ite_eq_right hn, ite_eq_right hn, hcs1 n]
      exact ite_eq_right hn

#print axioms synRecv_arm_retry_r1_step

end TcpLayerTopHandshakeSynRecvArmOtherRetry
