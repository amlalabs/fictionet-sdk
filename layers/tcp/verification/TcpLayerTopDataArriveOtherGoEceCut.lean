import TcpLayerTopDataArriveQuietResidual
import TcpLayerTopEceCutReaction
import TcpLayerTopCloseArrivePeerFinResidualCongSync
import TcpLayerTopStreamClosedRxCut

/-! # The ESTABLISHED advancing ACK with an ECN-Echo cut (`TcpLayerTopDataArriveOtherGoEceCut`)

RFC 3168 section 6.1.2: an advancing ACK outside a SACK entry whose ECN-Echo `handle_ece` cuts
on (`eceCut`). The ACK check holds cwnd under ECN-Echo (`advance_una_cold`) and then cuts:
cwnd and ssthresh at most the row's, the SMSS kept (`adv_ece_congestion`). The burst carries the
cut's congestion record and `cwndReduced`.

* `adv_cut_reaction_ok_core`: `AdvReactionOk` without `cwndReduced` for a record that keeps the
  SMSS and lowers or keeps cwnd and ssthresh (`CongestionStepOk`'s ACK-of-new-data branch).
* `adv_cut_reaction_ok_any`: with `cwndReduced` (`adv_reaction_ece_cut`), on any open-data,
  CLOSING or LAST-ACK row past our SYN; `est_adv_cut_reaction_ok` on ESTABLISHED.
* `est_adv_cut_cubic_sync`: `rowCubicSync` after the cut (the CUBIC epoch ends or the row's CUBIC
  state and cwnd are kept).
* `est_adv_procOut_cut`: `ProcOut` (`est_adv_procOut_no_cut` with the cut's burst).
* `otherGoEstAdvCutStep_holds`: the arm `EstAdvCutSlice` of `other_go`. In fast recovery an
  ECN-Echo is no cut (`not_eceCut_of_fast`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec go_slice_ack_view_with_retransmit)
open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered)
open TcpLayerTopDataGeneralGoSameAckFields
  (eceBlock eceGuard eceCut SameAckFirst same_ack_ecn_row ece_bit open_fields
   quietReaction_time)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact
  (QuietReact quietReact_reaction quietReact_react quietReaction_quiet lossSuffix_quiet
   react_kept react_frame procInc_cons_split reads_kept same_ack_procRowOk_react
   QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (no_further_reactions)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArrivePeerFin (open_data_has_four_tuple)
open TcpLayerTopRowsInvPlus (RowRecords)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerTopDataArriveQuietInputs
open TcpLayerTopDataArriveQuietResidual

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveOtherGoEceCut

variable {M Bf Rn Rw Ow Ls : Type}
  {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## The reaction -/

open TcpLayerTopDataGeneralGoAdvCongCc (cubicOn_head) in
open TcpLayerTopDataGeneralGoAdvCong (adv_ca_acked adv_repair_acked congestionNow_head) in
/-- **`AdvReactionOk` without `cwndReduced` for an advancing ACK outside fast recovery whose
record lowers or keeps cwnd and ssthresh** (either controller): `CongestionStepOk`'s branch for
an ACK of new data outside a loss episode bounds cwnd from above only (`adv_cubic_record`), and a
record no larger than the row's adds no growth to a congestion-avoidance or repair budget
(`adv_record_ca_cubic`, `record_repair_cubic`). The ACK is no repair (no loss episode). -/
theorem adv_cut_reaction_ok_core
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {net : Network} {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hestL : established inc.agreed inc.proto = true)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hms : c'.congestion.mss = c.congestion.mss)
    (hss : c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hcw : c'.congestion.cwnd.val ≤ c.congestion.cwnd.val)
    (hre : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (hcap : c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net
      inc.agreed (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg))
    (hrtt : ∀ r, optRtt = some r → ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (honce : ∀ i s0 n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      x m optRtt optUrg
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      false := by
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hspan : c.send.max.val - c.send.una.val < 4294967296 := by have := env.flight_le; omega
  obtain ⟨record, -, hep⟩ := adv_cubic_record (m := m) (optRtt := optRtt)
    (optUrg := optUrg) (nw := c'.congestion) (x := x)
    (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL hnf hnew
    (fun hlt => absurd hcw (Nat.not_le.mpr hlt)) hms hss hcap
    (fun hlt => absurd hcw (Nat.not_le.mpr hlt))
  obtain ⟨⟨pc, hpc, hpcw, -, -⟩, -⟩ := hmatch0.cong_sync hft hestL
  refine ⟨adv_ca_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    adv_repair_acked hmatch0 hft hestL hss0.2.1 hss0.2.2.1 env.una_le_max hspan,
    hrtt, fun cv hc => ?_, fun h => absurd h (by simp), fun h => ?_, honce⟩
  · obtain rfl := (Option.some.inj hc).symm
    refine ⟨record,
      adv_record_ca_cubic (x := x) (m := m) (optRtt := optRtt)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL (Or.inr hcw) hre hss0.2.1
        hss0.2.2.1 env.una_le_max hspan,
      fun _ _ _ _ _ _ _ _ _ pc1 hpc1 => ?_,
      record_repair_cubic (x := x) (m := m) (optRtt := optRtt)
        (optUrg := optUrg) (nw := c'.congestion) hmatch0 hft hestL (Or.inr hcw) hre hss0.2.1
        hss0.2.2.1 env.una_le_max hspan⟩
    have hnow3 : congestionNow (entries inc.log ++ Entry.received x m ::
        headEs x.t optRtt optUrg) = some pc := by
      rw [congestionNow_head]; exact hpc
    change congestionNow (entries inc.log ++ Entry.received x m ::
        headEs x.t optRtt optUrg) = some pc1 at hpc1
    rw [hnow3] at hpc1
    obtain rfl := Option.some.inj hpc1
    show c'.congestion.cwnd.val ≤ pc.cwnd + c'.congestion.mss.val
    omega
  · unfold repairs at h
    rw [hep] at h
    cases h

#print axioms adv_cut_reaction_ok_core

open TcpLayerTopDataGeneralGoAdvCongCc (adv_ece_congestion) in
/-- **The ACK check's congestion state on an advancing ACK with an ECN-Echo cut, outside fast
recovery and with no SACK entry**, on any open-data, CLOSING or LAST-ACK row (`OpenEnv`): the
SMSS kept, cwnd and ssthresh at most the row's,
`round_end` kept or at SND.MAX, and either the CUBIC epoch over or the CUBIC state and cwnd
kept (`adv_ece_congestion`, `adv_ack_congestion_cases_ece`). -/
theorem est_adv_cut_congestion
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast) (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg) :
    c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.ssthresh.val ≤ c.congestion.ssthresh.val ∧
      c2.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      (c2.congestion.round_end = c.congestion.round_end ∨
        c2.congestion.round_end = c.send.max) ∧
      c2.congestion.recovery ≠ .Fast ∧
      ((c.cc.cubic.epoch_active = true → c.settings.algorithm = .Cubic) →
        c2.cc.cubic.epoch_active = true → c2.cc.cubic = c.cc.cubic ∧
          c2.congestion.cwnd = c.congestion.cwnd) := by
  obtain ⟨ack', hlift', _, hle⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  have hon := TcpLayerTopEceCutReaction.eceCut_ecn_on hcut
  have hece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true := by
    have hb := hcut.1
    unfold eceBlock at hb
    rw [← ece_bit]
    exact ((Bool.and_eq_true _ _).mp hb).2
  obtain ⟨ce, frame, -, round, hc2, -⟩ :=
    adv_ece_congestion (runsLaw laws) env.sacked hlim env.cong notSynReceived notTimeWait
      env.next_lim env.send_shift hgo hlift hadv hle hnf hon hece hquiet
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, cubic, -⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) env.sacked hlim
      env.cong notSynReceived notTimeWait env.next_lim env.send_shift hgo hlift hadv hle hnf hon
      hece
  obtain ⟨fmss, -, -, -, fcw, fss, -⟩ := frame
  refine ⟨by rw [hc2]; exact fmss, by rw [hc2]; exact fss, by rw [hc2]; exact fcw,
    by rw [hc2]; exact round, by rw [hc2]; simp, fun halg hep => ?_⟩
  obtain ⟨h1, h2, -⟩ := cubic halg hep
  exact ⟨h1, h2⟩

#print axioms est_adv_cut_congestion

/-- **The advancing ECN-Echo cut's record within the cut** (RFC 3168 section 6.1.2): outside fast
recovery and with no SACK entry, the row the ACK check leaves carries `handle_ece`'s cut values
(`adv_ack_congestion_cases_ece`'s last clause, `handle_ece_cut_cong`): SMSS kept, cwnd within
`cutCwnd` of the flight, ssthresh at most its loss threshold. -/
theorem est_adv_cut_bound
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (hnf : c.congestion.recovery ≠ .Fast) (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg) :
    c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.cwnd.val ≤ TcpLayerTopStreamClosedRxCutBase.cutCwnd c.settings.algorithm
        c.congestion.cwnd.val (c.send.max.val - c.send.una.val) c.congestion.mss.val ∧
      c2.congestion.ssthresh.val ≤ lossThresholdFor
        (TcpLayerTopCloseArriveUnaSpec.isCubic c.settings.algorithm)
        (c.send.max.val - c.send.una.val) c.congestion.mss.val := by
  obtain ⟨ack', hlift', _, hle⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hquiet : c2.congestion.recovery ≠ .Fast :=
    not_fast2_of_not_fast_and_not_advEntered hnf hno_ent
  have hon := TcpLayerTopEceCutReaction.eceCut_ecn_on hcut
  have hece : (TcpProtoSpec.Flags.ofNat sg.flags.val).ece = true := by
    have hb := hcut.1
    unfold eceBlock at hb
    rw [← ece_bit]
    exact ((Bool.and_eq_true _ _).mp hb).2
  obtain ⟨ce, bE, aE, -, -, -, beforeCong, -, -, -, -, -, tail, branch, -, -, cut, _⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_congestion_cases_ece (runsLaw laws) env.sacked hlim
      env.cong notSynReceived notTimeWait env.next_lim env.send_shift hgo hlift hadv hle hnf hon
      hece
  rcases branch with same | ⟨_, entered⟩
  · subst same
    have hg := hcut.2
    unfold eceGuard at hg
    simp only [not_or] at hg
    obtain ⟨hne, hg1, hg2⟩ := hg
    obtain ⟨cm, cw, css⟩ := cut (fun h => h.elim hg1 hg2) hne
    rw [tail.1.trans beforeCong]
    exact ⟨cm, cw, css⟩
  · exact (hquiet ((congrArg congestion.Congestion.recovery tail.1).trans entered.2.2.2.2.1)).elim

#print axioms est_adv_cut_bound

/-- **`AdvReactionOk` of an advancing ACK with an ECN-Echo cut on any open-data, CLOSING or
LAST-ACK row past our SYN**, outside fast recovery and with no SACK entry, for the decision of
any CE mark and queue and every urgent report: the cut's record (`est_adv_cut_congestion`,
`adv_cut_reaction_ok_core`, the facts every advancing ACK reads from `adv_base_any`) and
`cwndReduced`, which a processed ECN-Echo on a connection that may mark justifies in a window not
yet reduced (`adv_reaction_ece_cut`, `eceCut_facts`), the log not in LAST-ACK after the receive
(`hlast`, the caller's: `lastAck_of_fin_unsent` while our FIN is unsent). -/
theorem adv_cut_reaction_ok_any
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ack : U64} {tv : U32} {ceHon : Bool} {q : List UInt32}
    (optUrg : Option Nat)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg)
    (hlast : lastAck inc.agreed (inc.proto ++ [.received
      (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv))]) = false) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process ceHon q (sampOf c sg.stamps ack tv))
      m (rttOf c sg.stamps ack tv) optUrg
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      (decide (eceCut c sg)) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hnsr : c.state ≠ .SynReceived := by
    rcases env.state with h0 | h0 | h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hestL, -, -, hnew, hrtt, hcap, honce⟩ := adv_base_any (net := net) (m := m) ceHon q hrel
    hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo htailSend
    hiu hlift hadv htv
  obtain ⟨cmss, css, ccw, cround, -, -⟩ :=
    est_adv_cut_congestion env hgo hlift hadv hnf hno_ent hcut
  have initial := adv_cut_reaction_ok_core (config := config) (key := key) (net := net) (m := m)
    (optRtt := rttOf c sg.stamps ack tv) (optUrg := optUrg) hmatch0 env hft hiu hestL hnf
    (by rw [htailCong]; exact cmss) (by rw [htailCong]; exact css) (by rw [htailCong]; exact ccw)
    (by rw [htailCong]; exact cround) hnew (hcap optUrg) hrtt honce
  refine TcpLayerTopEceCutReaction.adv_reaction_ece_cut initial (fun hc => ?_)
  obtain ⟨net', -, -, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨hece, hmay, hred⟩ := TcpLayerTopEceCutReaction.eceCut_facts (seg := arv.segment)
    hmatch0 hrec.2.1 hft hnss
    (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hnsr)
    rfl rfl rfl
    (TcpLayerTopReducedWindowCut.sentNew_le_of_trace (net := net') htr hmatch0 hft
      (Nat.lt_of_lt_of_le hiu env.una_le_max) env.una_le_max env.flight_le)
    hseg hc
  exact ⟨TcpLayerTopEceCutReaction.canReduce_of_row hmatch0 rfl
    (fun h => absurd (hlast.symm.trans h) Bool.false_ne_true), hece, hmay, hred⟩

#print axioms adv_cut_reaction_ok_any

/-- A receive on a row that takes text (ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2) before the peer's
FIN leaves the log outside LAST-ACK: with our FIN unsent `ourFinSeq` stays none; with it sent the
close was active (`activeClose_of_ourFinSeq_some_peerFinSeq_none`, the peer's FIN not taken:
`rcv_sync`), and a receive keeps `activeClose` and `ourFinSeq`. -/
theorem lastAck_takesText_receive {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx}
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hrfin : c.recv.fin = false) :
    lastAck inc.agreed (inc.proto ++ [.received x]) = false := by
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hnss : c.state ≠ .SynSent := TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent ht
  obtain ⟨-, -, -, -, -, hpeer, -⟩ := hm.rcv_sync hft hnss
  rw [hrfin] at hpeer
  have hpf : peerFinSeq inc.agreed inc.proto = none := by
    cases hp : peerFinSeq inc.agreed inc.proto with
    | none => rfl
    | some _ => rw [hp] at hpeer; cases hpeer
  unfold lastAck
  rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received,
    TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received]
  cases hof : ourFinSeq inc.proto with
  | none => simp
  | some fs =>
    rw [TcpLayerTopCloseArriveRfc.activeClose_of_ourFinSeq_some_peerFinSeq_none _ _ hof hpf]
    simp

#print axioms lastAck_takesText_receive

/-- **`AdvReactionOk` of an advancing ACK with an ECN-Echo cut on a row the ACK keeps in its
state** (`AdvKept`: ESTABLISHED, or FIN-WAIT-1 leaving our FIN unacknowledged), outside fast
recovery and with no SACK entry, for every queue and urgent report: `adv_cut_reaction_ok_any`,
past our SYN (`advKept_iss_lt_una`), the log outside LAST-ACK after the receive
(`lastAck_takesText_receive`). -/
theorem est_adv_cut_reaction_ok
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (_hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hk : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (htailCong : c'.congestion = c2.congestion) (htailSend : c'.send = c2.send)
    (_htailFour : HasFourTuple c'.state)
    (_hfin : TcpLayerTopDataGeneralGoTakesText.KeptFinOk c c' sg arv.segment) (_hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (_hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        (decide (eceCut c sg)) := by
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := fun hi =>
    TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val hi.2.1) hcut
  intro q optUrg
  have hiu : c.send.iss.val < c.send.una.val :=
    TcpLayerTopDataArriveQuietResidual.advKept_iss_lt_una hRows hslot env hk hni
  exact adv_cut_reaction_ok_any optUrg hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hrst
    hsyn hack hnet hdst hsrc hrr hgo htailCong htailSend hiu hlift hadv htv hnf hno_ent hcut
    (lastAck_takesText_receive hmatch0 hk.takesText hrfin)

#print axioms est_adv_cut_reaction_ok

/-! ## The fields -/

/-- **`rowCubicSync` after an ESTABLISHED advancing ACK with an ECN-Echo cut**, outside fast
recovery and with no SACK entry, whose burst carries the cut's congestion record and
`cwndReduced`: the cut either ends the CUBIC epoch (`cubic_on_ece`) or, at one SMSS, keeps the
row's CUBIC state and cwnd (`est_adv_cut_congestion`); the log's `W_est` bound does not drop
(the record keeps cwnd, `cubicCaBounds_snoc_congestion_ge`; `cwndReduced` is no receive,
record or timeout). -/
theorem est_adv_cut_cubic_sync {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (_reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (_last : cs (slotRecordId at_ c) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (state : c.state = .Established ∨ c.state = .FinWait1) (_issued : c.send.iss.val < c.send.una.val)
    (establishedOld : established inc.agreed inc.proto = true)
    (establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true)
    (go : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advances : c.send.una.val < ack.val) (_within : ack.val ≤ c.send.max.val)
    (noEntry : ¬ advEntered c c2 ack) (nonFast : c.congestion.recovery ≠ .Fast)
    (cut : eceCut c sg)
    (congestion : c'.congestion = c2.congestion) (cc : c'.cc = c2.cc)
    (algorithm : c'.settings.algorithm = c.settings.algorithm)
    (iss : c'.send.iss = c.send.iss) (una : c'.send.una = ack)
    (_unaRx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val) :
    rowCubicSync c' (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++
      [.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
        .wire (.cwndReduced x.t)]))) := by
  have four : HasFourTuple c.state := by rcases state with h0 | h0 <;> rw [h0] <;> trivial
  have live : c.state ≠ .TimeWait := by rcases state with h0 | h0 <;> rw [h0] <;> exact nofun
  obtain ⟨-, -, -, -, quiet2, kept⟩ :=
    est_adv_cut_congestion env go lifted advances nonFast noEntry cut
  cases active : c'.cc.cubic.epoch_active with
  | false => exact TcpLayerTopCubicSync.rowCubicSync_of_epoch_false active
  | true =>
  have active2 : c2.cc.cubic.epoch_active = true := by rw [← cc]; exact active
  obtain ⟨sameCubic, sameWindow⟩ :=
    kept (fun a => (matched.cubic_sync four live a).2.1) active2
  obtain ⟨⟨old, oldRecord, oldWindow, -, -⟩, -⟩ := matched.cong_sync four establishedOld
  let head : List (Entry Msg) := headEs x.t optRtt optUrg
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have quietHead (e : Entry Msg) (member : e ∈ head) :
      (∀ y n, e ≠ .received y n) ∧ (∀ k cv, e ≠ .congestion k cv) ∧
      (∀ k, e ≠ .timerExpired k) ∧ (∀ k cv, e ≠ .idleRestart k cv) := by
    obtain ⟨kind, noRecord⟩ :=
      TcpLayerTopDataGeneralGoAdvCong.headEs_quiet3 x.t optRtt optUrg e member
    rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨(fun _ _ => nofun), noRecord, (fun _ => nofun), (fun _ _ => nofun)⟩
    · exact ⟨(fun _ _ => nofun), noRecord, (fun _ => nofun), (fun _ _ => nofun)⟩
    · exact (noRecord _ _ rfl).elim
  have beforeRecord : congestionNow (entries inc.log ++ Entry.received x m :: head) = some old := by
    rw [show entries inc.log ++ Entry.received x m :: head =
        (entries inc.log ++ [Entry.received x m]) ++ head by simp,
      TcpLayerTopDataGeneralGoAdvCong.congestionNow_append_noCong _ head
        (fun e member => (quietHead e member).2.1) (fun e member => (quietHead e member).2.2.2),
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
    exact oldRecord
  let inc' := procInc inc (Entry.received x m :: (head ++
      [.congestion x.t cv, .wire (.cwndReduced x.t)]))
  have log : entries inc'.log =
      ((entries inc.log ++ Entry.received x m :: head) ++ [.congestion x.t cv]) ++
        [.wire (.cwndReduced x.t)] := by
    rw [show inc' = procInc inc (Entry.received x m :: (head ++
        [.congestion x.t cv, .wire (.cwndReduced x.t)])) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    simp [List.append_assoc]
  have establishedNew : established inc'.agreed inc'.proto = true := by
    change established inc.agreed (proj (entries inc'.log)) = true
    rw [log, show ((entries inc.log ++ Entry.received x m :: head) ++ [.congestion x.t cv]) ++
        [.wire (.cwndReduced x.t)] =
        (entries inc.log ++ [Entry.received x m]) ++
          (head ++ [.congestion x.t cv, .wire (.cwndReduced x.t)]) by simp]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react
    · intro e member
      rcases List.mem_append.mp member with headMember | tailMember
      · simp only [head, headEs, List.mem_append] at headMember
        rcases headMember with sample | urgent
        · cases optRtt with
          | none => simp [optEntry] at sample
          | some rtt => exact Or.inl ⟨x.t, rtt, List.mem_singleton.mp sample⟩
        · exact TcpLayerTopDataGeneralGo.reactEntry_optUrgent optUrg x.t e urgent
      · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at tailMember
        rcases tailMember with eq | eq
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, eq⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, eq⟩)))
    · rw [TcpProtoSpec.SendStream.proj_append]
      exact establishedRx
  have keepCwnd : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val :=
    Nat.le_of_eq (congrArg UScalar.val
      (sameWindow.symm.trans (congrArg (fun g => g.cwnd) congestion).symm))
  have grows : old.cwnd ≤ cv.cwnd := by
    show old.cwnd ≤ c'.congestion.cwnd.val
    rw [oldWindow]; exact keepCwnd
  have bounds : (cubicCaBounds inc.agreed (entries inc.log)).2 ≤
      (cubicCaBounds inc'.agreed (entries inc'.log)).2 := by
    show (cubicCaBounds inc.agreed (entries inc.log)).2 ≤
      (cubicCaBounds inc.agreed (entries inc'.log)).2
    rw [log, TcpLayerTopCubicSync.cubicCaBounds_append_quiet _ _ [.wire (.cwndReduced x.t)]
        (fun e member => by
          rw [List.mem_singleton] at member
          subst member
          exact ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun⟩),
      TcpLayerTopCubicSync.cubicCaBounds_snoc_congestion_ge _ _ x.t cv old beforeRecord grows,
      show entries inc.log ++ Entry.received x m :: head =
        (entries inc.log ++ [Entry.received x m]) ++ head by simp,
      TcpLayerTopCubicSync.cubicCaBounds_append_quiet _ _ head
        (fun e member => ⟨(quietHead e member).1, (quietHead e member).2.1,
          (quietHead e member).2.2.1⟩)]
    exact TcpLayerTopCubicSync.cubicCaBounds_snoc_received_mono _ _ _ _
  change rowCubicSync c' inc'
  exact TcpLayerTopCubicSync.rowCubicSync_keep (row := c) (inc' := inc') matched.cubic_sync
    (by rw [cc, sameCubic]) (fun _ => four) (fun _ => live)
    (fun _ _ => ⟨establishedNew, algorithm, by rw [congestion]; exact quiet2, iss,
      by rw [una]; exact advances.le, keepCwnd, bounds⟩)

#print axioms est_adv_cut_cubic_sync

/-! ## `ProcOut` -/

/-- **`ProcOut` + `ContainsEstimate` of an advancing ACK with an ECN-Echo cut on a row the ACK
keeps in its state** (`AdvKept`: ESTABLISHED, or FIN-WAIT-1 leaving our FIN unacknowledged),
outside fast recovery and with no SACK entry (`est_adv_procOut_no_cut` with the cut's burst: the
congestion record then `cwndReduced`). `cong_sync` from `est_adv_cong_sync_any` and
`cong_sync_snoc_cwndReduced`, `ecn_sync` from `adv_ecn_sync_slice_any`, `cubic_sync` from
`est_adv_cut_cubic_sync`; the rest as without a cut. -/
theorem est_adv_procOut_cut {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hno_ent : ¬ advEntered c c2 ack)
    (hcut : eceCut c sg) (hnf : c.congestion.recovery ≠ .Fast)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        true) :
    ∃ (c5 c6 : conn.Conn Bf Rn),
      let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
      let cv : CongestionVars :=
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      let es := burstEs x.t optRtt optUrg (some cv) true
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true []
      let inc' := procInc inc (Entry.received x m :: es)
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' optUrg ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := fun hi =>
    TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val hi.2.1) hcut
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hest.textIss_of hni
  have hft : HasFourTuple c.state := hest.takesText.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hun_nx := (hwf.connected hft).una_le_next
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val :=
    TcpLayerTopDataArriveQuietResidual.advKept_iss_lt_una hRows hslot env hest hni
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by rcases hest.1 with h0 | h0 <;> simp [IsOpenDataState, h0])) hcs_nm hmatch0 hrec hnet hsyn
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have hnfr := no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened
  have hhold := est_adv_rto_hold hRows hNB hslot hmatch0 env hseg hrst hsyn hack hgo hrun
    hest hrfin hgeometry hfin hverd hbytes hiu hlift hadv ⟨hlo, hhi⟩
  have hkarn := est_adv_karn_covered env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hlift hadv hhi
  obtain ⟨c5, c6, _, _, hearly, -, hstep_adv⟩ :=
    TcpLayerTopDataGeneralGoAdvReact.goStep_adv (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
      hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hlift hadv hce_back hnet m
      hlocal hret samp (fun q sample hs => hsamp bts (ce && ecnOn c) q sample hs)
      (fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩)
      ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt (some cv) true hreact []
      (hnfr [] c.now.val).1 (fun _ _ => (hnfr _ 0).2.2) hhold hkarn (w_rtt_native_of hadv htv)
      (hnfr [] 0).2.1 hrb.w_rtt_contained hclk hnow' hrec.2.1.shift_off (fun _ _ h => nomatch h)
  refine ⟨c5, c6, ?_⟩
  obtain ⟨_, hfinish0⟩ := hstep_adv
  have hfinish := fun hf => hfinish0 hf (fun hia' => absurd hia' hni)
  let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
        (keptPeerFin c6).toList
  let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
  let es := burstEs x.t optRtt optUrg (some cv) true
  have hes_eq : burstEs x.t optRtt optUrg (some cv) true ++ ([] : List (Entry Msg)) =
      headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)] := by
    simp [burstEs, headEs, optEntry, optCwnd, List.append_assoc]
  have hreact_es : ∀ e ∈ headEs x.t optRtt optUrg ++
      [Entry.congestion (Message := Msg) x.t cv, Entry.wire (.cwndReduced x.t)],
      ReactEntry e := by
    intro e he
    simp only [headEs, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl | rfl
    · cases hr : optRtt with
      | none => simp only [hr, optEntry] at he; cases he
      | some r =>
        simp only [hr, optEntry, List.mem_singleton] at he
        exact Or.inl ⟨x.t, r, he⟩
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        exact Or.inr (Or.inl ⟨x.t, n, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x.t, cv, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x.t, rfl⟩)))
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest.takesText)
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest.takesText hgo).takesText hest.takesText).hasFourTuple
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept
      hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env hest hgo hlift hadv view
  have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg.stamps ack c'.rtt env.rtt_valid := by
    rw [t_rtt]; exact (observation hiu).2
  simp only [ackView, Prod.mk.injEq] at view
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, _, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have iss2 : c2.send.iss = c.send.iss := (hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = ack := by
    rw [(hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.2.1]; simp [hadv]
  have max2 : c2.send.max = c.send.max := (hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [view.2.1]; exact una2
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hsnd1 := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
    (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 hest.takesText hiu hshift hseg hsyn hack
    rfl rfl hgo view.2.1 hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h1 := hsnd1.2.2.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una,
        view.2.1, iss2] at h1
      exact h1.trans (decide_eq_true (hiu.trans hadv))
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x
      hsyn
    unfold established; rw [hpeer, env.peer_syn, hsa']; rfl
  let suffix : List (Entry Msg) := optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
    [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]
  have hsuf_react : ∀ e ∈ suffix, ReactEntry e := by
    intro e he
    apply hreact_es e
    simp only [headEs, suffix, List.append_assoc] at he ⊢
    exact List.mem_append_right _ he
  have hsuf_nortt : ∀ e ∈ suffix, e.isRtt = false := by
    intro e he
    simp only [suffix, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · rfl
    · rfl
  have hrto_est := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
    (l' := l) (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (es2 := suffix)
    hmatch0 hft hestL hestAfter hsuf_react hsuf_nortt observed htv (w_rtt_native_of hadv htv tv htv)
    (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv] ++ optCwnd (decide (eceCut c sg)) x.t))).rto ≤
        (c'.rtt.rto.val : Rat) := by
    have h0 := (hrto_est.1 hft').1
    have hsp : optEntry optRtt (Entry.rtt x.t) ++ suffix =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++
          optCwnd (decide (eceCut c sg)) x.t := by
      rw [decide_eq_true hcut]
      simp [headEs, suffix, optCwnd, List.append_assoc]
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries, hsp] at h0
    exact h0
  obtain ⟨hst', hset_reads, htw_clear, hAlgorithm⟩ :=
    TcpLayerTopDataGeneralGoAdvTailFields.adv_tail_fields (l' := l ++ procEv (slotRecordId at_ c)
      inc.pair x m :: advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (nm' := slotRecordId at_ c') (x := x) (m := m)
      (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)])
      (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg
      hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hreact_es
  have hcong0 := (est_adv_cong_sync_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
    (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg) (reduced := true)
    hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin
    hverd hbytes rfl hlift hadv huna'
    (fun hent => absurd hent hno_ent)).1 hno_ent
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) := by
    rw [show (Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]) : List (Entry Msg)) =
        (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])) ++
          [Entry.wire (.cwndReduced x.t)] by simp]
    exact TcpLayerTopCloseArrivePeerFinResidual.cong_sync_snoc_cwndReduced hcong0
  have hmay : eceCut c sg → ecnMayMark inc.proto = true := fun hc =>
    TcpLayerTopEceCutReaction.eceCut_mayMark hrec.2.1 hft (by rcases hest.1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
      (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv
        (by rcases hest.1 with h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1))
      rfl hc
  have hecn0 := TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_sync_slice_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
    (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg)
    (cv := cv) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu rfl rfl rfl hlift hadv
    huna' hrb.ecn_off_quiet hmay hrto' hno_ent rfl
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) := by
    rw [show (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)] : List (Entry Msg)) =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++
          optCwnd (decide (eceCut c sg)) x.t by
      rw [decide_eq_true hcut]; simp [optCwnd]]
    exact hecn0
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
    (nm' := slotRecordId at_ c') (x := x) (m := m)
    (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)])
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hun_nx
      (hrec.2.1.synack_head hft (by intro h0; rcases hest.1 with h1 | h1 <;> rw [h1] at h0 <;> cases h0))
      (by have := env.iss_le_una; omega) rfl rfl rfl
    hreact_es
  have halive := est_proc_alive_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
    (x := x) (m := m) (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)])
    hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry
    hfin hverd hbytes rfl rfl rfl hreact_es
  have hkept := TcpLayerTopDataGeneralGoProcFields.adv_kept_fin_backed hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hefin := TcpLayerTopDataGeneralGoProcFields.adv_early_fin_below_edge hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hrfin hgeometry history hfin hverd hce_back hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hco : Fld.crossing_offers.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) := by
    intro _ he
    have hestP : established inc.agreed
        (inc.proto ++ [.received x] ++
          proj (headEs x.t optRtt optUrg ++
            [Entry.congestion (Message := Msg) x.t cv, Entry.wire (.cwndReduced x.t)])) =
        established inc.agreed (inc.proto ++ [.received x]) := by
      unfold established
      have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact_es
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
    rw [show (procInc inc _).agreed = inc.agreed from rfl,
      TcpLayerTopDataGeneralGoAckObs.proto_procInc, hestP, hestAfter] at he
    cases he
  have hkept' : Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) :=
    hkept _ _ _
  have hefin' : Fld.early_fin_below_edge.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) :=
    hefin _ _ _
  have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) true [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)]))) :=
    est_adv_cut_cubic_sync hR hcs_nm hmatch0 env hest.1 hiu hestL hestAfter hgo hlift hadv hhi hno_ent hnf hcut
      view.2.2.2.2.1 view.2.2.2.2.2.1 hAlgorithm (by rw [view.2.1, iss2]) hc'una huna'
  have hres := hfinish (fun f => by
    rw [hes_eq]
    have hc'c2 : c'.congestion = c2.congestion := view.2.2.2.2.1
    obtain ⟨bm, bcw, bss⟩ := est_adv_cut_bound env hgo hlift hadv hnf hno_ent hcut
    rw [← hc'c2] at bm bcw bss
    have hne : c.state ≠ .TimeWait := fun h0 => by
      rcases hest.1 with e | e <;> rw [e] at h0 <;> cases h0
    have hiss : c.send.iss.val < c.send.una.val :=
      Nat.lt_of_le_of_ne env.iss_le_una
        (fun e => TcpLayerTopDataGeneralGoSameAckFields.eceCut_una_ne_iss hcut e.symm)
    have hburst : burstEs x.t optRtt optUrg (some cv) true =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv, Entry.wire (.cwndReduced x.t)] := by
      rw [← hes_eq, List.append_nil]
    have hsc0 := TcpLayerTopStreamClosedRx.sc_rx_burst (emit := true) (x := x) (m := m) (t := x.t)
      (optRtt := optRtt) (optUrg := optUrg) (cv := cv) hmatch0 hft hne
      (TcpLayerTopStreamClosedRxCut.rxClosed_cut_of_cong hmatch0 hft hestL hiss env.una_le_max
        env.flight_le (burstEs x.t optRtt optUrg (some cv) true)
        (k := (headEs x.t optRtt optUrg).length) (t := x.t) (cv := cv)
        (by rw [hburst, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
        (by show c'.congestion.mss.val = _; rw [bm]) bcw bss
        ⟨(headEs x.t optRtt optUrg).length + 1, x.t, by
          rw [hburst, List.getElem?_append_right (Nat.le_succ _),
            show (headEs x.t optRtt optUrg).length + 1 - (headEs x.t optRtt optUrg).length = 1 by omega]
          rfl⟩)
      (Or.inl rfl)
    rw [hburst] at hsc0
    exact adv_open_fields (hsc := by
        show StreamClosed (network inc.pair) inc.agreed (entries (procInc inc _).log)
        rw [procInc_entries]
        exact hsc0)
      (haor := TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc _ _ _ _ hreact_es) (hsato := by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 : c'.send.iss.val = c.send.iss.val := by rw [view.2.1, iss2]
        have h4 := congrArg UScalar.val hc'una
        omega) hcong hecn howed halive htw_clear hset_reads hco hkept'
      (by
        rcases (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          hest.takesText hgo).takesText hest.takesText with e | e | e <;>
          simp [Fld.holds, hst', e]) hcubic hefin' f)
  dsimp only at hres ⊢
  rw [List.append_nil] at hres
  exact hres


#print axioms est_adv_procOut_cut

/-- **The advancing-ACK ECN-Echo cut arm of `other_go`** (`EstAdvCutSlice`: ESTABLISHED, or FIN-WAIT-1
leaving our FIN unacknowledged, accepted or of the zero-window allowance): in fast
recovery an ECN-Echo is no cut (`not_eceCut_of_fast`), so the row is outside it; the reaction is
`est_adv_cut_reaction_ok`, then `est_adv_procOut_cut`. -/
theorem otherGoEstAdvCutStep_holds : OtherGoEstAdvCutStep := by
  intro M Bf Rn Rw Ow Ls mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hk, _, hverdCase, hadv, hno_ent, hcut⟩ := hcase
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := fun hi =>
    TcpLayerTopDataGeneralGoSameAckFields.not_eceCut_of_una_iss (congrArg UScalar.val hi.2.1) hcut
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hk.textIss_of hni
  have ht : TcpLayerTopDataGeneralGoTakesText.TakesText c.state := hk.takesText
  have hft : HasFourTuple c.state := ht.hasFourTuple
  have hrfin : c.recv.fin = false := TcpLayerTopDataGeneralGoTakesText.takesText_recv_fin hRows hslot
    hmatch0 hrec.2.1.recv_fin_state ht
  have hnf : c.congestion.recovery ≠ .Fast := fun hfast =>
    TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.2.1 hft hfast hcut
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  -- The run, CE mark and verdict: accepted, or the zero-window allowance with the run at
  -- `ce = false` (`TcpLayerTopDataArriveQuietResidual.run_ce_false`).
  obtain ⟨ce0, hrun0, hce0, hceB0, hverd, geom⟩ := TcpLayerTopDataArriveQuietResidual.run_of_verdict_case
    env hseg hrst hsyn hack hce hce_back hact hgo hrun hverdCase
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  obtain ⟨tailCong, tailSend, tailFour⟩ := tail_ack_keep_of_geometry hRows hslot hmatch0 env
    hseg hrst hsyn hack hgo hrun0 hk hrfin geom (hfin.untaken) hverd hbytes
  have hreact := est_adv_cut_reaction_ok (bts := bts) (m := m) (tv := tv) hrel hR hRows hslot
    hcs_nm hmatch0 hrec env hnow hseg hrst hsyn hack hnet hdst hsrc hrr hgo hrun0 hk hrfin
    tailCong tailSend tailFour (TcpLayerTopDataGeneralGoTakesText.KeptFinOk.of_untaken hfin.untaken)
    hverd hbytes hlift hadv htv hnf hno_ent hcut
  rw [decide_eq_true hcut] at hreact
  subst hbts
  obtain ⟨c5, c6, hout, _⟩ := est_adv_procOut_cut (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg rfl hrep hdisc
    hce0 hceB0 hnet hloc hdst hsrc hret_imp hingress hrst hsyn hack (hfin.untaken) hk hrfin
    geom (fun _ => het0.2.2.2.2.1) hverd hgo hrun0 hlift hadv htv hno_ent hcut hnf hs_le hc_le
    hreact
  exact ⟨ce0 && ecnOn c, _, _, _, _, _, hout⟩

#print axioms otherGoEstAdvCutStep_holds

/-! ## A quiet ACK (SEG.ACK at most SND.UNA) with an ECN-Echo cut -/

open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard) in
/-- **A quiet ACK that is not the native third duplicate ACK starts no fast recovery in the
log** (RFC 5681 section 3.2, RFC 6582 section 3.2): `entersFastRecovery` needs a duplicate ACK
(so SEG.ACK = SND.UNA, `isDuplicateAck_open`), two earlier duplicates and no NewReno recovery
end; the row then counts two duplicates (`cong_sync`), lies past `recover + 1`
(`RowRecovery.newrenoNone`) and outside fast recovery, and the duplicate is duplicate-shaped
(`same_ack_dup_iff`): the native guard of the third duplicate ACK holds, against `hquietc`. -/
theorem not_entersFastRecovery_of_quiet
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {sg : arrive.Seg}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hrecov : TcpLayerTopRowRecovery.RowRecovery c inc)
    (hft : HasFourTuple c.state) (hiu : c.send.iss.val < c.send.una.val)
    (hestL : established inc.agreed inc.proto = true)
    (hseg : SegRel sg x.seg) (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true) (hsyn : x.seg.header.flags.syn = false)
    (hquietc : x.seg.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧ DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hnf : c.congestion.recovery ≠ .Fast) :
    entersFastRecovery inc.agreed (entries inc.log) x = false := by
  cases henter : entersFastRecovery inc.agreed (entries inc.log) x with
  | false => rfl
  | true =>
    exfalso
    have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
      rw [(hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)).1]; rfl
    unfold entersFastRecovery at henter
    simp only [Bool.and_eq_true, decide_eq_true_eq] at henter
    obtain ⟨⟨⟨hdup, hcnt⟩, hep⟩, hnr⟩ := henter
    change isDuplicateAck inc.agreed inc.proto x = true at hdup
    have hdup' := hdup
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss
      (by unfold established at hestL; exact ((Bool.and_eq_true _ _).mp hestL).2) hsyn
      (TcpLayerTopDataProcSnd.isDuplicateAck_noFin hdup)]
      at hdup'
    simp only [Bool.and_eq_true, beq_iff_eq] at hdup'
    have hak : x.seg.header.ack = UInt32.ofNat c.send.una.val := hdup'.1.2.trans env.snd_una
    obtain ⟨htext, hnofin, hflight, hseen, hwin⟩ :=
      (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws) env
        hmatch0 hft hseg hiu hact hack hsyn hak).mp hdup
    obtain ⟨_, _, _, hge3, hcount_sync, _, _⟩ := hmatch0.cong_sync hft hestL
    have hlt3 : c.congestion.duplicate_acks.val < 3 := by
      by_contra hge
      have := hge3.mp (by omega)
      omega
    have htwo : c.congestion.duplicate_acks.val = 2 := (hcount_sync hlt3).trans hcnt
    have hcov := hrecov.newrenoNone hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
      (Option.isNone_iff_eq_none.mp hnr)
    exact hquietc hak ⟨htext, hflight, ⟨hseen, hwin, hnf, htwo,
      show c.congestion.recover.val < c.send.una.val - 1 by omega⟩, hnofin⟩

#print axioms not_entersFastRecovery_of_quiet


/-- **`ReactionStep` and the fast-retransmit latch of an ESTABLISHED quiet ACK with an ECN-Echo
cut** (SEG.ACK below SND.UNA, or at it and not the third duplicate ACK; recovery state kept):
for any receive tail that keeps the send and congestion state, the agreement and the
retransmission timer of the row `c2` the ACK check left and takes the tail's ECN steps. The cut
moves `reduced_until` (`same_ack_ecn_row_tail`, the guard fails), so the reaction is the
record the ACK check left and `cwndReduced` (`quietReaction_of_ru_ne`); its step is
`same_ack_record_step` with `cwndReduced` caused by the processed ECN-Echo in a window not yet
reduced (`eceCut_facts`), and no fast recovery starts (`not_entersFastRecovery_of_quiet`). -/
theorem quiet_cut_step_and_latch_tail
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hiu : c.send.iss.val < c.send.una.val) (hrfin : c.recv.fin = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion)
    (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = c.state)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcut : eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  intro rs
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hnf : c.congestion.recovery ≠ .Fast := fun hf =>
    TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.2.1 hft hf hcut
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hrb := open_go_records_bundle (now := c.now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm
    hmatch0 hrec hnet hsyn
  let x0 := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) [] none
  obtain ⟨-, -, -, -, -, -, hcutRow, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row_tail (x := x0) (bufLaw laws)
      (runsLaw laws) env hseg hgo hest hkf1 hnoadv vsend tagr tecn sameTimer est2
  obtain ⟨-, hdataEnd, -⟩ := hcutRow hcut
  have hru : c'.ecn.reduced_until ≠ c.ecn.reduced_until := by
    intro same
    apply hcut.2
    right; right
    rw [← same]; exact hdataEnd
  have hrs_eq : rs = Entry.congestion c.now.val
      ⟨c2.congestion.cwnd.val, c2.congestion.ssthresh.val, c2.congestion.mss.val⟩ ::
        optCwnd true c.now.val := by
    show quietReaction c c' c.now.val (decide (eceCut c sg)) = _
    rw [decide_eq_true hcut, TcpLayerTopEceCutReaction.quietReaction_of_ru_ne hru, vcong]
  obtain ⟨net', -, -, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  obtain ⟨hece, hmay, hred⟩ := TcpLayerTopEceCutReaction.eceCut_facts (seg := arv.segment)
    hmatch0 hrec.2.1 hft (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
    (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv
      (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0))
    rfl rfl rfl
    (TcpLayerTopReducedWindowCut.sentNew_le_of_trace (net := net') htr hmatch0 hft
      (Nat.lt_of_lt_of_le hiu env.una_le_max) env.una_le_max env.flight_le)
    hseg hcut
  have notEnter : ∀ q, entersFastRecovery inc.agreed (entries inc.log)
      (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) = false :=
    fun q => not_entersFastRecovery_of_quiet env hmatch0 hrec.1 hft hiu hestL hseg rfl hack hsyn
      hquietc hnf
  refine ⟨fun q optUrg => ?_, fun q _ hfr => ?_⟩
  · rw [hrs_eq]
    have hsmssCap : c.congestion.mss.val ≤
        smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
          (entries inc.log ++
            [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
              (ce && ecnOn c) q none) m]) := by
      simpa [headEs, optEntry] using hrb.smss_cap hestL hrr (ce && ecnOn c) none none none q
    refine TcpLayerTopDataGeneralGoReactCong.same_ack_record_step config.receive_bytes key net
      (optUrg := optUrg) (reduced := true)
      (bufLaw laws) (runsLaw laws) env hmatch0 hiu hgo hseg rfl hack hsyn
      hnoadv (fun h hf ⟨a, b, g⟩ =>
        hquietc h ⟨a, b, g, TcpLayerTopDataGeneralGoReact.fin_bne_false hseg hf⟩) hrecKept htime
      (fun _ henter => by rw [notEnter q] at henter; cases henter)
      (fun _ => ?_) hsmssCap
    set xq := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none with hxq
    obtain ⟨h1, h2, h3, h4⟩ := TcpLayerTopEceCutReaction.canReduce_of_row
      (x := xq)
      hmatch0 rfl (fun h => by
        rw [lastAck_takesText_receive hmatch0 hest hrfin] at h
        cases h)
    have hproj : proj (entries inc.log ++ Entry.received xq m ::
          optEntry optUrg (fun n => Entry.report xq.t (.urgent n))) =
        inc.proto ++ [Event.received xq] := by
      rw [show entries inc.log ++ Entry.received xq m ::
            optEntry optUrg (fun n => Entry.report xq.t (.urgent n)) =
          (entries inc.log ++ [Entry.received xq m]) ++
            optEntry optUrg (fun n => Entry.report xq.t (.urgent n)) by simp,
        (TcpLayerTopDataGeneralGo.urgent_report_loss_prefix inc.agreed _ xq.t optUrg).1,
        TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]
      rfl
    dsimp only
    rw [hproj]
    refine ⟨h1, h2, h3, h4, Or.inr ⟨inc.proto, xq, rfl, rfl⟩, (entries inc.log).length, by simp, ?_,
      Or.inr (Or.inr (Or.inr ⟨xq, m, ?_, rfl, hece, ?_, ?_⟩))⟩
    · intro k hk hk2 t' heq
      obtain ⟨d, rfl⟩ : ∃ d, k = (entries inc.log).length + 1 + d :=
        ⟨k - (entries inc.log).length - 1, by omega⟩
      rw [show ∀ (a : Entry Msg) (o r : List (Entry Msg)),
          entries inc.log ++ a :: o ++ r = entries inc.log ++ a :: (o ++ r) from
            fun a o r => by simp,
        List.getElem?_append_right (by omega),
        show (entries inc.log).length + 1 + d - (entries inc.log).length = d + 1 by omega,
        List.getElem?_cons_succ] at heq
      have hmem2 := List.mem_of_getElem? heq
      cases optUrg <;> simp [optEntry] at hmem2
    · rw [show ∀ (a : Entry Msg) (o r : List (Entry Msg)),
          entries inc.log ++ a :: o ++ r = entries inc.log ++ a :: (o ++ r) from
            fun a o r => by simp,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    · rw [List.take_append_of_le_length (by simp), TcpLayerTopDataProcTail.take_append_head_react]
      exact hmay
    · rw [List.take_append_of_le_length (by simp), TcpLayerTopDataProcTail.take_append_head_react]
      exact hred
  · exfalso
    unfold fastRetransmitRecord at hfr
    rw [show entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) m] =
        entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) m ::
            [] from rfl,
      TcpLayerTopDataProcTail.lastTrigger_append_head_react _ _ [] rfl (fun _ he => nomatch he)] at hfr
    dsimp only at hfr
    rw [TcpLayerTopDataProcTail.take_append_head_react, notEnter q] at hfr
    cases hfr

#print axioms quiet_cut_step_and_latch_tail

/-- `quiet_cut_step_and_latch_tail` on an ESTABLISHED row (ISS < SND.UNA from
`RowsInv.syn_una_iss_sync`, no received FIN). -/
theorem est_quiet_cut_step_and_latch_tail
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : c.state = .Established)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion)
    (tagr : c'.agreed = c2.agreed)
    (tecn : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg ce)
    (sameTimer : c'.timers.retransmit = c2.timers.retransmit) (est2 : c2.state = c.state)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcut : eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiu : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  exact quiet_cut_step_and_latch_tail (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm hmatch0
    hrec env hnow hseg hnet hrr (Or.inl hest)
    (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hiu
    (hRows.est_recv_fin at_ c hslot hest) hsyn hack hnoadv hgo vsend vcong tagr tecn sameTimer
    est2 hquietc hrecKept hcut

#print axioms est_quiet_cut_step_and_latch_tail

/-- **`ReactionStep` and the fast-retransmit latch of an ESTABLISHED quiet ACK with an ECN-Echo
cut** (SEG.ACK below SND.UNA, or at it and not the third duplicate ACK; recovery state kept):
`quiet_cut_step_and_latch_tail` with the receive tail's facts
(`go_slice_ack_view_with_retransmit`, `go_slice_ecn_tail`). -/
theorem est_quiet_cut_step_and_latch
    {s : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hseg : SegRel sg arv.segment)
    (hnet : network inc.pair = some net)
    (hrr : arv.returnRoute = none)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg)
    (hiu : c.send.iss.val < c.send.una.val) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hcut : eceCut c sg) :
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    (∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) ∧
    (∀ q, rs ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++
        [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)
          m]) = true →
      c.congestion.recovery = .Fast) := by
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  obtain ⟨view, -, -, sameTimer, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
      timerWf.early_runs recvRoom recvLe (by omega)
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -⟩ := view
  obtain ⟨tagr, tecn, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨pos, posLift, posUnadv, -⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
  have est2' : c2.state = c.state :=
    (TcpLayerTopDataGeneralGoTakesText.ack_go_state (bufLaw laws) (runsLaw laws) env hest hgo
      posLift).trans (hkf1.state_same posLift (Nat.not_lt.mpr posUnadv))
  exact quiet_cut_step_and_latch_tail (m := m) (bytes := bytes) hrel hR hRows hslot hcs_nm
    hmatch0 hrec env hnow hseg hnet hrr hest hkf1 hiu hrfin hsyn hack hnoadv hgo vsend vcong tagr tecn
    sameTimer est2' hquietc hrecKept hcut

#print axioms est_quiet_cut_step_and_latch

/-- **`ProcOut` + `ContainsEstimate` of an ESTABLISHED quiet ACK with an ECN-Echo cut**
(`est_same_ack_quiet_no_eceCut_procOut` with the cut): the reaction and the latch from
`est_quiet_cut_step_and_latch`, `retrans_timer_ge_lastSend` from `same_ack_retransmit` (the cut
may arm the retransmission timer at one SMSS), `ecn_sync` with the cut's `ecnMayMark`. With or
without URG; `hretrans` as without a cut. -/
theorem est_quiet_cut_procOut {s s' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net (tcpOcts bytes.val) (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hquietc : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hsentKept : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2)
    (hcut : eceCut c sg)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hretrans : ∀ u : Option Nat,
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none
      let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
      c.send.una.val < c.send.max.val →
        Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
            ((match u with
              | none => []
              | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
              rs.map (reactCall (slotRecordId at_ c))))
          (slotRecordId at_ c') c'
          (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))))
    (hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := by assumption) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    ∃ u : Option Nat, (arv.segment.header.flags.urg = false → u = none) ∧
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m
        ((match u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c)))
        (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs)))
        u ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto
          (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).agreed
          (entries (procInc inc (Entry.received x m ::
            (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).log)).estimate := by
  intro x rs
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, sameSettings, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
      hfin hverd hnoadv hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have t_est := t_est' hkiss
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by rcases hest with e | e | e <;> simp [IsOpenDataState, e])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    by_cases hE : c.state = .Established
    · rcases states same with h0 | h0 | h0 | h0 <;> rw [hE] at h0 <;> cases h0
    · have hlt := hkiss hE
      rw [same] at hlt
      exact Nat.lt_irrefl _ hlt
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes sameUna
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer
      (same_ack_rtimer_armed_of_finite hrel hR hcs_nm hmatch0 env hnow hest oldSynAcked)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  obtain ⟨hstep, hlatch⟩ := est_quiet_cut_step_and_latch (m := m)
    hrel hR hRows hslot hcs_nm hmatch0 hrec env hnow hseg hnet hrr_none hest hkf1 oldSynAcked hrfin hgeometry hverd
    hrst hsyn hack hfin hnoadv hgo hrun hbytes hquietc hrecKept hcut
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := t_est
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
    (hsettle := fun _ cleared act => by
      have hka := TcpLayerTopDataGeneralGoReact.same_ack_karn_active_quiet (bufLaw laws)
        (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv (fun h _ => hquietc h)
      rw [hka, act] at cleared
      cases cleared) (contained := hrec.1.rto_est_sync) (x := x) (rs := rs)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce hce_back
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin hest hkf1 hrfin hgeometry
    history hverd hnoadv hgo
    hrun hrb.old_deadlines (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
    (quietReaction_time c c' c.now.val (decide (eceCut c sg))) hstep rfl hclk hnow'
    (fun u _ => by
      -- the open fields for the log with the optional urgent report `u`
      generalize hesdef : optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs = es
      generalize hrestdef : ((match (generalizing := false) u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c))) = rest
      have hesQ : ∀ e ∈ es, QuietEntry e := by
        rw [← hesdef]
        exact urgent_quiet_entries x.t u rs (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
      have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
        (procInc inc [Entry.received x m]) rest es hesQ
      have hsplit : procInc inc (Entry.received x m :: es) =
          TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (es.map Ev.entry) :=
        procInc_cons_split inc _ _
      have hl1 : l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest =
          (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++ rest := by simp
      have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .retrans_timer_ge_lastSend (by decide)
          (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
          hrtimer1
      have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_allowance_sync (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl <;> decide))
          hallow1
      have haor : Fld.ack_owed_read.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [hsplit, hl1]
        exact react_frame .ack_owed_read (by decide)
          (fun o ho => hkept o (by
            simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
            rcases ho with rfl | rfl | rfl <;> decide))
          (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
      have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes oldSynAcked rfl hnoadv hquietc
          hrecKept hsentKept (decide (eceCut c sg)) (fun hne => hlatch _ hne)
      have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv (fun h _ => hquietc h) ⟨sameUna, sameMax⟩
          (by rw [t_agr])
          (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
      have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        rw [← hesdef]
        exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet (hsfin := hrec.2.1.fin_past_iss (TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest)) (u := u) (bufLaw laws)
          (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg
          hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv oldSynAcked rfl rfl rfl hestL1
          hrb.ecn_off_quiet (fun ack h => hquietc ack ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩) (fun hc => TcpLayerTopEceCutReaction.eceCut_mayMark hrec.2.1 hft
            (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0)
            (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv
              (by rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0))
            rfl hc)
          hrecKept (hrec.2.1.cwnd_le_largest hft).1
      have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws)
          env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
          hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv rfl rfl rfl
          (fun e he => quietEntry_react (hesQ e he))
      have halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) :=
        est_proc_alive_sync (x := x) (m := m) (es := es) hR hRows hslot hcs_nm hmatch0
          hrec.2.1 env hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          rfl rfl rfl (fun e he => quietEntry_react (hesQ e he))
      have hretrans_full : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        by_cases hfl : c.send.una.val < c.send.max.val
        · rw [← hesdef, ← hrestdef]
          exact hretrans u hfl
        · exact same_ack_retrans_sync_of_no_flight sameUna sameMax hfl
      have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
                (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
          rw [← hesdef]
          obtain ⟨epochView, _, _, _, _, _, _⟩ :=
            go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
              timerWf.early_runs recvRoom recvLe (by omega)
              hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
          simp only [ackView, Prod.mk.injEq] at epochView
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_quiet (u := u)
            env hmatch0 (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) oldSynAcked hseg hnoadv hgo epochView.2.2.2.2.1
            epochView.2.2.2.2.2.1 sameSettings sameIss sameUna t_est
      have hsc : Fld.stream_closed.holds (bufLaw laws) (runsLaw laws)
          (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest)
          (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: es)) := by
        have hestL : established inc.agreed inc.proto = true := by
          unfold established
          rw [env.peer_syn, (hmatch0.snd_sync hft
            (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1, decide_eq_true oldSynAcked]
          rfl
        have hne : c.state ≠ .TimeWait := fun h0 => by
          rcases hest with e | e | e <;> rw [e] at h0 <;> cases h0
        obtain ⟨cutView, _, _, _, _, _, _⟩ :=
          go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
            timerWf.early_runs recvRoom recvLe (by omega)
            hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
        simp only [ackView, Prod.mk.injEq] at cutView
        have hc'c2 : c'.congestion = c2.congestion := cutView.2.2.2.2.1
        obtain ⟨pos, lifted, unadv, -⟩ :=
          TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
        obtain ⟨bm, bcw, bss⟩ := TcpLayerTopStreamClosedRxCut.same_ack_cut_cong (runsLaw laws)
          env.sacked (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong env.state hgo lifted
          unadv hcut
        rw [← hc'c2] at bm bcw bss
        -- the cut moves `reduced_until` past the old marker
        have hru : c'.ecn.reduced_until ≠ c.ecn.reduced_until := by
          obtain ⟨-, -, -, -, -, -, hcutE, -⟩ := same_ack_ecn_row (x := x) (bufLaw laws)
            (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega)
            hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes hnoadv
          have h1 := (hcutE hcut).2.1
          have hg := hcut.2
          unfold eceGuard at hg
          simp only [not_or, Nat.not_lt, Nat.not_le] at hg
          intro he
          rw [he] at h1
          omega
        have hrs : rs = [Entry.congestion c.now.val
            ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
            Entry.wire (.cwndReduced c.now.val)] := by
          show quietReaction c c' c.now.val (decide (eceCut c sg)) = _
          rw [decide_eq_true hcut, TcpLayerTopEceCutReaction.quietReaction_of_ru_ne hru]
          rfl
        show StreamClosed (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: es)).log)
        rw [procInc_entries, ← hesdef, hrs]
        exact TcpLayerTopStreamClosedRxCut.sc_rx_pair_cut hmatch0 hft hne hestL oldSynAcked
          env.una_le_max env.flight_le u bm bcw bss
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans_full hkarn hrtimer hcubic (by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 := congrArg UScalar.val sameUna
        have h3 := congrArg UScalar.val sameIss
        omega))
  exact ⟨u, hu, hout, hcont hrb.w_rtt_contained⟩


#print axioms est_quiet_cut_procOut

/-- **The ESTABLISHED quiet-ACK ECN-Echo cut arm of `other_go`** (`EstQuietCutSlice`): SEG.ACK
advances nothing and the native third-duplicate guard fails off SND.UNA
(`quiet_slice_noadv_guard`), then `est_quiet_cut_procOut`; `retrans_sync` from
`same_ack_retrans_sync_any`. -/
theorem otherGoEstQuietCutStep_holds : OtherGoEstQuietCutStep := by
  intro M Bf Rn Rw Ow Ls mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce ack hcase
    hrel hR hRows hNB hDue hslot hopen hcs_nm hmatch0 hrec env hnow hrecv hdec hsg hbts harv hrep
    hdisc hce hce_back hnet hloc hdst hsrc hrr hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun
    hlift hsack hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨hest, hverd, geom, whichAck0, hcut⟩ := hcase
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce := Or.inl hverd
  have hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true :=
    fun h _ => hce_back h
  have whichAck : ack.val < c.send.una.val ∨
      (arv.segment.header.ack = UInt32.ofNat c.send.una.val ∧
        ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
          TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)) :=
    whichAck0.imp id (fun h => ⟨h.1, h.2.1⟩)
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hnf : c.congestion.recovery ≠ .Fast := fun hf =>
    TcpLayerTopReducedWindowCut.not_eceCut_of_fast hrec.2.1 hft hf hcut
  have hrfin : c.recv.fin = false := hRows.est_recv_fin at_ c hslot hest
  obtain ⟨net0, -, -, het0⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (by rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨hseg, hbytes, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hnoadv, guard⟩ := quiet_slice_noadv_guard env hseg hlift (whichAck_weak whichAck)
  -- outside fast recovery the ACK check keeps the round's send count or the SACK blocks end it
  have hle_ack : ack.val ≤ c.send.una.val := by
    rcases whichAck with old | ⟨hak, _⟩
    · exact old.le
    · obtain ⟨_, run, _, exactAck⟩ :=
        TcpLayerTopDataGeneralGoReact.same_ack_lift (bufLaw laws) (runsLaw laws) env hseg hnoadv
      rw [hlift] at run
      rw [(TcpLayerArrive.ok_inj run).trans (exactAck.mp hak)]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨cg, c3, frame, -, -, h6, h7, -, -, hround, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim
      env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (Or.inl hest) hgo hlift hle_ack
  -- an ACK below SND.UNA takes no SACK entry: the recovery state is `handle_ece`'s, kept
  have hrecKept : c2.congestion.recovery = c.congestion.recovery := by
    rcases whichAck0 with old | ⟨_, _, kept⟩
    · have hne : ack ≠ c.send.una := fun e => by rw [e] at old; exact Nat.lt_irrefl _ old
      rcases h7 with ⟨h7a, -⟩ | ⟨_, e, -⟩
      · rw [h7a, (h6 (fun e => absurd e hne)).1]
        exact frame.2.2.1
      · exact absurd e hne
    · exact kept
  have hsentKept := hround hnf hrecKept
  have hs_le : s.clock.val ≤ s'.clock.val := by
    rw [hclk, hrel.clock_inv.clock_eq]
    exact TcpLayerTopDataKept.latest_le_clock l now
  have hc_le : c.now.val ≤ s'.clock.val := by rw [hnow, hclk]
  have hret_imp : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    rw [hrr]; intro h0; cases h0
  subst hbts
  obtain ⟨u, _, hout, _⟩ := est_quiet_cut_procOut (hkiss := hkiss) (s' := s')
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 hrec env hnow hrecv hdec hsg harv hdisc
    hce hce_back hnet hloc hdst hsrc hret_imp hrr hingress hrst hsyn hack (hfin.untaken) (Or.inl hest)
    (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin geom
    (fun _ => het0.2.2.2.2.1) hverd hnoadv hgo hrun guard hrecKept hsentKept hcut hs_le hc_le
    (fun u _ => same_ack_retrans_sync_any (hkiss := hkiss) hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin geom (hfin.untaken) hverd hbytes hnoadv rfl rfl rfl
      (fun e he => quietEntry_react (urgent_quiet_entries _ u _
        (quietReaction_quiet c c' c.now.val (decide (eceCut c sg))) e he)))
  exact ⟨ce && ecnOn c, _, none, _, _, u, hout⟩

#print axioms otherGoEstQuietCutStep_holds

end TcpLayerTopDataArriveOtherGoEceCut
