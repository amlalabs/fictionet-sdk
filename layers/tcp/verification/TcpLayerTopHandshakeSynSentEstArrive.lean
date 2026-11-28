import TcpLayerTopHandshakeSynSentCrossingArrive
import TcpLayerTopHandshakeSynSentEstBareRun
import TcpLayerTopHandshakeSynSentEstTen
import TcpLayerTopHandshakeSynSentEstOut
import TcpLayerTopHandshakeSynSentEstRecvRow
import TcpLayerTopHandshakeSynSentEstNoProc
import TcpLayerTopHandshakeSynSentEstPreLog
import TcpLayerTopHandshakeSynSentEstBurst
import TcpLayerTopTimersTickRfc
import TcpLayerTopHandshakeSynSentEstProcRow
import TcpLayerTopDataProcPos
import TcpLayerTopDataGeneralGoRttInputs
import TcpLayerTopDataGeneralGoReactInputs

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the bare arrival

RFC 9293 section 3.10.7.3, SYN-SENT: a `<SYN,ACK>` whose ACK is acceptable
(first check), without RST (second check), with SYN (fourth check) and no
URG, text or FIN, on a quiet SYN-SENT row whose SYN was sent, moves the row to
ESTABLISHED with no reply, and the record's log takes the processed arrival
and its reactions, read from then on under the `Agreed` the `<SYN,ACK>`
fixes.

* `synAck_bare_after`: the native run's row, with the facts the field lemmas
  read (`synAck_after_facts`, `synAck_offered_rowFacts`,
  `synAck_offered_facts`).
* `arrive_synSent_synAck_bare`: the `ArriveObl` of that arrival. Its front
  is `arrive_synSent_crossing`'s; then `take_general_synSent_synAck_bare`,
  `synAck_ten` and `synAck_bare_run_rowMatchesInc` give the new row's match,
  `synAck_trace`, `synAck_procRowOk` and `synAck_procOut` the row-level half, and
  `arrive_process_step_rel_of_out` the host step.

Named inputs, each a `Prop` over the step's context:

* `SynSentFactsOk`: the SYN-SENT row facts `TcpTopRel` does not carry
  (`SynSentFacts`: CLAUDE-tcp-rowsplus's `SynSentFresh` fields, `RowRecovery`,
  the RTT estimate's containment and the octets sent; and `RowSackCong`).
* `SynAckReactOk`: the RTT value of the burst (the native sample against the
  log's segments, RFC 6298 section 3, RFC 7323 section 4) and the burst's
  SMSS cap.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)
open TcpLayerTopHandshakeSynSentCrossingArrive (crossingRx)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstArrive

/-! ## The native row -/

section
variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- The row `arrive_syn_sent` leaves for a bare `<SYN,ACK>` with an acceptable
ACK, no RST and a nonzero send MSS: no reply, the row of
`SynAckRowFacts` with its receive side RCV.NXT = IRS + 1 = SEG.SEQ + 1 and
RCV.WND above it, the text queues and the early FIN marker as they were. -/
theorem synAck_bare_after {lwB : PoolProofs.Lawful bR bM} (lwE : PoolProofs.Lawful eR eM)
    {c after : conn.Conn Bf Rn}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack : U64} {rep : arrive.Reply}
    (hst : c.state = .SynSent) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (hearly0 : c.early.len = 0#usize) (hrfin0 : c.recv.fin = false)
    (far : c.incarnation.recv_cold.early_fin = seq.FAR)
    (hwf : RingWf lwB c.recv_buffer)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (good : ((ack <= c.send.iss) || (ack > c.send.max)) = false)
    (accepts : ((c.send.una < ack) && (ack <= c.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for bR bM eR eM { c with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (shiftOk : shift.val ≤ 14)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack seg bytes shift = ok (rep, after))
    (hbare : TcpLayerTopHandshakeSynSentEstText.Textual seg = false) :
    rep = .None ∧
    ∃ (irs nxt edge ours smss : U64) (cgN : congestion.Congestion)
      (rttN : fictionet_core.rtt.Tcp) (kact : Bool),
      SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cgN rttN kact after ∧
      after.incarnation.recv = { c.incarnation.recv with
        next := nxt, edge := edge, irs := irs, urgent := nxt } ∧
      after.early = c.early ∧ after.recv_buffer = c.recv_buffer ∧
      irs.val = seq.CYCLE.val + seg.seq.val ∧ nxt.val = irs.val + 1 ∧
      nxt.val ≤ edge.val ∧ edge.val ≤ nxt.val + 65535 * 2 ^ 14 ∧
      keptPeerFin after = none ∧ smss.val ≤ 1460 := by
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, -, markerKept, lower, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts bR bM eR eM lwB lwE c mss ws sack seg
      bytes shift ack ackSet lifted good accepts noRst synSet room shiftOk hrfin0 hearly0 far hwf
      hlt hfit hrun
  have hafter : after = offered := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [hbare] at stage
    exact stage
  subst hafter
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts bR bM eR eM c mss ws sack seg
      shift ack hst hmax1 good shiftOk hvalid hbnd lifted hheard hagree hmasked hack1 rfl hacked
      hoffered
  obtain ⟨-, edge, -, -, o_recv, -, -, -, -, -, -, o_mss, -, -, -, o_early, o_rbuf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts bR bM eR eM c mss ws sack seg shift ack
      shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  have hsmss : smss.val ≤ 1460 := by
    rw [hf.agreed, (TcpLayerTopHandshakeSynSentEstFields.synAckAgreed_fields _ _ _).1] at o_mss
    exact o_mss
  have hedge : after.incarnation.recv.edge = edge := by rw [o_recv]
  have hkf : keptPeerFin after = none := by
    have hef : after.recv_cold.early_fin.val = 18446744073709551615 := by
      show after.incarnation.recv_cold.early_fin.val = _
      rw [markerKept, far]; unfold seq.FAR; rfl
    have hed : after.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := upper
    have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
    unfold keptPeerFin
    split
    · rename_i hc
      exfalso
      obtain ⟨-, -, h3⟩ := hc
      omega
    · rfl
  refine ⟨rfl, irs, nxt, edge, ours, smss, cgN, rttN, kact, hf, o_recv, o_early, o_rbuf, hirsv,
    hnxtv, ?_, ?_, hkf, hsmss⟩
  · rw [← hedge]; exact lower
  · rw [← hedge]; exact upper

end

#print axioms synAck_bare_after

/-! ## Named inputs -/

/-- The SYN-SENT row facts the `<SYN,ACK>` step reads that `TcpTopRel` does
not carry, for the row `row` against its last log `inc`. -/
structure SynSentFacts {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  ack_far : row.timers.ack = seq.FAR
  unacked_zero : row.recv.unacknowledged = 0#u8
  urgent_clear : row.recv_cold.urgent_signaled = false
  no_owed : owedReplies inc.agreed inc.proto = []
  ts_bytes_small : row.send_cold.ts_bytes.val < 2147483648
  ts_bytes_at_le : row.send_cold.ts_bytes_at.val ≤ row.now.val
  prev_loss_zero : row.send_cold.prev_loss_end = 0#u64
  ece_clear : row.ecn.ece_owed = false
  hold_clear : row.ecn.timer_hold = false
  early_far : row.incarnation.recv_cold.early_fin = seq.FAR
  recovery : TcpLayerTopRowRecovery.RowRecovery row inc
  contains : RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.incarnation.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate
  bytes_zero : ∀ t, bytesSent inc.proto t = 0
  stamps_off : row.agreed.stamps = .Off

/-- Named: `SynSentFacts` of every quiet SYN-SENT row whose SYN was sent,
against its record's last log. -/
def SynSentFactsOk : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key base l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key base cs l →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    SynSentFacts row inc ∧ TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc

/-- Named: the reactions of a bare `<SYN,ACK>` on the SYN-SENT row `c`
(`c` is the slot's row at the call's clock) whose native run leaves `after`:
an RTT value `rtt` for the burst, the native estimator after the ACK's
sample against it (RFC 6298 section 2, with `begin_data`'s estimator when
there is no sample), the endpoint rules' RTT inputs
(`endpointTraceUntimed_and_noPending_est_rx`: the sample is the time since a
segment sent once that the ACK covers, or a Timestamps echo; with no sample
no such segment unless Karn's algorithm or a stale echo rules a sample out,
`RttSamplingPossible`), and the SMSS cap of the burst's congestion values.
Timestamps are read over the log through the `<SYN,ACK>`, which agrees
them (RFC 7323 section 3.2). -/
def SynAckReactOk : Prop :=
  ∀ {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack : U64}
    {dataRtt : fictionet_core.rtt.Tcp},
    RowMatchesInc lwB lwE l nm c inc → c.state = .SynSent →
    c.send.iss.val < c.send.max.val → c.send.max.val ≤ c.send.iss.val + 1 →
    c.send.una = c.send.iss → SynSentFacts c inc → NoProc inc.proto →
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log)
      inc.start.isReopened →
    ((seg.flags &&& arrive.ACK) != 0#u8) = true →
    seq.lift_seq c.send.una seg.ack = ok ack →
    ((ack <= c.send.iss) || (ack > c.send.max)) = false →
    arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack seg bytes shift = ok (.None, after) →
    fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt →
    a' = synAckSpecAgreed c mss ws shift seg →
    x.d.action = .process → x.seg.header.flags.ack = true →
    x.seg.header.ack = UInt32.ofNat ack.val → x.t = c.now.val →
    x.seg.tsValues.head? = seg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) →
    ∃ rtt : Option Nat,
      ((rtt = none ∧ after.rtt = dataRtt) ∨
        ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
          (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
          rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
          RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
            ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) ∧
      (∀ r, rtt = some r →
        let tr := entries inc.log
        acksNew a' (proj tr) x = true ∧
        ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
            streamSend a' (proj (tr.take i)) s.seg = true ∧
            (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
              lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
            r = x.t - s.t ∧ sentOnce a' tr i s) ∨
         (tsOkNow a' (proj tr ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat))) ∧
      (rtt = none →
        let tr := entries inc.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
          RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
          ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true)) ∧
      after.congestion.mss.val ≤ smssCap (cfgOf secret) net a'
        ((entries inc.log ++ [.received x m]) ++
          (match rtt with | none => [] | some r => [.rtt x.t r]))

/-- The congestion values the burst records: the new row's. -/
def congOf {Bf Rn : Type} (row : conn.Conn Bf Rn) : CongestionVars :=
  { cwnd := row.congestion.cwnd.val, ssthresh := row.congestion.ssthresh.val,
    smss := row.congestion.mss.val }

/-! ## The native RTT sample of the `<SYN,ACK>` -/

/-- The native RTT sample a bare `<SYN,ACK>` takes on the SYN-SENT row `c`
(`syn_acked`'s `sample_from_ack` after `agree`, RFC 7323 section 4.1): when
the `<SYN,ACK>` agrees Timestamps, the current TSval `tv` less its TSecr, if
that age is below 2^31 (`ackRttSample`'s Timestamps branch); none
otherwise. -/
def synAckSample {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) (tv : U32) :
    Option UInt32 :=
  if TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg then
    match seg.stamps with
    | some (_, echo) =>
      if (core.num.U32.wrapping_sub tv echo).val < 2147483648 then
        some (UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val)
      else none
    | none => none
  else none

/-- The decision `x` with the RTT sample `samp`. -/
def withSample (x : Rx) (samp : Option UInt32) : Rx :=
  { x with d := { x.d with rttSampleTicks := samp } }

/-- Timestamps are in force after the `<SYN,ACK>` exactly when it agrees them:
our SYNs carry TSopt as the row offers it, and the `<SYN,ACK>` is the peer's
SYN (RFC 7323 section 3.2). -/
theorem synAck_tsOkNow {B E : Type} {c : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {shift : U8} {seg : arrive.Seg} {p : List Event} {x : Rx}
    (hnp : NoProc p) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hne : ourSyns p ≠ [])
    (hours : ∀ o ∈ ourSyns p, (!o.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer c)
    (hstamps : seg.stamps.isSome = !x.seg.tsValues.isEmpty) :
    tsOkNow (synAckSpecAgreed c mss ws shift seg) (p ++ [.received x]) =
      TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg := by
  have hpeer : (peerSyn (p ++ [.received x])).isSome = true := by
    rw [TcpLayerTopHandshakeSynSentAgreedOk.peerSyn_snoc_syn hnp hact hsyn]
    rfl
  have hours' : ourSyns (p ++ [.received x]) = ourSyns p :=
    TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx p x
  have hpeers := TcpLayerTopHandshakeSynSentAgreedOk.peerSyns_snoc_syn hnp hact hsyn
  have hany : (ourSyns p).any (fun o => !o.tsValues.isEmpty) =
      TcpLayerUser.connSynTimestampOffer c := by
    cases hc : TcpLayerUser.connSynTimestampOffer c
    · rw [List.any_eq_false]
      intro o ho hfo
      rw [hours o ho, hc] at hfo
      cases hfo
    · obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ hne
      exact List.any_eq_true.mpr ⟨o, ho, (hours o ho).trans hc⟩
  have hne' : (ourSyns p).isEmpty = false := by
    cases h : ourSyns p with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  unfold tsOkNow handshakeSeen
  rw [hpeer, hours', hpeers, hany, hne']
  simp only [synAckSpecAgreed, TcpLayerTopHandshakeSynSentEstFacts.stampedBy, List.any_cons,
    List.any_nil, Bool.or_false, ← hstamps]
  cases TcpLayerUser.connSynTimestampOffer c <;> cases seg.stamps.isSome <;> rfl

/-- The native sample meets the RTTM rule (RFC 7323 section 4.1): it is the
timestamp clock the configuration gives the connection less the TSecr of the
`<SYN,ACK>`'s first TSopt, the one whose TSval the decision uses, on an ACK
that advances SND.UNA with Timestamps in force. -/
theorem synAck_rttmOk {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {x : Rx} {seg : arrive.Seg} {tv : U32}
    (hsamp : x.d.rttSampleTicks = synAckSample c seg tv)
    (htv : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296)
    (htime : x.t = c.now.val) (hact : x.d.action = .process)
    (hack : x.seg.header.flags.ack = true) (hrst : x.seg.header.flags.rst = false)
    (hts : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg = true →
      tsOkNow a (p ++ [.received x]) = true)
    (hadv : lt32 (sndState a p).una (sndState a (p ++ [.received x])).una = true)
    (htsHead : x.seg.tsValues.head? =
      seg.stamps.map (fun q => (UInt32.ofNat q.1.val, UInt32.ofNat q.2.val)))
    (htsv : x.d.tsVal = seg.stamps.map (fun q => UInt32.ofNat q.1.val)) :
    RttmOk net (tcpLocalConfigOf rb key) a p x := by
  unfold RttmOk
  rw [hsamp]
  unfold synAckSample
  cases hon : TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [eq_self_iff_true, ↓reduceIte]
    cases hst : seg.stamps with
    | none => exact True.intro
    | some q =>
      obtain ⟨v, echo⟩ := q
      dsimp only
      by_cases hlt : (core.num.U32.wrapping_sub tv echo).val < 2147483648
      · simp only [hlt, ↓reduceIte]
        have head : x.seg.tsValues.head? = some (UInt32.ofNat v.val, UInt32.ofNat echo.val) := by
          rw [htsHead, hst]
          rfl
        have clock := TcpLayerTopDataGeneralGoHost.tx_tsval_config_clock rb key net
          x.seg.header.dstPort x.seg.header.srcPort offset htv
        have measured : UInt32.ofNat (core.num.U32.wrapping_sub tv echo).val =
            UInt32.ofNat tv.val - UInt32.ofNat echo.val := by
          apply UInt32.toNat_inj.mp
          have period : UScalar.size UScalarTy.U32 = 4294967296 := by
            rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
            rfl
          have tvBound : tv.val < 4294967296 := tv.hBounds
          have echoBound : echo.val < 4294967296 := echo.hBounds
          have ticksBound : (core.num.U32.wrapping_sub tv echo).val < 4294967296 :=
            (core.num.U32.wrapping_sub tv echo).hBounds
          rw [UInt32.toNat_ofNat_of_lt' ticksBound, UInt32.toNat_sub,
            UInt32.toNat_ofNat_of_lt' tvBound, UInt32.toNat_ofNat_of_lt' echoBound,
            core.num.U32.wrapping_sub_val_eq, period]
          omega
        refine ⟨hact, hack, hrst, hts hon, hadv, _, List.mem_of_head? head, ?_, ?_⟩
        · rw [htsv, hst]
          rfl
        · rw [measured, clock, htime]
      · simp only [hlt, ↓reduceIte]

/-- `TcpLayerTopHandshakeSynSentEstRecv.recvOk_synAck` with the RTTM rule for
the decision's sample in place of no sample. -/
theorem recvOk_synAck_rttm (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event)
    (x : Rx) (hnp : NoProc p) (hph : phase a p = .synSent)
    (hiss : (sndState a p).iss = some (sndState a p).una)
    (hnxt : (sndState a p).nxt = (sndState a p).una + 1)
    (hak : x.seg.header.ack = (sndState a p).una + 1)
    (hact : x.d.action = .process) (hver : x.d.verdict = .accept)
    (hinv : x.d.invalidate = false) (hq : x.d.queued = [])
    (hrttm : RttmOk net cfg a p x) (hre : x.d.rstEcho = none)
    (hce : x.d.ceHonored = false) (hiw : x.d.inWindow = true)
    (hsyn : x.seg.header.flags.syn = true) (hrst : x.seg.header.flags.rst = false)
    (hack : x.seg.header.flags.ack = true)
    (hrec : Received net x.bytes (.accept x.seg))
    (hadmit : (discardsSyn x.arrival || (x.seg.header.flags.syn && net.localGroup)) = false)
    (hts : OptionChoice (x.seg.tsValues.map Prod.fst) x.d.tsVal) :
    RecvOk net cfg a p x := by
  have hps := TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp
  have hsy := TcpLayerTopHandshakeSynSentRecv.synced_false_of_peerSyn_none (a := a) hps
  have hpb : (x.d.action == .process) = true := by rw [hact]; rfl
  have hhs : isHandshakeSyn p x = true := by
    unfold isHandshakeSyn
    rw [hpb, TcpLayerTopHandshakeSynSentEstRecv.peerSyns_nil_of_noProc hnp]
    simp [hrst, Segment.isInitialSyn, Segment.isSynAck, hsyn, hack]
  have hgood : ¬ (x.seg.header.flags.ack = true ∧
      (le32 x.seg.header.ack ((sndState a p).iss.getD 0) = true ∨
        lt32 (sndState a p).nxt x.seg.header.ack = true)) := by
    rw [hak, hiss, hnxt]
    simp [TcpLayerTopHandshakeSynSentEstRecv.le32_succ_self_false,
      TcpLayerTopHandshakePreEstRxTrace.lt32_self_false]
  unfold RecvOk
  dsimp only
  refine ⟨hrec, by simp [hrst, hre], by simp [hhs, hts], Or.inl ?_, ?_, ?_, hrttm,
    ?_, (fun h => by rw [hce] at h; cases h), (fun _ => by simp [hiw, Segment.isSyn, hsyn]),
    (fun h => by rw [hsy] at h; cases h)⟩
  · unfold rxEffect
    simp [hps, Segment.isSyn, hsyn, hpb, hver]
  · unfold InvalidateOk
    rw [TcpLayerTopHandshakeSynSentDropRow.tsState_none_of_peerSyn_none a p hps]
    exact hinv
  · unfold ReceiveQueueOk
    split <;> simp [hq]
  · rw [hadmit]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold ActionOk
    rw [hph]
    dsimp only
    rw [ite_eq_right (by simp [hrst]), ite_eq_right hgood, ite_eq_right (by simp [hrst]),
      ite_eq_left hsyn]
    exact Or.inl hact

/-- The facts of the SYN-SENT row the arrival reads, against its record's last
log, at every witness: `SynSentFacts`, the SACK scoreboard and the further row
facts `R`. -/
def SynSentFactsAt {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (R : conn.Conn Bf Rn → Inc Msg → Prop) : Prop :=
  ∀ {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key base l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key base cs l →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    SynSentFacts row inc ∧ TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc ∧ R row inc

/-- The reactions of a bare `<SYN,ACK>` on the SYN-SENT row `c` (the slot's
row at the call's clock) whose native run leaves `after`, as `SynAckReactOk`
states them, given the row facts `R`, the native row `after`
(`SynAckRowFacts`), the RTT estimator's validity, the decision carrying
the native RTT sample (`synAckSample`, RFC 7323 section 4.1), the row's
timestamp offset the configuration gives the connection (`RowsInv`'s
`ts_offset_sync`), and the log's ports through the arrival. -/
def SynAckBareReact {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (R : conn.Conn Bf Rn → Inc Msg → Prop) : Prop :=
  ∀ {l : List (CallsEv Msg)} {nm : Nat} {c after : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} {a' : Agreed} {x : Rx} {m : RecvMore}
    {mss : Option U16} {ws : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {ack irs nxt ours smss : U64}
    {cgN : congestion.Congestion} {rttN dataRtt : fictionet_core.rtt.Tcp} {kact : Bool}
    {tv : U32},
    R c inc →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc → c.state = .SynSent →
    c.send.iss.val < c.send.max.val → c.send.max.val ≤ c.send.iss.val + 1 →
    c.send.una = c.send.iss → SynSentFacts c inc → NoProc inc.proto →
    EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened →
    network inc.pair = some net →
    returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none →
    ((seg.flags &&& arrive.ACK) != 0#u8) = true →
    seq.lift_seq c.send.una seg.ack = ok ack →
    ((ack <= c.send.iss) || (ack > c.send.max)) = false →
    arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c mss ws sack seg bytes shift = ok (.None, after) →
    SynAckRowFacts mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c mss ws sack seg shift ack irs nxt ours smss cgN
      rttN kact after →
    (RttProofs.config c.incarnation.rtt_config).Valid →
    (RttProofs.tcp c.incarnation.rtt).Bounded →
    fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dataRtt →
    a' = synAckSpecAgreed c mss ws shift seg →
    x.d.action = .process → x.seg.header.flags.ack = true → x.seg.isSyn = true →
    x.arrival.returnRoute = none →
    x.seg.header.ack = UInt32.ofNat ack.val → x.t = c.now.val →
    x.seg.tsValues.head? = seg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    x.d.rttSampleTicks = synAckSample c seg tv →
    tsOkNow a' (inc.proto ++ [.received x]) = TcpLayerTopHandshakeSynSentEstFacts.stampedBy c seg →
    (∀ e ∈ entries inc.log, e.time ≤ x.t) →
    c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296 →
    ConnectionPortsOk (inc.proto ++ [.received x]) →
    ∃ rtt : Option Nat,
      ((rtt = none ∧ after.rtt = dataRtt) ∨
        ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
          (valid : (RttProofs.config c.incarnation.rtt_config).Valid),
          rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
          RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
            ⟨RttProofs.config c.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs) ∧
      (∀ r, rtt = some r →
        let tr := entries inc.log
        acksNew a' (proj tr) x = true ∧
        ((∃ i s n, i < tr.length ∧ tr[i]? = some (.sent s n) ∧
            streamSend a' (proj (tr.take i)) s.seg = true ∧
            (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
              lt32 y (sndState a' (proj tr ++ [.received x])).una = true) ∧
            r = x.t - s.t ∧ sentOnce a' tr i s) ∨
         (tsOkNow a' (proj tr ++ [.received x]) = true ∧
          ∃ ticks, x.d.rttSampleTicks = some ticks ∧ ticks.toNat < 2147483648 ∧
            r = ticks.toNat))) ∧
      (rtt = none →
        let tr := entries inc.log
        ∀ i s n, i < tr.length → tr[i]? = some (.sent s n) →
          streamSend a' (proj (tr.take i)) s.seg = true → sentOnce a' tr i s →
          RttSamplingPossible a' (tr ++ [.received x m]) i tr.length →
          ¬ (∃ y, occupies s.seg y = true ∧ outstanding (sndState a' (proj tr)) y = true ∧
            lt32 y (sndState a' (proj tr ++ [.received x])).una = true)) ∧
      after.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net a'
        ((entries inc.log ++ [.received x m]) ++
          (match rtt with | none => [] | some r => [.rtt x.t r]))

/-! ## The arrival -/

/-- The native bare `<SYN,ACK>` branch of `arrive.Conn.arrive_syn_sent`: ACK
set and acceptable (`SND.UNA < SEG.ACK =< SND.NXT`), no RST, a SYN, a
nonzero effective send MSS, and no URG, text or FIN (RFC 9293 section
3.10.7.3). -/
def SynSentSynAckBareGuard {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8) :
    Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    ((ack <= row.send.iss) || (ack > row.send.max)) = false) ∧
  (∃ v : U64, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok v ∧ v ≠ 0#u64) ∧
  (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg →
    TcpLayerTopHandshakeSynSentEstText.Textual sg = false)

private theorem wire_bit (f b : U8) (k : Nat) (hb : b.val = 2 ^ k) :
    f.val.testBit k = ((f &&& b) != 0#u8) :=
  ok_inj ((TcpLayerArrive.has_bit f b k hb).symm.trans
    (TcpLayerTopCloseArriveSpec.arrive_has_spec f b))


private theorem localAddress_of_network {p : Pair Address} {n : Network}
    (h : network p = some n) : p.localSocket.address = n.localAddress := by
  unfold network at h
  cases hla : p.localSocket.address <;> cases hra : p.remoteSocket.address <;>
    simp [hla, hra] at h <;> subst h <;> rfl

private theorem peerSendMss_default {n : fictionet_proto_tcp.segment.Network}
    {r : fictionet_proto_tcp.segment.Network} (h : NetMatches n r) :
    TcpLayerTier1.peerSendMss r none =
      defaultSendMss (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf n)).version := by
  cases n <;> cases r <;> unfold NetMatches at h <;>
    first
      | exact False.elim h
      | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]; rfl)

/-- A quiet SYN-SENT row whose SYN was sent takes a bare `<SYN,ACK>` that
acknowledges it (RFC 9293 section 3.10.7.3, first, second and fourth checks):
the row moves to ESTABLISHED with no reply, and the record's log takes the
processed arrival, carrying the native RTT sample (`synAckSample`), and its
reactions, read from then on under the `Agreed` the `<SYN,ACK>` fixes
(`synAckSpecAgreed`). `facts` gives the SYN-SENT row facts with the further
facts `R` (kept as the row's clock moves, `Rbump`), and `react` the reactions
from them. -/
theorem arrive_synSent_synAck_bare_of {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem row decoded bytes)
    (R : conn.Conn Bf Rn → Inc Msg → Prop)
    (Rbump : ∀ {r : conn.Conn Bf Rn} {inc : Inc Msg} (t : U64), r.now.val ≤ t.val → R r inc →
      R { r with now := t } inc)
    (facts : SynSentFactsAt mem laws config key R) (react : SynAckBareReact mem laws config key R) :
    ArriveObl mem laws config key s l h now b := by
  refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast rel target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, netSel, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at netSel
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj netSel)
  rw [datagram] at data
  obtain rfl := TcpLayerArrive.ok_inj data
  rw [synsRead] at syns
  obtain rfl := TcpLayerArrive.ok_inj syns
  have fourTuple : HasFourTuple row.state := by rw [state]; trivial
  obtain ⟨cs, reads, rows, notBefore, due⟩ := baseRel.witness
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, _, _, dataFits, _⟩ := TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, atEq, textEq, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, positive⟩, bareAll⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at ackSet noRst synSet
  have bare := bareAll sg segment
  obtain ⟨spec, received, header, optionsRep, _, _, _, _, _, textLen, stampsEq,
    flagSpec, specSeq, specAck, specWindow, sourcePort, destPort⟩ :=
    decode_received_ok_spec_facts decode segment
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.ACK 4 (by simp [arrive.ACK])
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.RST 2 (by simp [arrive.RST])
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.SYN 1 (by simp [arrive.SYN])
  have wireUrg : spec.header.flags.urg = ((sg.flags &&& arrive.URG) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.URG 5 (by simp [arrive.URG])
  have wireFin : spec.header.flags.fin = ((sg.flags &&& arrive.FIN) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.FIN 0 (by simp [arrive.FIN])
  have wireEce : spec.header.flags.ece = ((sg.flags &&& arrive.ECE) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.ECE 6 (by simp [arrive.ECE])
  have wireCwr : spec.header.flags.cwr = ((sg.flags &&& arrive.CWR) != 0#u8) := by
    rw [flagSpec]; exact wire_bit sg.flags arrive.CWR 7 (by simp [arrive.CWR])
  have bareParts : ((sg.flags &&& arrive.URG) != 0#u8) = false ∧ sg.text.val = 0 ∧
      ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    have hb' := bare
    unfold TcpLayerTopHandshakeSynSentEstText.Textual at hb'
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hb'
    obtain ⟨⟨hu, ht⟩, hf⟩ := hb'
    refine ⟨hu, ?_, hf⟩
    have : ¬ (0 < sg.text.val) := fun hpos => ht (by scalar_tac)
    omega
  have specAckOn : spec.header.flags.ack = true := wireAck.trans ackSet
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
  have specUrgOff : spec.header.flags.urg = false := wireUrg.trans bareParts.1
  have specFinOff : spec.header.flags.fin = false := wireFin.trans bareParts.2.2
  have specDataNil : spec.data.length = 0 := by rw [← textLen]; exact bareParts.2.1
  obtain ⟨destEq, sourceEq, networkMatch⟩ :=
    find_for_conn_ends mem base net _ _ at_ row find slot fourTuple
  have reverseNetwork : NetMatches net row.ends.network := by
    cases first : net <;> cases second : row.ends.network <;>
      rw [first, second] at networkMatch <;> unfold NetMatches at networkMatch ⊢ <;>
      first | exact False.elim networkMatch | exact ⟨networkMatch.2.symm, networkMatch.1.symm⟩
  obtain ⟨_, _, _, addrRead, matchedNet, _, _, families⟩ := dg_addresses_ok dg
  rw [addresses] at addrRead
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addrRead)
  rw [netRead] at matchedNet
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj matchedNet)
  have source : (TcpSegmentRfc.netOf net).localAddress = toAddr src := by
    rcases families with ⟨a, b, rfl, rfl, rfl⟩ | ⟨a, b, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨remoteAddr, localAddr, pairNetwork⟩ :=
    pair_addrs_and_network_of_match families reverseNetwork
  have pair := matched.pair_eq fourTuple
  rw [pair] at remoteAddr localAddr pairNetwork
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerTopHandshakeSpecs.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max effective.val base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have callTime : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  let c : conn.Conn Bf Rn := { row with now := nativeClock }
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c
  let x : Rx := withSample (crossingRx c t (tcpOcts bytes.val)
    (dgArrival dg net spec) (decoded.options.timestamps.map fun ts => UInt32.ofNat ts.value.val))
    (synAckSample c sg tv)
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, withSample, crossingRx, m, dgArrival, source]
  have ports : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧ m.localAddress = inc.pair.localSocket.address := by
    refine ⟨?_, ?_, localAddr.symm⟩
    · show spec.header.dstPort = inc.pair.localSocket.port
      rw [← pair, destPort, ← destEq]
      cases row.ends.network <;> rfl
    · show spec.header.srcPort = inc.pair.remoteSocket.port
      rw [← pair, sourcePort, ← sourceEq]
      cases row.ends.network <;> rfl
  obtain ⟨noIgnore, localAdmitted⟩ := syn_ignored_false_facts synsRead notIgnored flagSpec
  have heldPair := (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff reads rows inc.pair).mpr
    ⟨at_, row, slot, fourTuple, pair⟩
  have dispatch : Lookup.Dispatch (held cs (toHostLog (l ++ prelude))) inc.pair x.arrival (.tcb inc.pair) :=
    ⟨by
      unfold Lookup.discardsIngress discardsBroadcast
      refine Bool.or_eq_false_iff.mpr ⟨?_, noIgnore⟩
      show (dgArrival dg net spec).broadcastDestination = false
      unfold dgArrival
      cases net <;> exact unicast, rfl, heldPair⟩
  have bound := (rows.slot_wf at_ row slot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 fourTuple
  obtain ⟨cycle, _, unaNext, nextMax, maxLimit, _, _, _, _, shiftBound, _, _, _, _, _, _,
    rttValid, rttBounded, _⟩ := bound
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  obtain ⟨rfin0, rbuf0, maxBound, shiftWanted, early0⟩ := (rows.pre_sync_clean at_ row slot).2.2 state
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [callTime] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base _ net _ _ rfl (fun _ => rfl) _ find
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot notTimeWait).2
    rw [twFar] at flag
    cases flag
  have room : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok v := by
    rw [TcpLayerTopHandshakeSynSentZeroMss.send_mss_for_frame, stampsEq,
      TcpLayerTopHandshakeSynSentZeroMss.isSome_map]
    exact room0
  have roomAll : ∀ w, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { c with owes := true }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok w → w ≠ 0#u64 := by
    intro w hw
    have hw' : arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := nativeClock, owes := true }
        decoded.options.mss (core.option.Option.is_some sg.stamps) = ok w := hw
    rw [room] at hw'
    obtain rfl := TcpLayerArrive.ok_inj hw'
    exact positive
  -- The lifted ACK.
  obtain ⟨ack, lifted, _⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
  have good : ((ack <= row.send.iss) || (ack > row.send.max)) = false :=
    goodAll ack (by rw [← ackBits]; exact lifted)
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have ackVal : ack.val = row.send.iss.val + 1 := by
    have h1 : row.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
    have h2 : ack.val ≤ row.send.max.val := Nat.le_of_not_lt hgood.2
    omega
  have accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [una]
    constructor
    · show row.send.iss.val < ack.val
      omega
    · show ack.val ≤ row.send.max.val
      omega
  -- The native run.
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.take_general_synSent_synAck_bare mem laws (bufLaw laws) base
      net bytes sy ce effective decode segment notIgnored nativeFind slot state sent clockAtMax
      oldClock quietAtClock far unaLimit ackSet lifted good accepts noRst synSet room positive
      shiftBound rttValid rttBounded (rows.slot_wf at_ row slot).1.2.1 bare
  have hwf := (rows.slot_wf at_ row slot).1
  -- The SYN-SENT row facts and log facts.
  obtain ⟨fx, sackCong, rowR⟩ := facts baseRel reads rows slot state sent list matched
  have fxc : SynSentFacts c inc :=
    { ack_far := fx.ack_far, unacked_zero := fx.unacked_zero, urgent_clear := fx.urgent_clear,
      no_owed := fx.no_owed, ts_bytes_small := fx.ts_bytes_small,
      ts_bytes_at_le := fx.ts_bytes_at_le.trans oldClock, prev_loss_zero := fx.prev_loss_zero,
      ece_clear := fx.ece_clear, hold_clear := fx.hold_clear, early_far := fx.early_far,
      recovery :=
        { newreno_sync := fx.recovery.newreno_sync, limited_sync := fx.recovery.limited_sync,
          retrans_origin_sync := fx.recovery.retrans_origin_sync, rto_sync := fx.recovery.rto_sync,
          handoff_sync := fx.recovery.handoff_sync,
          syn_resent_timeout := fx.recovery.syn_resent_timeout,
          karn_before := fx.recovery.karn_before, rto_est_sync := fx.recovery.rto_est_sync,
          last_send_sync := fx.recovery.last_send_sync, karn_after := fx.recovery.karn_after }
      contains := fx.contains, bytes_zero := fx.bytes_zero, stamps_off := fx.stamps_off }
  have matchedC : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ prelude) (slotRecordId at_ row)
      c inc := TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have incMember : inc ∈ cs (slotRecordId at_ row) := by rw [list]; simp
  obtain ⟨net0, hnet0, _, traceOld⟩ := (reads.1 _ matched.in_names).2.2.2.2.2.2.2.2 inc incMember
  rw [pairNetwork] at hnet0
  obtain rfl := Option.some.inj hnet0
  have eventsOld := traceOld.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2
  have noProc : NoProc inc.proto :=
    TcpLayerTopHandshakeSynSentAgreed.noProc_of_peerSyn_none eventsOld noPeer
  have noProcE : NoProc (proj (entries inc.log)) := noProc
  have hfin0 : ourFinSeq inc.proto = none :=
    TcpLayerTopHandshakeSynSentEstPreLog.synSent_ourFinSeq_none matched state sent maxBound una
      traceOld
  have hrs := TcpLayerTopHandshakeSynSentEstPreLog.receivedStream_nil_of_noProc traceOld noProcE
  have hcn := TcpLayerTopHandshakeSynSentEstPreLog.congestionNow_none_of_noProc traceOld noProcE
  have hnoLoss := TcpLayerTopHandshakeSynSentEstPreLog.no_lossDetected_of_noProc traceOld noProcE
  have hrp := TcpLayerTopHandshakeSynSentEstPreLog.synSent_rtoRecoveryPoint fx.recovery state sent
    maxBound una
  have hsa0 := TcpLayerTopHandshakeSynSentEstNoProc.sentAcks_nil_of_noProc _ _ _ _ eventsOld noProc
    inc.agreed
  have hs : SynSentSnd c inc :=
    TcpLayerTopHandshakeSynSentEstFields.synSentSnd_of_match matchedC state sent maxBound una
  -- The native row.
  have hlt : sg.text.val < 4294967296 := by rw [bareParts.2.1]; omega
  have hfit : sg.at.val + sg.text.val ≤ bytes.length := by rw [atEq, textEq]; omega
  obtain ⟨-, irs, nxt, edge, ours, smss, cgN, rttN, kact, hf, o_recv, o_early, o_rbuf, hirsv,
      hnxtv, lower, upper, hkf, hsmss⟩ :=
    synAck_bare_after (lwB := bufLaw laws) (runsLaw laws) (c := c) state maxBound early0 rfin0
      fx.early_far hwf rttValid rttBounded ackSet lifted good accepts noRst synSet roomAll shiftBound
      hlt hfit arrival bare
  -- The processed `<SYN,ACK>`.
  have hackmod : ack.val % 4294967296 = sg.ack.val := by
    have hl : ack.val = TcpLayerAcceptable.lifted row.send.una.val sg.ack.val := by
      obtain ⟨ack', lifted', hv⟩ := ok_of_spec (lift_seq_spec row.send.una sg.ack unaLimit)
      rw [lifted] at lifted'
      obtain rfl := TcpLayerArrive.ok_inj lifted'
      exact hv
    rw [hl]
    have hc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    have hsb : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
    exact TcpLayerTopDataProcPos.lifted_mod_eq _ _ (by rw [una]; omega) hsb
  have hackw : x.seg.header.ack = UInt32.ofNat ack.val := by
    show spec.header.ack = _
    rw [specAck]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  -- The log before the arrival, the decision and the agreement.
  have hc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hiss' : (sndState inc.agreed inc.proto).iss = some (sndState inc.agreed inc.proto).una := by
    rw [hs.iss, hs.una]
  have hnxt' : (sndState inc.agreed inc.proto).nxt = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hs.nxt, hs.una]
  have hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una + 1 := by
    rw [hackw, hs.una, ackVal, TcpLayerTopHandshakeSynSentEstFields.ofNat_succ]
  let net' := TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf net)
  have admitted : (discardsSyn x.arrival || (x.seg.header.flags.syn && net'.localGroup)) = false := by
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicastSyn : (x.seg.header.flags.syn && net'.localGroup) = false := localAdmitted
    rw [kept, unicastSyn]
    rfl
  have choice {α : Type} (values : List α) : OptionChoice values values.head? := by
    cases values <;> simp [OptionChoice]
  have mssChoice : OptionChoice spec.mssValues (decoded.options.mss.map (·.val)) := by
    rw [optionsRep.mss]
    exact choice spec.mssValues
  have wsHead : decoded.options.window_scale.map (·.val) = spec.wsValues.head? := optionsRep.ws
  have tsChoice : OptionChoice spec.tsValues (decoded.options.timestamps.map fun ts =>
      (UInt32.ofNat ts.value.val, UInt32.ofNat ts.echo.val)) := by
    change OptionChoice spec.tsValues (decoded.options.timestamps.map TcpSegmentRfc.tsPair)
    rw [optionsRep.ts]
    exact choice spec.tsValues
  have tsHead : decoded.options.timestamps.map TcpSegmentRfc.tsPair = spec.tsValues.head? :=
    optionsRep.ts
  have stampsSome : sg.stamps.isSome = !spec.tsValues.isEmpty := by
    rw [stampsEq, Option.isSome_map]
    have h0 := congrArg Option.isSome tsHead
    rw [Option.isSome_map] at h0
    rw [h0]
    cases spec.tsValues <;> rfl
  let a' : Agreed := synAckSpecAgreed c decoded.options.mss decoded.options.window_scale
    row.agreed.receive_shift sg
  have oursNe : ourSyns inc.proto ≠ [] := by
    intro syns
    have ph := phaseEq
    unfold phase at ph
    rw [syns] at ph
    split at ph
    · cases ph
    · split at ph
      · cases ph
      · simp at ph
  have htsHead : x.seg.tsValues.head? =
      sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) := by
    show spec.tsValues.head? = _
    rw [← tsHead, stampsEq, Option.map_map]
    rfl
  have htsv : x.d.tsVal = sg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
    show decoded.options.timestamps.map _ = _
    rw [stampsEq, Option.map_map]
    rfl
  have hours : ∀ o ∈ ourSyns inc.proto,
      (!o.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer c :=
    fun o member => (matched.syn_sent_syns state o member).2.1
  have htsOk : tsOkNow a' (inc.proto ++ [.received x]) =
      TcpLayerTopHandshakeSynSentEstFacts.stampedBy c sg :=
    synAck_tsOkNow (c := c) (mss := decoded.options.mss) (ws := decoded.options.window_scale)
      (shift := row.agreed.receive_shift) (seg := sg) (x := x) noProc rfl specSynOn oursNe hours
      stampsSome
  have hsndA : sndState inc.agreed inc.proto = sndState a' inc.proto :=
    sndState_agreed_noProc inc.agreed a' inc.proto noProc
  have hafterSnd := TcpLayerTopHandshakeSynSentEstLog.sndState_synAck (a := inc.agreed) (a' := a')
    (x := x) noProc rfl specAckOn hiss' hs.synAcked hnxt' hak
  have hadv : lt32 (sndState a' inc.proto).una (sndState a' (inc.proto ++ [.received x])).una =
      true := by
    rw [hafterSnd, ← hsndA]
    exact TcpLayerTopHandshakeSynSentEstKept.lt32_succ _
  have offset0 := TcpLayerTopDataGeneralGoRttInputs.ts_offset_of_pair rows slot fourTuple pair
    pairNetwork ports.1 ports.2.1
  have offset : c.send_cold.ts_offset.val =
      tcpTsOffset key net' x.seg.header.dstPort x.seg.header.srcPort % 4294967296 := offset0
  have rttm : RttmOk net' (tcpLocalConfigOf config.receive_bytes key) a' inc.proto x :=
    synAck_rttmOk (c := c) (a := a') (p := inc.proto) (x := x) (seg := sg) config.receive_bytes
      key net' rfl htv offset callTime.symm rfl specAckOn
      specRstOff (fun hon => htsOk.trans hon) hadv htsHead htsv
  have receive : RecvOk net' (tcpLocalConfigOf config.receive_bytes key) a' inc.proto x :=
    recvOk_synAck_rttm net' _ a' inc.proto x noProc
      (by rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' noProc]
          exact phaseEq)
      (by rw [← hsndA, hs.iss, hs.una]) (by rw [← hsndA, hs.nxt, hs.una])
      (by rw [← hsndA]; exact hak) rfl rfl rfl rfl rttm rfl rfl rfl specSynOn specRstOff
      specAckOn received admitted
      (TcpLayerTopHandshakeListenSynTrace.optionChoice_tsVal_of_decode spec _ tsChoice)
  have hinit : ∀ o ∈ ourSyns inc.proto, o.isInitialSyn = true :=
    fun o member => TcpLayerTopHandshakeSynSentCrossingArrive.ourSyns_initial_of_noProc _ _ _ _
      eventsOld noProc o member
  have agreedOk : AgreedOk net'.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      (inc.proto ++ [.received x]) a' :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_agreedOk net'.version _ c decoded.options.mss
      decoded.options.window_scale row.agreed.receive_shift sg noProc rfl specSynOn oursNe
      (fun o member => ⟨hinit o member,
        by rw [(matched.syn_sent_syns state o member).1, shiftWanted]; rfl,
        (matched.syn_sent_syns state o member).2.1⟩)
      mssChoice (peerSendMss_default reverseNetwork) wsHead (by rw [shiftWanted]; rfl) stampsSome
  have hest : established a' (inc.proto ++ [.received x]) = true :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_established inc.agreed a' noProc rfl specSynOn
      specAckOn hiss' hnxt' hak
  have hacks : acksNew a' inc.proto x = true :=
    TcpLayerTopHandshakeSynSentEstBurst.synAck_acksNew inc.agreed a' noProc rfl specAckOn hiss'
      hnxt' hak
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
      a' (entries inc.log) x := by
    simp [ChallengeArrivalOk, x, withSample, crossingRx]
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ x.t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    show te ≤ t
    rw [← callTime, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  have entryTimes : ∀ e ∈ entries inc.log, e.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads reads hostTimes matched.in_names inc
      incMember
  have hports := TcpLayerTopDataGeneralGo.connectionPortsOk_snoc_rx reads matched.in_names
    incMember ⟨ports.1, ports.2.1⟩
  have hloc : m.localAddress = net'.localAddress :=
    ports.2.2.trans (localAddress_of_network pairNetwork)
  have hcap : ∀ cap, (tcpLocalConfigOf config.receive_bytes key).maxSndWndCap = some cap →
      (sndState a' (inc.proto ++ [.received x])).maxWnd ≤ cap :=
    fun cap hcap => by simp [tcpLocalConfigOf] at hcap
  -- The reactions.
  obtain ⟨dataRtt, hdata, _⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec c.incarnation.rtt)
  obtain ⟨rtt, hobs, hrttSome, hrttNone, hcgSmss⟩ :=
    react (m := m) (a' := a') (x := x) (Rbump nativeClock oldClock rowR) matchedC state sent
      maxBound una fxc noProc traceOld pairNetwork
      (TcpLayerTopDataGeneralGoReactInputs.routes_of_rel baseRel reads list matched) ackSet lifted
      good arrival hf rttValid rttBounded hdata rfl rfl specAckOn specSynOn rfl hackw
      callTime.symm htsHead htv rfl htsOk entryTimes offset hports
  let cg := congOf after
  obtain ⟨hcgIw, hcgSl⟩ := TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
    (p := inc.proto ++ [Event.received x]) (v := cg) hf (by omega)
    (fun hl => fx.recovery.syn_resent_timeout state
      (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc hinit hl)) ⟨rfl, rfl⟩
  have hurgNone : rxUrgentOffset a' inc.proto x = none := by
    unfold rxUrgentOffset rxUrgent
    rw [show x.seg.header.flags.urg = false from specUrgOff]
    rfl
  -- The log after the arrival.
  obtain ⟨traceNew, noPendNew⟩ := TcpLayerTopHandshakeSynSentEstHost.synAck_trace
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m rtt cg none traceOld matched.no_pending_obl noPeer
    phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call hnoLoss entryTimes rfl challenge hloc rfl hports hcap agreedOk receive
    hest hcgIw hcgSl hcgSmss hrttSome hrttNone (fun n hn => by cases hn)
    (fun _ _ uOff hu => by
      change rxUrgentOffset a' inc.proto x = some uOff at hu
      rw [hurgNone] at hu; cases hu)
  obtain ⟨htr', -⟩ :=
    TcpLayerTopHandshakeSynSentAgreed.endpointTraceUntimed_agreed_of_peerSyn_none
      (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
      inc.start.isReopened traceOld matched.no_pending_obl noPeer
  have validNew : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net' 0 a'
      (inc.proto ++ [.received x]) :=
    TcpLayerTopHandshakePreEstRxTrace.validTraceUntimed_snoc_rx (tcpLocalConfigOf config.receive_bytes)
      key net' 0 a' inc.proto x htr'.2.2.2.2.1
      (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj entryTimes) matched.not_ended
      matched.not_awaiting_rst
      (by rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.pendingAbort_agreed a' inc.agreed noProc];
          exact matched.not_pending_abort)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.lastAck_false a' noProc)
      (TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false a' noProc) hports hcap agreedOk
      receive
  -- The new row against the new log.
  have hpow : (65535 * 2 ^ 14 : Nat) = 1073725440 := rfl
  have hle : nxt.val ≤ after.recv.next.val := by
    show nxt.val ≤ after.incarnation.recv.next.val
    rw [o_recv]
  have hedge : after.recv.edge.val - nxt.val ≤ 1073741824 := by
    show after.incarnation.recv.edge.val - nxt.val ≤ _
    rw [o_recv]
    show edge.val - nxt.val ≤ _
    omega
  have hnext : after.recv.next.val = after.recv.irs.val + 1 := by
    show after.incarnation.recv.next.val = after.incarnation.recv.irs.val + 1
    rw [o_recv]
    exact hnxtv
  have hfinR : after.recv.fin = false := by
    show after.incarnation.recv.fin = false
    rw [o_recv]
    exact rfin0
  have heq : after.send.una = after.send.max := by
    show after.incarnation.send.una = after.incarnation.send.max
    rw [hf.send]
    apply UScalar.eq_of_val_eq
    show ack.val = row.send.max.val
    omega
  have htaken : x.taken = true := rfl
  have hlen : x.seg.segLen = 1 := by
    show spec.data.length + (if spec.header.flags.syn then 1 else 0) +
      (if spec.header.flags.fin then 1 else 0) = 1
    rw [specDataNil, specSynOn, specFinOff]
    rfl
  have hws : OptionChoice x.seg.wsValues (decoded.options.window_scale.map (·.val)) := by
    show OptionChoice spec.wsValues _
    rw [wsHead]
    exact choice _
  have hseqb : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hlas : UInt32.ofNat nxt.val = x.seg.header.seq + 1 := by
    show _ = spec.header.seq + 1
    rw [specSeq, hnxtv, hirsv, hc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]
    omega
  have hseqw : x.seg.header.seq = UInt32.ofNat after.recv.irs.val := by
    show spec.header.seq = UInt32.ofNat after.incarnation.recv.irs.val
    rw [o_recv, specSeq]
    show _ = UInt32.ofNat irs.val
    rw [hirsv, hc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_ofNat']
    omega
  have hwin : x.seg.header.window.toNat = sg.window.val := by
    show spec.header.window.toNat = _
    rw [specWindow, UInt16.toNat_ofNat']
    have := sg.window.hBounds
    simp only [UScalar.size_def, UScalarTy.U16_numBits_eq] at this
    omega
  have hflags : x.seg.isEcnSetupSynAck =
      (((sg.flags &&& arrive.ECE) != 0#u8) && !((sg.flags &&& arrive.CWR) != 0#u8)) := by
    show (spec.header.flags.syn && spec.header.flags.ack && spec.header.flags.ece &&
      !spec.header.flags.cwr) = _
    rw [specSynOn, specAckOn, wireEce, wireCwr]
    rfl
  let es : List (CallsEv Msg) := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
    TcpLayerTopHandshakeSynSentEstOut.synAckRest (slotRecordId at_ row) x.t rtt cg
  have hten := TcpLayerTopHandshakeSynSentEstTen.synAck_ten (l' := (l ++ prelude) ++ es)
    (rtt := rtt) (cg := cg) (urg := none) (m := m) matchedC state hs maxEq una
    fxc.ts_bytes_small fxc.ts_bytes_at_le fx.prev_loss_zero fx.ece_clear fx.hold_clear hdata
    (notBefore.rtt_min_floor at_ row slot).2 hf ackVal hle hedge hnext hfinR hkf heq
    ⟨rfl, rfl, rfl⟩ hobs noProc fx.bytes_zero hsa0 hnoLoss hrp hcn fx.contains rfl noPendNew hest
    hacks rfl specAckOn specSynOn htaken hlen rfl rfl callTime.symm hws htsv hlas hseqw hackw hwin
    hflags
  have hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from sg.window).val := by
    unfold peerWindow
    simp only [show x.seg.isSyn = true from specSynOn, ↓reduceIte,
      core.convert.num.FromU64U16.from_val_eq]
    exact hwin
  obtain ⟨-, -, matchedAfter⟩ :=
    TcpLayerTopHandshakeSynSentEstBareRun.synAck_bare_run_rowMatchesInc (es := es) matchedC state
      sent maxBound una early0 rbuf0 rfin0 fx.early_far hwf rttValid rttBounded ackSet lifted good
      accepts noRst synSet roomAll shiftBound hlt hfit arrival bare noProc phaseEq hfin0 hrs rfl
      specAckOn specUrgOff htaken hlen hackw specSeq hw specWindow.symm validNew hest fx.ack_far
      fx.unacked_zero fx.urgent_clear fx.no_owed hten
  -- The row clauses and the row-level half.
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have traceAll : ∀ n, network inc.pair = some n →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key n 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg none) inc.start.isReopened :=
    fun n hn => by rw [pairNetwork] at hn; obtain rfl := Option.some.inj hn; exact traceNew
  have rowClauses := TcpLayerTopHandshakeSynSentEstProcRow.synAck_procRowOk (s' := afterHost)
    reads rows notBefore slot list matched sackCong state fx.early_far oldClock ackSet lifted good
    accepts noRst synSet roomAll rfl hlt hfit arrival bare hdata hobs noProc traceAll matchedAfter
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names
    rw [list] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have out := TcpLayerTopHandshakeSynSentEstOut.synAck_procOut (s' := afterHost)
    (t := r.clock (l ++ prelude) effective) a' reads
    matched.in_names list hstart noProc matched.not_ended (by rw [phaseEq]; decide) hostTimes rfl
    specSynOn ports dispatch
    traceAll clock.symm (fun hcr => matched.our_syns_ws hcr) hf.generation hf.ends (Or.inl hf.state)
    (by
      show after.now.val ≤ _
      rw [clock, hf.now]
      exact callTime.le)
    hf.cold_deferred hf.reports
    (by
      show after.incarnation.retrans.negative_advice_owed = _
      rw [hf.retrans])
    rowClauses
  have repEq : afterHost.reports_owed =
      (base.reports_owed || row.reports.pending || after.reports.pending) := by
    show (after.reports.pending || (row.reports.pending || base.reports_owed)) = _
    cases after.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
  have advEq : afterHost.advice_owed = base.advice_owed := by
    show (row.retrans.negative_advice_owed || base.advice_owed) = _
    cases hadv : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound hadv at_ row slot]
      rfl
    · simp
  obtain ⟨related, atTime, onTime⟩ :=
    TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (b := b) (now := effective) baseRel
      reads rows notBefore due slot fourTuple list matched reading out clockAtMax rfl rfl rfl rfl rfl
      repEq advEq rfl rfl count other atRow
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime⟩

#print axioms arrive_synSent_synAck_bare_of

/-- `arrive_synSent_synAck_bare_of` with the named inputs `SynSentFactsOk`
and `SynAckReactOk`. -/
theorem arrive_synSent_synAck_bare {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckBareGuard mem row decoded bytes)
    (facts : SynSentFactsOk) (react : SynAckReactOk) :
    ArriveObl mem laws config key s l h now b :=
  arrive_synSent_synAck_bare_of rel target state sent quiet controls (fun _ _ => True)
    (fun _ _ hr => hr)
    (fun rel' reads rows slot st sn list matched =>
      ⟨(facts rel' reads rows slot st sn list matched).1,
        (facts rel' reads rows slot st sn list matched).2, trivial⟩)
    (fun _ hm hst sent maxBound una fx noProc htr _ _ ackSet lifted good run _ _ _ hdata ha hact
        hackf _ _ hackw htime htsHead _ _ _ _ _ _ =>
      react hm hst sent maxBound una fx noProc htr ackSet lifted good run hdata ha hact hackf
        hackw htime htsHead)

#print axioms arrive_synSent_synAck_bare

end TcpLayerTopHandshakeSynSentEstArrive
