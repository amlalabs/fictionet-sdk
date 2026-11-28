import TcpLayerTopHandshakeSynSentEstTextCompose
import TcpLayerTopCloseArrivePeerFinGoRow

/-! # SYN-SENT `<SYN,ACK>` with URG: the arrival

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` that
acknowledges our SYN and carries URG continues "at the sixth step under
Section 3.10.7.4": "If the URG bit is set, RCV.UP <- max(RCV.UP,SEG.UP), and
signal the user that the remote side has urgent data if the urgent pointer
(RCV.UP) is in advance of the data consumed." The stream starts at SEG.SEQ + 1,
so the urgent pointer SEG.SEQ + SEG.UP is SEG.UP - 1 octets into it (RFC 6093:
the pointer is to the octet after the urgent data), and nothing is consumed
yet: the user is signalled exactly when SEG.UP is at least 2, with SEG.UP - 1
octets of urgent data (`synAckUrg`).

* `synAckUrgRest`, `synAck_urgProcOut`: the host events after the
  `<SYN,ACK>`'s (its reactions, then the urgent report when one is queued) and
  the `ProcOut` of the arrival, the urgent report the row queued given.
* `SynAckUrgProcRowOk`: named, `SynAckTextProcRowOk` with the urgent report
  (`urg`) in place of none.
* `arrive_synSent_synAck_urgPast`, `urgText_arriveOk`, `urgZero_arriveOk`,
  `urgFinPast_arriveOk`: the `<SYN,ACK>` with URG and no FIN, with text
  (`urgTextLeaf`) or none (`urgZeroLeaf`), or with a FIN at or past the window
  our SYN offered (not taken).
* `arrive_synSent_synAck_urgFinIn`, `urgFinIn_arriveOk`: URG and a FIN inside
  the window, the row to CLOSE-WAIT.
* `synAckTextArriveOk_of_leaves`: `SynAckTextArriveOk` from all six leaves
  (`synAckTextArriveOk_of_urgFin` / `_of_urgFinIn`: with the URG and FIN leaf,
  or its part inside the window, an input; `leafArriveOk_split`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerArrive (ok_inj ofNat32 le32_nat)
open TcpLayerAcceptable (lift_seq_spec ok_of_spec)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc synAckInc_proto synAckInc_agreed)
open TcpLayerTopHandshakeSynSentEstFacts (SynAckRowFacts)
open TcpLayerTopHandshakeSynSentEstFields (synAckSpecAgreed SynSentSnd)
open TcpLayerTopHandshakeSynSentCrossingArrive (crossingRx)
open TcpLayerTopDataGeneralGoReact (reactCall toHostLog_reactCalls)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextUrg

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFacts SynSentFactsOk SynAckReactOk congOf
  withSample synAckSample synAck_tsOkNow synAck_rttmOk recvOk_synAck_rttm)
open TcpLayerTopHandshakeSynSentEstTextArrive (SynWindowOk SynAckTextProcRowOk wire_bit
  localAddress_of_network peerSendMss_default)
open TcpLayerTopHandshakeSynSentEstTextCompose (SynSentSynAckLeafGuard SynAckLeafArriveOk
  urgTextLeaf urgZeroLeaf urgFinLeaf)

/-! ## The urgent report of a `<SYN,ACK>` -/

/-- The urgent report a `<SYN,ACK>` with URG and urgent field `u` queues: the
`u - 1` octets of urgent data when the pointer is past the first octet of the
stream (`u ≥ 2`), none otherwise (RFC 9293 section 3.10.7.4, sixth check). -/
def synAckUrg (u : Nat) : Option Nat := if 2 ≤ u then some (u - 1) else none

theorem synAckUrg_none {u : Nat} (h : synAckUrg u = none) : u < 2 := by
  unfold synAckUrg at h
  split at h
  · cases h
  · omega

theorem synAckUrg_some {u n : Nat} (h : synAckUrg u = some n) : 2 ≤ u ∧ n = u - 1 := by
  unfold synAckUrg at h
  split at h
  · exact ⟨by omega, (Option.some.inj h).symm⟩
  · cases h

/-- No FIN of the peer's is in a log that processed no segment. -/
theorem peerFinSeq_noProc (a : Agreed) {p : List Event} (hnp : NoProc p) :
    peerFinSeq a p = none := by
  unfold peerFinSeq; rw [receiveState_none_of_noProc a p hnp]; rfl

/-- No urgent pointer is received in a log that processed no segment. -/
theorem rcvUpOffset_noProc (a : Agreed) {p : List Event} (hnp : NoProc p) :
    rcvUpOffset a p = none := by
  unfold rcvUpOffset
  apply TcpLayerTopHandshakeSynSentEstKept.foldl_keep
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
  cases e with
  | received r =>
    have hb : (r.d.action == .process) = false :=
      beq_false_of_ne (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
    simp [hb]
  | _ => rfl

/-- The urgent pointer of a `<SYN,ACK>` with URG that is the first segment
processed, as a stream offset: SEG.UP - 1 octets past SEG.SEQ + 1, 0 for a
pointer at or before it (RFC 9293 section 3.10.7.3). -/
theorem rxUrgentOffset_synSent {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hph : phase a' p = .synSent) (hurg : x.seg.header.flags.urg = true) :
    rxUrgentOffset a' p x = some (x.seg.header.urgent.toNat - 1) := by
  have hrd : rcvdData a' p = 0 := TcpLayerTopHandshakeSynSentEstTextRecv.rcvdData_noProc a' hnp
  have hs := x.seg.header.seq.toNat_lt
  have hU := x.seg.header.urgent.toNat_lt
  unfold rxUrgentOffset rxUrgent
  simp only [hurg, ↓reduceIte, hph, beq_self_eq_true, hrd, Nat.zero_add]
  by_cases h0 : x.seg.header.urgent.toNat = 0
  · have hle : le32 (x.seg.header.seq + 1)
        (x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat) = false := by
      rw [h0]
      simpa using TcpLayerTopDataProcPos.le32_succ_self_false x.seg.header.seq
    rw [hle, h0]
    simp
  · have hle : le32 (x.seg.header.seq + 1)
        (x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat) = true := by
      rw [le32_nat, decide_eq_true_eq]
      simp only [UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
      omega
    rw [hle]
    simp only [↓reduceIte, Option.some.injEq]
    rw [UInt32.toNat_sub]
    simp only [UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
    omega

/-- `synAck_trace`'s urgent premises for the report `synAckUrg` of a
`<SYN,ACK>` with URG that is the first segment processed: the report is owed
exactly when the pointer is past the (empty) consumed data. -/
theorem synAckUrg_trace {a' : Agreed} {tr : List (Entry Msg)} {x : Rx}
    (hnp : NoProc (proj tr)) (hph : phase a' (proj tr) = .synSent)
    (hrs : receivedStream tr = []) (hurg : x.seg.header.flags.urg = true) :
    (∀ n, synAckUrg x.seg.header.urgent.toNat = some n →
      (peerFinSeq a' (proj tr)).isNone = true ∧
      let consumed := (receivedStream tr).length
      ∃ uOff, rxUrgentOffset a' (proj tr) x = some uOff ∧ consumed < uOff ∧
        (match rcvUpOffset a' (proj tr) with
         | none => true
         | some v => decide (v ≤ consumed) || decide (v < uOff)) = true ∧
        n = uOff - consumed) ∧
    (synAckUrg x.seg.header.urgent.toNat = none →
      (peerFinSeq a' (proj tr)).isNone = true →
      let consumed := (receivedStream tr).length
      ∀ uOff, rxUrgentOffset a' (proj tr) x = some uOff → consumed < uOff →
      (match rcvUpOffset a' (proj tr) with
       | none => true
       | some v => decide (v ≤ consumed) || decide (v < uOff)) = false) := by
  have hoff := rxUrgentOffset_synSent hnp hph hurg
  have hup := rcvUpOffset_noProc a' hnp
  have hpf : (peerFinSeq a' (proj tr)).isNone = true := by rw [peerFinSeq_noProc a' hnp]; rfl
  refine ⟨fun n hn => ⟨hpf, ?_⟩, fun hn _ => ?_⟩
  · obtain ⟨h2, rfl⟩ := synAckUrg_some hn
    dsimp only
    rw [hrs]
    refine ⟨_, hoff, by simp only [List.length_nil]; omega, by rw [hup], by simp⟩
  · have h2 := synAckUrg_none hn
    dsimp only
    rw [hrs]
    intro uOff hu hlt
    rw [hoff] at hu
    obtain rfl := Option.some.inj hu
    simp only [List.length_nil] at hlt
    omega

/-! ## The host events after the `<SYN,ACK>` and its `ProcOut` -/

/-- The host events after the `<SYN,ACK>`'s on record `nm`: its reactions,
then the urgent report `urg` when one is queued. -/
def synAckUrgRest (nm t : Nat) (rtt : Option Nat) (cg : CongestionVars) (urg : Option Nat) :
    List (CallsEv Msg) :=
  (estTail Msg t rtt cg none).map (reactCall nm) ++
    (match urg with | none => [] | some n => [.queueReport nm t (.urgent n)])

theorem toHostLog_synAckUrgRest (nm t : Nat) (rtt : Option Nat) (cg : CongestionVars)
    (urg : Option Nat) :
    toHostLog (synAckUrgRest nm t rtt cg urg) = (estTail Msg t rtt cg urg).map fun e =>
      HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e) := by
  unfold synAckUrgRest
  rw [toHostLog_append, toHostLog_reactCalls]
  cases rtt <;> cases urg <;>
    simp [estTail, toHostLog, TcpLayerTopDataGeneralGoReads.reactTag]

/-- Named: `SynAckTextProcRowOk` for the record that also takes the urgent
report `urg` the run queued (`hrepNone`, `hrepSome`). -/
def SynAckUrgProcRowOk : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {ack : U64} {rep : arrive.Reply} {dataRtt : fictionet_core.rtt.Tcp}
    {urg : Option Nat}
    -- the relation before the arrival, at the SYN-SENT row's slot
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hsack : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hst : row.state = .SynSent)
    (far : row.incarnation.recv_cold.early_fin = seq.FAR)
    (hclock : row.now.val ≤ clock.val)
    -- the native run on the row at the arrival's clock
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq row.send.una seg.ack = ok ack)
    (good : ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { { row with now := clock } with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (hshift : shift = row.agreed.receive_shift)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } mss ws sack seg bytes
      shift = ok (rep, after))
    (htextual : TcpLayerTopHandshakeSynSentEstText.Textual seg = true)
    -- the urgent report the run queued, if any (RFC 9293 section 3.10.7.4, sixth check)
    (hrepNone : urg = none → after.reports = row.reports)
    (hrepSome : ∀ n, urg = some n →
      after.reports =
        { row.reports with
          urgent := true, urgent_remaining := after.reports.urgent_remaining, pending := true } ∧
      after.reports.urgent_remaining.val = n)
    -- the estimator: `begin_data` (RFC 6298 section 5.7), then the ACK's sample if any
    (hdata : fictionet_core.rtt.Tcp.begin_data row.incarnation.rtt = ok dataRtt)
    (hobs : (rtt = none ∧ after.rtt = dataRtt) ∨
      ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
        (valid : (RttProofs.config row.incarnation.rtt_config).Valid),
        rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
        RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
          ⟨RttProofs.config row.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs)
    -- the log before and after the arrival
    (hnp : NoProc inc.proto)
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg urg) inc.start.isReopened)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg)
      (slotRecordId at_ row) after (synAckInc inc a' x m rtt cg urg)),
    ProcRowOk mem laws config key s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg)
      at_ after (synAckInc inc a' x m rtt cg urg)

/-- The `ProcOut` of a processed `<SYN,ACK>` on a SYN-SENT row's record, the
urgent report `urg` queued after the reactions (RFC 9293 section 3.10.7.4,
sixth check); `synAck_procOut` with the report. -/
theorem synAck_urgProcOut {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars} {urg : Option Nat}
    (a' : Agreed)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hnm : slotRecordId at_ row ∈ names (toHostLog l))
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hstart : inc.start = .fresh ∨ inc.start = .listen)
    (hnp : NoProc inc.proto)
    (hend : ended inc.proto = false)
    (hph : phase inc.agreed inc.proto ≠ .start)
    (htime : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg urg) inc.start.isReopened)
    (hxt : x.t = t)
    (hours : crossingSyns inc.proto = false →
      ∀ s1 ∈ ourSyns inc.proto, ∀ s2 ∈ ourSyns inc.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hgen : after.generation = row.generation) (hends : after.ends = row.ends)
    (hstate : after.state = .Established ∨ after.state = .CloseWait) (hnow : after.now.val ≤ t)
    (hdeferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrepNone : urg = none → after.reports = row.reports)
    (hrepSome : ∀ n, urg = some n →
      after.reports =
        { row.reports with
          urgent := true, urgent_remaining := after.reports.urgent_remaining, pending := true } ∧
      after.reports.urgent_remaining.val = n)
    (hadvice : after.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (hok : ProcRowOk mem laws config key s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg)
      at_ after (synAckInc inc a' x m rtt cg urg)) :
    TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l t at_ row after init inc x m
      (synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg) (synAckInc inc a' x m rtt cg urg)
      urg where
  time := hxt
  rest_internal := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
      refine Or.inl ⟨en, rfl,
        (TcpLayerTopHandshakeSynSentEstHost.estTail_react x.t rtt cg none en hen).2, ?_⟩
      cases rtt <;> simp only [estTail, List.nil_append, List.append_nil, List.cons_append,
        List.mem_cons, List.not_mem_nil, or_false] at hen
      · subst hen; exact Or.inr (Or.inl ⟨_, _, rfl⟩)
      · rcases hen with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
    · cases urg with
      | none => cases he
      | some n =>
        obtain rfl := List.mem_singleton.mp he
        exact Or.inr (Or.inl ⟨_, rfl⟩)
  rest_reports := by
    intro e he r hr
    rcases List.mem_append.mp he with he | he
    · obtain ⟨en, -, rfl⟩ := List.mem_map.mp he
      exact absurd hr TcpLayerTopDataGeneralGoReact.reactCall_not_report
    · cases urg with
      | none => cases he
      | some n =>
        obtain rfl := List.mem_singleton.mp he
        cases hr
        exact ⟨n, rfl, rfl⟩
  rest_urgent := by
    intro n hn
    subst hn
    cases rtt <;> simp [synAckUrgRest, estTail, reactCall]
  reads := TcpLayerTopHandshakeSynSentEstHost.synAck_hostReads a' hR hnm hcs hstart hnp hend hph
    htime hact (toHostLog_synAckUrgRest _ _ _ _ _) hfits hdispatch htr
  carried := rfl
  syns := by
    rw [synAckInc_proto]
    exact TcpLayerTopHandshakeSynSentCrossingStep.crossing_syns hnp x hact hsyn hours
  acks := fun _ => by
    rw [synAckInc_proto, synAckInc_agreed]
    obtain ⟨hdeadlines, hsent⟩ := TcpLayerTopHandshakeSynSentCrossingStep.crossing_acks _ _ _ hnp x t hxt
    exact ⟨hdeadlines, fun idx r hi hn hle => Or.inl (hsent idx r hi hn hle)⟩
  gen := hgen
  ends := hends
  not_closed := by rcases hstate with h | h <;> rw [h] <;> intro h' <;> cases h'
  not_listen := by rcases hstate with h | h <;> rw [h] <;> intro h' <;> cases h'
  now_le := hnow
  deferred := hdeferred
  reports_none := fun hn => by
    have h := hrepNone hn
    exact ⟨by rw [h], by unfold rowPendingReports; rw [h]⟩
  reports_some := fun n hn => by
    obtain ⟨h1, h2⟩ := hrepSome n hn
    unfold TcpLayerTopDataGeneralGo.UrgentSet
    exact ⟨by rw [h1], by rw [h1], by rw [h1], by rw [h1], by rw [h1], by rw [h1], h2⟩
  advice := hadvice
  ok := hok

/-! ## URG, and no FIN or a FIN at or past the window -/

/-- URG, and no FIN or a FIN at or past the window `win`, text or none:
`urgTextLeaf`, `urgZeroLeaf` and `urgFinLeaf` with `win ≤ text`. -/
def urgPastLeaf (win : Nat) (sg : arrive.Seg) : Prop :=
  ((sg.flags &&& arrive.URG) != 0#u8) = true ∧
  (((sg.flags &&& arrive.FIN) != 0#u8) = false ∨ win ≤ sg.text.val)

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN,ACK>` that
acknowledges it and carries URG, and no FIN or a FIN at or past the window our
SYN offered, with text or none (RFC 9293 section 3.10.7.3, first, second and
fourth checks, then section 3.10.7.4, sixth and seventh checks; the eighth
holds for a FIN in the window, so this one is not taken): the row moves to
ESTABLISHED with RCV.UP at SEG.SEQ + SEG.UP, the user signalled of SEG.UP - 1
octets of urgent data when SEG.UP is at least 2, and the text queued; the record's log takes the processed arrival, its
reactions and the urgent report. `facts`, `react`, `synw` and `procRow` are
the named inputs. -/
theorem arrive_synSent_synAck_urgPast_records {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads0 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs)
    (rows0 : RowsInv mem laws config key s cs l) (notBefore0 : NotBeforeInv mem laws s cs l)
    (due0 : DueInv mem laws s cs l) (records0 : TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckLeafGuard mem row decoded bytes
        (urgPastLeaf (min ((bufLaw laws).view row.recv_buffer.storage).length 65535)))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b := by
  refine TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records rel reads0
    rows0 notBefore0 due0 target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel reads rows notBefore due carry clock selected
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
  have records := carry records0
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, len65, off5, dataFits, _⟩ :=
    TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, atEq, textEq, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, positive⟩, textAll⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at ackSet noRst synSet
  obtain ⟨urgSet, finOk⟩ := textAll sg segment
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
  have specAckOn : spec.header.flags.ack = true := wireAck.trans ackSet
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
  have specUrgOn : spec.header.flags.urg = true := wireUrg.trans urgSet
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
  have hwf := (rows.slot_wf at_ row slot).1
  obtain ⟨fx, sackCong⟩ := facts baseRel reads rows records slot state sent list matched
  have rowR : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row inc :=
    (records at_ row slot).last inc (by rw [list]; simp)
  obtain ⟨syn, hlastSyn, hsynWin⟩ := synw baseRel reads rows slot state sent list matched
  have hlt : sg.text.val < 4294967296 := by rw [textEq]; omega
  have htext65 : sg.text.val < 65535 := by rw [textEq]; omega
  have hfit : sg.at.val + sg.text.val ≤ bytes.length := by rw [atEq, textEq]; omega
  have textual : TcpLayerTopHandshakeSynSentEstText.Textual sg = true := by
    unfold TcpLayerTopHandshakeSynSentEstText.Textual
    simp [urgSet]
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    TcpLayerTopHandshakeSynSentEstText.take_general_synSent_synAck_text mem laws (bufLaw laws)
      (runsLaw laws) base net bytes sy ce effective decode segment notIgnored nativeFind slot state
      sent clockAtMax oldClock quietAtClock far unaLimit ackSet lifted good accepts noRst synSet room
      positive shiftBound rttValid rttBounded rfin0 early0 fx.early_far hwf hlt hfit textual
  -- The SYN-SENT row facts and log facts.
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
  have hshiftC : row.agreed.receive_shift.val =
      tcpShiftFor ((bufLaw laws).view c.recv_buffer.storage).length :=
    shiftWanted.trans (rows.rx_shift_eq at_ row slot).symm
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
  let cg := congOf after
  let urg := synAckUrg sg.urgent.val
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
  -- The segment as the log reads it.
  have hdlen : x.seg.data.length = sg.text.val := textLen.symm
  obtain ⟨-, -, hdataX, hurgw⟩ :=
    TcpLayerTopDataGeneralGo.segRel_of_take decode segment received optionsRep
  have hwin : x.seg.header.window.toNat = sg.window.val := by
    show spec.header.window.toNat = _
    rw [specWindow, UInt16.toNat_ofNat']
    have := sg.window.hBounds
    simp only [UScalar.size_def, UScalarTy.U16_numBits_eq] at this
    omega
  have hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from sg.window).val := by
    unfold peerWindow
    simp only [show x.seg.isSyn = true from specSynOn, ↓reduceIte,
      core.convert.num.FromU64U16.from_val_eq]
    exact hwin
  have hseqx : x.seg.header.seq = UInt32.ofNat sg.seq.val := specSeq
  have hurgx : x.seg.header.urgent.toNat = sg.urgent.val := hurgw
  -- No FIN, or a FIN at or past the window.
  have finOkX : (((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ x.seg.header.flags.fin = false) ∨
      (((sg.flags &&& arrive.FIN) != 0#u8) = true ∧ x.seg.header.flags.fin = true ∧
        min ((bufLaw laws).view c.recv_buffer.storage).length 65535 ≤ sg.text.val) := by
    cases hfb : ((sg.flags &&& arrive.FIN) != 0#u8)
    · exact Or.inl ⟨rfl, wireFin.trans hfb⟩
    · rcases finOk with hf0 | hout
      · rw [hfb] at hf0; cases hf0
      · exact Or.inr ⟨rfl, wireFin.trans hfb, hout⟩
  -- The native row, and its match against the new log given the nine fields.
  obtain ⟨-, stateA, offered, irs, nxt, ours, smss, cgN, rttN, kact, hf, hirsv, hnxtv, hnextO, hedge,
      hcongA, hrttA, textRun, nextLim, repBig, repSmall, hsmss, hfinO, hsendK, hscK, hagK, hkaK,
      hprK, hecnK, hchK, hpaK, hkarnK, hlsK, hsackK, hendsK, hnowK, hretK, hfinA, matchedOf⟩ :=
    TcpLayerTopHandshakeSynSentEstTextRun.synAck_urg_run_rowMatchesInc (lwB := bufLaw laws)
      (lwE := runsLaw laws) (l := l ++ prelude) (m := m)
      (urg := urg) matchedC state sent maxBound una early0 rbuf0 rfin0 fx.early_far hwf rttValid
      rttBounded ackSet lifted good accepts noRst synSet roomAll shiftBound hshiftC hfit arrival
      urgSet finOkX htext65 noProc phaseEq hfin0 hrs hsa0 ⟨syn, hlastSyn, hsynWin⟩ rfl
      specAckOn specUrgOn hurgx specSynOn rfl rfl hdlen hdataX hackw hseqx hw
      specWindow.symm validNew hest fx.ack_far fx.unacked_zero fx.urgent_clear fx.no_owed
  obtain ⟨rtt, hobs, hrttSome, hrttNone, hcgSmss⟩ :=
    react (m := m) (a' := a') (x := x) (after := offered)
      (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rowR) matchedC state
      sent maxBound una fxc noProc traceOld pairNetwork
      (TcpLayerTopDataGeneralGoReactInputs.routes_of_rel baseRel reads list matched) ackSet lifted
      good hf rttValid rttBounded hdata rfl rfl specAckOn specSynOn rfl hackw callTime.symm htsHead
      htv rfl htsOk entryTimes offset hports
  have hrttK : after.rtt = offered.rtt := hrttA
  have hcongK : after.congestion = offered.congestion := hcongA
  rw [← hrttK] at hobs
  rw [← hcongK] at hcgSmss
  let es : List (CallsEv Msg) := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
    synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg
  obtain ⟨hcgIw, hcgSl⟩ := TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
    (p := inc.proto ++ [Event.received x]) (v := cg) hf (by omega)
    (fun hl => fx.recovery.syn_resent_timeout state
      (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc hinit hl))
    ⟨by show after.incarnation.congestion.cwnd.val = _; rw [hcongA],
      by show after.incarnation.congestion.mss.val = _; rw [hcongA]⟩
  -- The urgent report (RFC 9293 section 3.10.7.4, sixth check).
  have phaseA : phase a' (proj (entries inc.log)) = .synSent := by
    show phase a' inc.proto = .synSent
    rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' noProc]
    exact phaseEq
  have urgFacts := synAckUrg_trace (a' := a') (x := x) noProcE phaseA hrs specUrgOn
  rw [hurgx] at urgFacts
  -- The log after the arrival.
  obtain ⟨traceNew, noPendNew⟩ := TcpLayerTopHandshakeSynSentEstHost.synAck_trace
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m rtt cg urg traceOld matched.no_pending_obl noPeer
    phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call hnoLoss entryTimes rfl rfl challenge hloc rfl hports hcap agreedOk receive
    hest hcgIw hcgSl hcgSmss hrttSome hrttNone urgFacts.1 urgFacts.2
  -- The new row against the new log.
  have hle : nxt.val ≤ offered.recv.next.val := le_of_eq (by rw [hnextO])
  have heq : offered.send.una = offered.send.max := by
    show offered.incarnation.send.una = offered.incarnation.send.max
    rw [hf.send]
    apply UScalar.eq_of_val_eq
    show ack.val = row.send.max.val
    omega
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
  have hflags : x.seg.isEcnSetupSynAck =
      (((sg.flags &&& arrive.ECE) != 0#u8) && !((sg.flags &&& arrive.CWR) != 0#u8)) := by
    show (spec.header.flags.syn && spec.header.flags.ack && spec.header.flags.ece &&
      !spec.header.flags.cwr) = _
    rw [specSynOn, specAckOn, wireEce, wireCwr]
    rfl
  have hrttA' : after.rtt = offered.rtt := hrttA
  have hobsO := hobs
  rw [hrttA'] at hobsO
  have hnine := TcpLayerTopHandshakeSynSentEstTextRun.synAck_nine (l' := (l ++ prelude) ++ es)
    (rtt := rtt) (cg := cg) (urg := urg) (m := m) matchedC state hs maxEq una
    fxc.ts_bytes_small fxc.ts_bytes_at_le fx.prev_loss_zero fx.ece_clear fx.hold_clear hdata
    (notBefore.rtt_min_floor at_ row slot).2 hf ackVal hle hedge heq
    ⟨by show after.incarnation.congestion.cwnd.val = _; rw [hcongA],
      by show after.incarnation.congestion.ssthresh.val = _; rw [hcongA],
      by show after.incarnation.congestion.mss.val = _; rw [hcongA]⟩
    hobsO noProc fx.bytes_zero hnoLoss hrp hcn fx.contains rfl noPendNew hest
    hacks rfl specAckOn specSynOn rfl callTime.symm hws htsv hlas hackw hwin hflags
  have matchedAfter := matchedOf hnine
  -- The host fields `arrive_text` keeps, and the urgent report it queued.
  obtain ⟨frame, -⟩ := TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host _ _ _ _ textRun
    (by show TcpLayerTopCloseArrivePeerFinGoRow.Synced offered.incarnation.state = true
        rw [hf.state]; rfl) nextLim
  have repNone : urg = none → after.reports = row.reports := fun hn => repSmall (synAckUrg_none hn)
  have repSome : ∀ n, urg = some n →
      after.reports =
        { row.reports with
          urgent := true, urgent_remaining := after.reports.urgent_remaining, pending := true } ∧
      after.reports.urgent_remaining.val = n := by
    intro n hn
    obtain ⟨h2, rfl⟩ := synAckUrg_some hn
    exact repBig h2
  -- The row clauses and the row-level half.
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have traceAll : ∀ n, network inc.pair = some n →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key n 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg urg) inc.start.isReopened :=
    fun n hn => by rw [pairNetwork] at hn; obtain rfl := Option.some.inj hn; exact traceNew
  have rowClauses := procRow (s' := afterHost)
    reads rows notBefore slot list matched sackCong state fx.early_far oldClock ackSet lifted good
    accepts noRst synSet roomAll rfl hlt hfit arrival textual repNone repSome hdata hobs noProc
    traceAll matchedAfter
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names
    rw [list] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have out := synAck_urgProcOut (s' := afterHost)
    (t := r.clock (l ++ prelude) effective) a' reads
    matched.in_names list hstart noProc matched.not_ended (by rw [phaseEq]; decide) hostTimes rfl
    specSynOn ports dispatch
    traceAll clock.symm (fun hcr => matched.our_syns_ws hcr) (frame.generation.trans hf.generation)
    (frame.ends.trans hf.ends) (Or.inl stateA)
    (by
      rw [frame.clock]
      show offered.now.val ≤ _
      rw [clock, hf.now]
      exact callTime.le)
    (frame.deferred.trans hf.cold_deferred) repNone repSome
    (frame.advice.trans (by
      show offered.incarnation.retrans.negative_advice_owed = _
      rw [hf.retrans]))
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
  obtain ⟨related, atTime, onTime, records⟩ :=
    TcpLayerTopHandshakeSynSentEstArriveRecords.arrive_process_step_records_of_out (b := b)
      (now := effective) baseRel reads rows notBefore due slot fourTuple list matched reading out
      clockAtMax rfl rfl rfl rfl rfl repEq advEq rfl rfl count other atRow
      (fun rr => TcpLayerTopHandshakeSynSentEstArriveRecords.rowRecords_of_text_taken
        (TcpLayerTopHandshakeSynSentEstRecords.rowRecords_synAck
          (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state hs
          maxEq una noProc hf ackVal hsmss rfl specAckOn specSynOn hackw hacks hflags oursNe hfinO
          (TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync (l' := l ++ prelude)
            (m := m) (cg := cg) (urg := urg) matchedC state noProc hest hdata
            (notBefore.rtt_min_floor at_ row slot).2 fx.contains hobsO).2)
        hf.state (Or.inl stateA) hsendK hcongK hretK hscK hagK hendsK hkaK hprK hecnK hnowK
        hchK hpaK hkarnK hrttK hlsK hsackK (TcpLayerTopRowReads.finAckOwed_of_not_fin hfinA)
          (TcpLayerTopHandshakeSynSentEstRecords.synAckInc_no_synAck
            (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state
            maxEq noProc specAckOn rfl))
      (TcpLayerTopRowsInvPlus.ReopenKept.of_not_synReceived (by
        rw [stateA]; intro e'; cases e'))
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, records⟩

#print axioms arrive_synSent_synAck_urgPast_records

/-- `arrive_synSent_synAck_urgPast_records` at the carried relation's witness. -/
theorem arrive_synSent_synAck_urgPast {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckLeafGuard mem row decoded bytes
        (urgPastLeaf (min ((bufLaw laws).view row.recv_buffer.storage).length 65535)))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveObl_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_urgPast_records H.toRel reads rows notBefore due records target
        state sent quiet controls facts react synw procRow

#print axioms arrive_synSent_synAck_urgPast

/-- `arrive_synSent_synAck_urgPast_records` at the carried relation's witness, its records step carrying the
relation. -/
theorem arrive_synSent_synAck_urgPast_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckLeafGuard mem row decoded bytes
        (urgPastLeaf (min ((bufLaw laws).view row.recv_buffer.storage).length 65535)))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) :
    TcpLayerTopRowsInvPlus.ArriveOblPlus mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveOblPlus_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_urgPast_records H.toRel reads rows notBefore due records target
        state sent quiet controls facts react synw procRow

#print axioms arrive_synSent_synAck_urgPast_plus

/-- `arrive_synSent_synAck_urgPast` as the arrival of a leaf inside
`urgPastLeaf`. -/
theorem urgPast_arriveOk_of {P : Nat → arrive.Seg → Prop}
    (sub : ∀ win sg, P win sg → urgPastLeaf win sg)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) : SynAckLeafArriveOk P :=
  fun rel target state sent quiet controls =>
    arrive_synSent_synAck_urgPast rel target state sent quiet
      (fun hb ha hn hd hdec => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
        exact ⟨g1, g2, g3, g4, g5, fun sg hsg => sub _ sg (g6 sg hsg)⟩)
      facts react synw procRow

/-- The `<SYN,ACK>` with URG, text and no FIN. -/
theorem urgText_arriveOk (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) : SynAckLeafArriveOk urgTextLeaf :=
  urgPast_arriveOk_of (fun _ _ h => ⟨h.1, Or.inl h.2.1⟩) facts react synw procRow

/-- The `<SYN,ACK>` with URG, no text and no FIN. -/
theorem urgZero_arriveOk (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) : SynAckLeafArriveOk urgZeroLeaf :=
  urgPast_arriveOk_of (fun _ _ h => ⟨h.1, Or.inl h.2.1⟩) facts react synw procRow

/-- The `<SYN,ACK>` with URG and a FIN at or past the window: the FIN is not
taken. -/
theorem urgFinPast_arriveOk (facts : SynSentFactsOk) (react : SynAckReactOk)
    (synw : SynWindowOk) (procRow : SynAckUrgProcRowOk) :
    SynAckLeafArriveOk (fun win sg => urgFinLeaf win sg ∧ win ≤ sg.text.val) :=
  urgPast_arriveOk_of (P := fun win sg => urgFinLeaf win sg ∧ win ≤ sg.text.val)
    (fun _ _ h => ⟨h.1.1, Or.inr h.2⟩) facts react synw procRow

/-! ## URG and a FIN inside the window -/

/-- URG and a FIN, the text and the FIN inside the window `win`. -/
def urgFinInLeaf (win : Nat) (sg : arrive.Seg) : Prop :=
  ((sg.flags &&& arrive.URG) != 0#u8) = true ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = true ∧
  sg.text.val < win

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN,ACK>` that
acknowledges it and carries URG and a FIN, its text and FIN inside the window
our SYN offered (RFC 9293 section 3.10.7.3, first, second and fourth checks,
then section 3.10.7.4, sixth to eighth checks): RCV.UP moves to SEG.SEQ +
SEG.UP and the user is signalled of SEG.UP - 1 octets of urgent data when
SEG.UP is at least 2, the text is queued, the FIN taken, and the row moves to
CLOSE-WAIT; the record's log takes the processed arrival, its reactions and
the urgent report. `facts`, `react`, `synw` and `procRow` are the named
inputs. -/
theorem arrive_synSent_synAck_urgFinIn_records {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h)
    (reads0 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs)
    (rows0 : RowsInv mem laws config key s cs l) (notBefore0 : NotBeforeInv mem laws s cs l)
    (due0 : DueInv mem laws s cs l) (records0 : TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckLeafGuard mem row decoded bytes
        (urgFinInLeaf (min ((bufLaw laws).view row.recv_buffer.storage).length 65535)))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b := by
  refine TcpLayerTopDataPhaseSelectPlus.arrive_selected_of_general_step_unicast_records rel reads0
    rows0 notBefore0 due0 target ?_
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel reads rows notBefore due carry clock selected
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
  have records := carry records0
  obtain ⟨inc, last, matched, _⟩ :=
    TcpLayerTopHandshakeArriveDispatch.slot_tcb_inc rows slot fourTuple
  obtain ⟨init, list⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨_, len65, off5, dataFits, _⟩ :=
    TcpLayerTopDataTake.decode_received_ok_bounds net bytes decoded decode
  obtain ⟨sg, segment, _, ackBits, flags, _, _, atEq, textEq, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨ackSet, noRst, synSet, goodAll, ⟨v, room0, positive⟩, textAll⟩ :=
    controls hb addresses netRead datagram decode
  rw [← flags] at ackSet noRst synSet
  obtain ⟨urgSet, finSet, hfinIn⟩ := textAll sg segment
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
  have specAckOn : spec.header.flags.ack = true := wireAck.trans ackSet
  have specRstOff : spec.header.flags.rst = false := wireRst.trans noRst
  have specSynOn : spec.header.flags.syn = true := wireSyn.trans synSet
  have specUrgOn : spec.header.flags.urg = true := wireUrg.trans urgSet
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
  have hwf := (rows.slot_wf at_ row slot).1
  obtain ⟨fx, sackCong⟩ := facts baseRel reads rows records slot state sent list matched
  have rowR : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row inc :=
    (records at_ row slot).last inc (by rw [list]; simp)
  obtain ⟨syn, hlastSyn, hsynWin⟩ := synw baseRel reads rows slot state sent list matched
  have hlt : sg.text.val < 4294967296 := by rw [textEq]; omega
  have htext65 : sg.text.val < 65535 := by omega
  have hfit : sg.at.val + sg.text.val ≤ bytes.length := by rw [atEq, textEq]; omega
  have textual : TcpLayerTopHandshakeSynSentEstText.Textual sg = true := by
    unfold TcpLayerTopHandshakeSynSentEstText.Textual
    simp [finSet]
  have specFinOn : spec.header.flags.fin = true := wireFin.trans finSet
  obtain ⟨after, rowsFinal, arrival, take, count, atRow, other⟩ :=
    TcpLayerTopHandshakeSynSentEstText.take_general_synSent_synAck_text mem laws (bufLaw laws)
      (runsLaw laws) base net bytes sy ce effective decode segment notIgnored nativeFind slot state
      sent clockAtMax oldClock quietAtClock far unaLimit ackSet lifted good accepts noRst synSet room
      positive shiftBound rttValid rttBounded rfin0 early0 fx.early_far hwf hlt hfit textual
  -- The SYN-SENT row facts and log facts.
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
  -- The native row and its match.
  have hshiftC : row.agreed.receive_shift.val =
      tcpShiftFor ((bufLaw laws).view c.recv_buffer.storage).length :=
    shiftWanted.trans (rows.rx_shift_eq at_ row slot).symm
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
  let cg := congOf after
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
  -- No CLOSE and no FIN of ours before the `<SYN,ACK>`.
  have finNone : row.send.fin = .None :=
    TcpLayerTopHandshakeSynSentDropRow.fin_none_of_synSent state matched
      traceOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      traceOld.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have noClose : ∀ t, Event.closeRequested t ∉ inc.proto := by
    apply matched.no_close_requested_of_fin_none fourTuple finNone
    intro t wire
    have record := reads.1 _ matched.in_names
    obtain ⟨tag, member, shape⟩ := TcpLayerTopHandshakeHostLog.wire_close_origin record
      (List.mem_of_getLast? last) wire
    exact baseRel.no_wire_close _ tag t (TcpLayerTopRecoverable.mem_subLog member) shape
  have hac : activeClose a' (inc.proto ++ [.received x]) = false := by
    rw [TcpLayerTopCloseArriveRfc.activeClose_snoc_received]
    exact TcpLayerTopCloseArriveRfc.activeClose_false_of_ourFinSeq_none a' inc.proto hfin0 noClose
  have htaken : x.taken = true := rfl
  have hws : OptionChoice x.seg.wsValues (decoded.options.window_scale.map (·.val)) := by
    show OptionChoice spec.wsValues _
    rw [wsHead]
    exact choice _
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
  have hdlen : x.seg.data.length = sg.text.val := textLen.symm
  obtain ⟨-, -, hdataX, hurgw⟩ :=
    TcpLayerTopDataGeneralGo.segRel_of_take decode segment received optionsRep
  have hurgx : x.seg.header.urgent.toNat = sg.urgent.val := hurgw
  have hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from sg.window).val := by
    unfold peerWindow
    simp only [show x.seg.isSyn = true from specSynOn, ↓reduceIte,
      core.convert.num.FromU64U16.from_val_eq]
    exact hwin
  let urg := synAckUrg sg.urgent.val
  obtain ⟨-, closeWait, offered, irs, nxt, ours, smss, cgN, rttN, kact, hf, hirsv, hnxtv, hnextO,
      hedgeO, hcongA, hrttA, textRun, nextLim, repBig, repSmall, hsmss, hfinO, hsendK, hscK, hagK,
      hkaK, hprK, hecnK, hchK, hpaK, hkarnK, hlsK, hsackK, hendsK, hnowK, hretK, haoK, matchOf⟩ :=
    TcpLayerTopHandshakeSynSentEstTextRun.synAck_urgFin_run_rowMatchesInc (lwB := bufLaw laws)
      (lwE := runsLaw laws) (l := l ++ prelude) (m := m)
      (urg := urg) (x := x) (a' := a')
      matchedC state sent maxBound una early0 rbuf0 rfin0 fx.early_far hwf rttValid rttBounded
      ackSet lifted good accepts noRst synSet roomAll shiftBound hshiftC hfit arrival urgSet
      finSet htext65 hfinIn noProc phaseEq hfin0 hrs hsa0 hac ⟨syn, hlastSyn, hsynWin⟩ rfl
      specAckOn specSynOn specFinOn htaken rfl hdlen (fun j hj => hdataX j hj) hackw specSeq hw
      specWindow.symm validNew hest fx.ack_far fx.unacked_zero fx.urgent_clear fx.no_owed
  obtain ⟨rtt, hobs, hrttSome, hrttNone, hcgSmss⟩ :=
    react (m := m) (a' := a') (x := x) (after := offered)
      (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rowR) matchedC state
      sent maxBound una fxc noProc traceOld pairNetwork
      (TcpLayerTopDataGeneralGoReactInputs.routes_of_rel baseRel reads list matched) ackSet lifted
      good hf rttValid rttBounded hdata rfl rfl specAckOn specSynOn rfl hackw callTime.symm htsHead
      htv rfl htsOk entryTimes offset hports
  have hrttK : after.rtt = offered.rtt := hrttA
  have hcongK : after.congestion = offered.congestion := hcongA
  rw [← hrttK] at hobs
  rw [← hcongK] at hcgSmss
  let es : List (CallsEv Msg) := TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
    synAckUrgRest (slotRecordId at_ row) x.t rtt cg urg
  obtain ⟨hcgIw, hcgSl⟩ := TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
    (p := inc.proto ++ [Event.received x]) (v := cg) hf (by omega)
    (fun hl => fx.recovery.syn_resent_timeout state
      (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc hinit hl))
    ⟨by show after.incarnation.congestion.cwnd.val = _; rw [hcongA],
      by show after.incarnation.congestion.mss.val = _; rw [hcongA]⟩
  -- The urgent report (RFC 9293 section 3.10.7.4, sixth check).
  have phaseA : phase a' (proj (entries inc.log)) = .synSent := by
    show phase a' inc.proto = .synSent
    rw [← TcpLayerTopHandshakeSynSentAgreedEventCommon.phase_agreed inc.agreed a' noProc]
    exact phaseEq
  have urgFacts := synAckUrg_trace (a' := a') (x := x) noProcE phaseA hrs specUrgOn
  rw [hurgx] at urgFacts
  -- The log after the arrival.
  obtain ⟨traceNew, noPendNew⟩ := TcpLayerTopHandshakeSynSentEstHost.synAck_trace
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m rtt cg urg traceOld matched.no_pending_obl noPeer
    phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call hnoLoss entryTimes rfl rfl challenge hloc rfl hports hcap agreedOk receive
    hest hcgIw hcgSl hcgSmss hrttSome hrttNone urgFacts.1 urgFacts.2
  have hlas : UInt32.ofNat nxt.val = x.seg.header.seq + 1 := by
    show _ = spec.header.seq + 1
    rw [specSeq, hnxtv, hirsv, hc]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat', UInt32.toNat_one]
    omega
  have heq : offered.send.una = offered.send.max := by
    show offered.incarnation.send.una = offered.incarnation.send.max
    rw [hf.send]
    apply UScalar.eq_of_val_eq
    show ack.val = row.send.max.val
    omega
  have hobsO := hobs
  have hrttA' : after.rtt = offered.rtt := hrttA
  rw [hrttA'] at hobsO
  have hnine := TcpLayerTopHandshakeSynSentEstTextRun.synAck_nine (l' := (l ++ prelude) ++ es)
    (rtt := rtt) (cg := cg) (urg := urg) (m := m) matchedC state hs maxEq una
    fxc.ts_bytes_small fxc.ts_bytes_at_le fx.prev_loss_zero fx.ece_clear fx.hold_clear hdata
    (notBefore.rtt_min_floor at_ row slot).2 hf ackVal (by rw [hnextO]) hedgeO heq
    ⟨by show after.incarnation.congestion.cwnd.val = _; rw [hcongA],
      by show after.incarnation.congestion.ssthresh.val = _; rw [hcongA],
      by show after.incarnation.congestion.mss.val = _; rw [hcongA]⟩
    hobsO noProc fx.bytes_zero hnoLoss hrp hcn fx.contains rfl noPendNew hest
    hacks rfl specAckOn specSynOn rfl callTime.symm hws htsv hlas hackw hwin hflags
  have matchedAfter := matchOf hnine
  -- The host fields `arrive_text` keeps, and the urgent report it queued.
  obtain ⟨frame, -⟩ := TcpLayerTopCloseArrivePeerFinGoRow.arrive_text_host _ _ _ _ textRun
    (by show TcpLayerTopCloseArrivePeerFinGoRow.Synced offered.incarnation.state = true
        rw [hf.state]; rfl) nextLim
  have repNone : urg = none → after.reports = row.reports := fun hn => repSmall (synAckUrg_none hn)
  have repSome : ∀ n, urg = some n →
      after.reports =
        { row.reports with
          urgent := true, urgent_remaining := after.reports.urgent_remaining, pending := true } ∧
      after.reports.urgent_remaining.val = n := by
    intro n hn
    obtain ⟨h2, rfl⟩ := synAckUrg_some hn
    exact repBig h2
  -- The row clauses and the row-level half.
  let afterHost : Tcp M Bf Rn Rw Ow :=
    { base with
      clock := nativeClock
      rows := rowsFinal
      reports_owed := after.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
  have traceAll : ∀ n, network inc.pair = some n →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key n 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg urg) inc.start.isReopened :=
    fun n hn => by rw [pairNetwork] at hn; obtain rfl := Option.some.inj hn; exact traceNew
  have rowClauses := procRow (s' := afterHost)
    reads rows notBefore slot list matched sackCong state fx.early_far oldClock ackSet lifted good
    accepts noRst synSet roomAll rfl hlt hfit arrival textual repNone repSome hdata hobs noProc
    traceAll matchedAfter
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names
    rw [list] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have out := synAck_urgProcOut (s' := afterHost)
    (t := r.clock (l ++ prelude) effective) a' reads
    matched.in_names list hstart noProc matched.not_ended (by rw [phaseEq]; decide) hostTimes rfl
    specSynOn ports dispatch
    traceAll clock.symm (fun hcr => matched.our_syns_ws hcr) (frame.generation.trans hf.generation)
    (frame.ends.trans hf.ends) (Or.inr closeWait)
    (by
      rw [frame.clock]
      show offered.now.val ≤ _
      rw [clock, hf.now]
      exact callTime.le)
    (frame.deferred.trans hf.cold_deferred) repNone repSome
    (frame.advice.trans (by
      show offered.incarnation.retrans.negative_advice_owed = _
      rw [hf.retrans]))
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
  obtain ⟨related, atTime, onTime, records⟩ :=
    TcpLayerTopHandshakeSynSentEstArriveRecords.arrive_process_step_records_of_out (b := b)
      (now := effective) baseRel reads rows notBefore due slot fourTuple list matched reading out
      clockAtMax rfl rfl rfl rfl rfl repEq advEq rfl rfl count other atRow
      (fun rr => TcpLayerTopHandshakeSynSentEstArriveRecords.rowRecords_of_text_taken
        (TcpLayerTopHandshakeSynSentEstRecords.rowRecords_synAck
          (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state hs
          maxEq una noProc hf ackVal hsmss rfl specAckOn specSynOn hackw hacks hflags oursNe hfinO
          (TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync (l' := l ++ prelude)
            (m := m) (cg := cg) (urg := urg) matchedC state noProc hest hdata
            (notBefore.rtt_min_floor at_ row slot).2 fx.contains hobsO).2)
        hf.state (Or.inr closeWait) hsendK hcongK hretK hscK hagK hendsK hkaK hprK hecnK hnowK
        hchK hpaK hkarnK hrttK hlsK hsackK (TcpLayerTopRowReads.finAckOwed_of_owed haoK)
          (TcpLayerTopHandshakeSynSentEstRecords.synAckInc_no_synAck
            (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state
            maxEq noProc specAckOn rfl))
      (TcpLayerTopRowsInvPlus.ReopenKept.of_not_synReceived (by
        rw [closeWait]; intro e'; cases e'))
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, records⟩

#print axioms arrive_synSent_synAck_urgFinIn_records

/-- `arrive_synSent_synAck_urgFinIn_records` at the carried relation's witness. -/
theorem arrive_synSent_synAck_urgFinIn {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckLeafGuard mem row decoded bytes
        (urgFinInLeaf (min ((bufLaw laws).view row.recv_buffer.storage).length 65535)))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveObl_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_urgFinIn_records H.toRel reads rows notBefore due records target
        state sent quiet controls facts react synw procRow

#print axioms arrive_synSent_synAck_urgFinIn

/-- `arrive_synSent_synAck_urgFinIn_records` at the carried relation's witness, its records step carrying the
relation. -/
theorem arrive_synSent_synAck_urgFinIn_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key s l h)
    (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes key).clock l now ∧
      row.timers.wake < seq.FAR))
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentSynAckLeafGuard mem row decoded bytes
        (urgFinInLeaf (min ((bufLaw laws).view row.recv_buffer.storage).length 65535)))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) :
    TcpLayerTopRowsInvPlus.ArriveOblPlus mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveOblPlus_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_urgFinIn_records H.toRel reads rows notBefore due records target
        state sent quiet controls facts react synw procRow

#print axioms arrive_synSent_synAck_urgFinIn_plus

/-- `arrive_synSent_synAck_urgFinIn` as the arrival of its leaf. -/
theorem urgFinIn_arriveOk (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckUrgProcRowOk) :
    SynAckLeafArriveOk (fun win sg => urgFinLeaf win sg ∧ sg.text.val < win) :=
  fun rel target state sent quiet controls =>
    arrive_synSent_synAck_urgFinIn rel target state sent quiet
      (fun hb ha hn hd hdec => by
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
        exact ⟨g1, g2, g3, g4, g5, fun sg hsg => by
          obtain ⟨⟨hu, hf⟩, hlt⟩ := g6 sg hsg
          exact ⟨hu, hf, hlt⟩⟩)
      facts react synw procRow

/-! ## The composition -/

/-- The arrival of a leaf `P` from the arrivals of its parts where `Q win sg`
holds and where it does not: the segment the guard reads is the one `b`
carries. -/
theorem leafArriveOk_split {P Q : Nat → arrive.Seg → Prop}
    (yes : SynAckLeafArriveOk (fun win sg => P win sg ∧ Q win sg))
    (no : SynAckLeafArriveOk (fun win sg => P win sg ∧ ¬ Q win sg)) : SynAckLeafArriveOk P := by
  intro M Bf Rn Rw Ow mem laws config key s l h now b at_ row hasFin rel target state sent quiet
    controls
  by_cases found : ∃ proto dg src dst net bytes decoded,
      b = .Upward (.Transport proto dg) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) ∧
      network_of src dst = ok (some net) ∧
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded)
  · obtain ⟨proto0, dg0, src0, dst0, net0, bytes0, decoded0, hb0, ha0, hn0, hd0, hdec0⟩ := found
    -- Every reading of `b` is this one, so a fact of its segment is the guard's.
    have lift : ∀ (R : arrive.Seg → Prop),
        (∀ sg, arrive.seg_of decoded0 (Slice.len bytes0) = ok sg → R sg) →
        ∀ {proto dg src dst net bytes decoded},
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
          network_of src dst = ok (some net) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          SynSentSynAckLeafGuard mem row decoded bytes R := by
      intro R hR proto dg src dst net bytes decoded hb ha hn hd hdec
      have same := hb0.symm.trans hb
      cases same
      rw [ha0] at ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj ha)
      rw [hn0] at hn
      obtain rfl := Option.some.inj (ok_inj hn)
      rw [hd0] at hd
      obtain rfl := ok_inj hd
      rw [hdec0] at hdec
      have sameDecoded := ok_inj hdec
      cases sameDecoded
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := controls hb0 ha0 hn0 hd0 hdec0
      exact ⟨g1, g2, g3, g4, g5, hR⟩
    obtain ⟨_, _, _, dataFits, _⟩ :=
      TcpLayerTopDataTake.decode_received_ok_bounds net0 bytes0 decoded0 hdec0
    obtain ⟨sg, segment, -⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded0 bytes0 dataFits
    have onlySeg : ∀ (R : arrive.Seg → Prop), R sg →
        ∀ sg', arrive.seg_of decoded0 (Slice.len bytes0) = ok sg' → R sg' := by
      intro R hr sg' hsg'
      rw [segment] at hsg'
      obtain rfl := ok_inj hsg'
      exact hr
    have hP := (controls hb0 ha0 hn0 hd0 hdec0).2.2.2.2.2 sg segment
    by_cases hQ : Q (min ((bufLaw laws).view row.recv_buffer.storage).length 65535) sg
    · exact yes rel target state sent quiet (lift _ (onlySeg _ ⟨hP, hQ⟩))
    · exact no rel target state sent quiet (lift _ (onlySeg _ ⟨hP, hQ⟩))
  · -- `b` is no TCP datagram this host decodes: every guard holds vacuously.
    exact yes rel target state sent quiet
      (fun hb ha hn hd hdec => (found ⟨_, _, _, _, _, _, _, hb, ha, hn, hd, hdec⟩).elim)

/-- `SynAckTextArriveOk` with the leaves proved so far: only the URG and FIN
leaf remains an input. -/
theorem synAckTextArriveOk_of_urgFin (facts : SynSentFactsOk) (react : SynAckReactOk)
    (synw : SynWindowOk) (procRow : SynAckTextProcRowOk) (urgProcRow : SynAckUrgProcRowOk)
    (urgFin : SynAckLeafArriveOk urgFinLeaf) :
    TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk :=
  TcpLayerTopHandshakeSynSentEstTextCompose.synAckTextArriveOk_of facts react procRow
    (TcpLayerTopHandshakeSynSentEstTextCompose.finZero_arriveOk facts react synw procRow)
    (urgText_arriveOk facts react synw urgProcRow) (urgZero_arriveOk facts react synw urgProcRow)
    urgFin

/-- `SynAckTextArriveOk` with the one leaf not yet proved as its input: URG and
a FIN inside the window (`text < win`, the row to CLOSE-WAIT). -/
theorem synAckTextArriveOk_of_urgFinIn (facts : SynSentFactsOk) (react : SynAckReactOk)
    (synw : SynWindowOk) (procRow : SynAckTextProcRowOk) (urgProcRow : SynAckUrgProcRowOk)
    (urgFinIn : SynAckLeafArriveOk (fun win sg => urgFinLeaf win sg ∧ sg.text.val < win)) :
    TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk :=
  synAckTextArriveOk_of_urgFin facts react synw procRow urgProcRow
    (leafArriveOk_split (Q := fun win sg => win ≤ sg.text.val)
      (urgFinPast_arriveOk facts react synw urgProcRow)
      (fun rel target state sent quiet controls =>
        urgFinIn rel target state sent quiet (fun hb ha hn hd hdec => by
          obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
          exact ⟨g1, g2, g3, g4, g5, fun sg hsg => by
            obtain ⟨hl, hq⟩ := g6 sg hsg
            exact ⟨hl, by omega⟩⟩)))


/-- `SynAckTextArriveOk` from the arrivals of all six leaves, the named inputs
`facts`, `react`, `synw`, `procRow` (no URG) and `urgProcRow` (URG). -/
theorem synAckTextArriveOk_of_leaves (facts : SynSentFactsOk) (react : SynAckReactOk)
    (synw : SynWindowOk) (procRow : SynAckTextProcRowOk) (urgProcRow : SynAckUrgProcRowOk) :
    TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk :=
  synAckTextArriveOk_of_urgFinIn facts react synw procRow urgProcRow
    (urgFinIn_arriveOk facts react synw urgProcRow)

end TcpLayerTopHandshakeSynSentEstTextUrg

#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckUrg_none
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckUrg_some
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.peerFinSeq_noProc
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.rcvUpOffset_noProc
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.rxUrgentOffset_synSent
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckUrg_trace
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.toHostLog_synAckUrgRest
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAck_urgProcOut
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgPast_arriveOk_of
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgText_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgZero_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgFinPast_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.leafArriveOk_split
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_urgFin
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_urgFinIn
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.urgFinIn_arriveOk
#print axioms TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_leaves
