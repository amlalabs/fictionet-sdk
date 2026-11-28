import TcpLayerTopHandshakeSynSentEstArrive
import TcpLayerTopHandshakeSynSentEstArriveRecords
import TcpLayerTopHandshakeSynSentEstTextRun

/-! # SYN-SENT `<SYN,ACK>` carrying text to ESTABLISHED: the arrival

RFC 9293 section 3.10.7.3, SYN-SENT: a `<SYN,ACK>` whose ACK is acceptable
(first check), without RST (second check), with SYN (fourth check), carrying
text and neither URG nor FIN, on a quiet SYN-SENT row whose SYN was sent:
"If there are other controls or text in the segment, then continue processing
at the sixth step under Section 3.10.7.4". The row moves to ESTABLISHED with
the text queued in its receive buffer and an ACK owed, and the record's log
takes the processed arrival (the SYN and its text as one event) and its
reactions.

`arrive_synSent_synAck_text`: the `ArriveObl` of that arrival, the front and
host step of `arrive_synSent_synAck_bare`, the row from
`synAck_plain_after` and `synAck_plain_rowMatchesInc`, the nine fields from
`synAck_nine`.

`arrive_synSent_synAck_finIn`: the same for a `<SYN,ACK>` with FIN and no
URG whose text and FIN fit the window our SYN offered (section 3.10.7.4,
eighth check): the row moves to CLOSE-WAIT (`synAck_fin_run_rowMatchesInc`).

Inputs, besides `SynSentFactsOk` and `SynAckReactOk`:

* `SynWindowOk`: our last SYN offered min(C, 65535), C the receive buffer of
  the SYN-SENT row (output.rs `window_field` on a SYN). `synWindowOk` proves
  it from `RowMatchesInc.syn_sent_syns`.
* `SynAckTextProcRowOk`: `synAck_procRowOk`'s statement for a `<SYN,ACK>`
  with text.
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

namespace TcpLayerTopHandshakeSynSentEstTextArrive

open TcpLayerTopHandshakeSynSentEstArrive (SynSentFacts SynSentFactsOk SynAckReactOk congOf
  withSample synAckSample synAck_tsOkNow synAck_rttmOk recvOk_synAck_rttm)

/-- The native text `<SYN,ACK>` branch of `arrive.Conn.arrive_syn_sent`: ACK
set and acceptable, no RST, a SYN, a nonzero effective send MSS, text and
neither URG nor FIN (RFC 9293 section 3.10.7.3). -/
def SynSentSynAckTextGuard {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
    ((sg.flags &&& arrive.URG) != 0#u8) = false ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    0 < sg.text.val)

/-- `SynSentSynAckTextGuard` with the FIN allowed when the text reaches the
window `win` our SYN offered (the FIN then lies outside it and is not taken). -/
def SynSentSynAckTextOutGuard {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (win : Nat) : Prop :=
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
    ((sg.flags &&& arrive.URG) != 0#u8) = false ∧
    (((sg.flags &&& arrive.FIN) != 0#u8) = false ∨ win ≤ sg.text.val) ∧
    0 < sg.text.val)

/-- `SynSentSynAckTextOutGuard` with the text allowed empty for a FIN on a zero
window `win` (the FIN is then outside it and not taken). -/
def SynSentSynAckPastGuard {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (win : Nat) : Prop :=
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
    ((sg.flags &&& arrive.URG) != 0#u8) = false ∧
    (((sg.flags &&& arrive.FIN) != 0#u8) = false ∨ win ≤ sg.text.val) ∧
    (0 < sg.text.val ∨ (((sg.flags &&& arrive.FIN) != 0#u8) = true ∧ win = 0)))

/-- `SynSentSynAckTextGuard` for a FIN and no URG, the text and the FIN inside
the window `win` our SYN offered (`text < win`). -/
def SynSentSynAckFinInGuard {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (win : Nat) : Prop :=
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
    ((sg.flags &&& arrive.URG) != 0#u8) = false ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = true ∧
    sg.text.val < win)

/-- Our last SYN offered min(C, 65535), C the receive buffer of every
quiet SYN-SENT row whose SYN was sent (output.rs `window_field` on a SYN: the
room of the empty buffer, unscaled, RFC 7323 section 2.2). -/
def SynWindowOk : Prop :=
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
    ∃ syn, (ourSyns inc.proto).getLast? = some syn ∧
      syn.header.window.toNat = min ((bufLaw laws).view row.recv_buffer.storage).length 65535

/-- `SynWindowOk` holds: the row's match gives the window of every SYN of ours
(`RowMatchesInc.syn_sent_syns`), and a SYN-SENT row whose SYN was sent
(ISS < SND.MAX, phase `synSent`) has one in its log. -/
theorem synWindowOk : SynWindowOk := by
  intro M Bf Rn Rw Ow mem laws config key base l h cs at_ row init inc _rel _reads _rows _slot
    hst hsent _hcs hm
  have hph : phase inc.agreed inc.proto = .synSent := by
    rw [hm.phase_eq]
    unfold rowPhase
    rw [hst]
    simp [hsent]
  cases syns : ourSyns inc.proto with
  | nil =>
    exfalso
    unfold phase at hph
    rw [syns] at hph
    split at hph
    · cases hph
    · split at hph
      · cases hph
      · simp at hph
  | cons ours rest =>
    obtain ⟨syn, last⟩ : ∃ syn, (ours :: rest).getLast? = some syn := ⟨_, rfl⟩
    have member : syn ∈ ourSyns inc.proto := by rw [syns]; exact List.mem_of_getLast? last
    exact ⟨syn, last, (hm.syn_sent_syns hst syn member).2.2.2.2⟩

/-- Named: `TcpLayerTopHandshakeSynSentEstProcRow.synAck_procRowOk` for a
`<SYN,ACK>` with URG, text or FIN (`Textual seg = true` in place of
`Textual seg = false`). -/
def SynAckTextProcRowOk : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {ack : U64} {rep : arrive.Reply} {dataRtt : fictionet_core.rtt.Tcp}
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
        (entries inc.log ++ estBurst Msg x m rtt cg none) inc.start.isReopened)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      (slotRecordId at_ row) after (synAckInc inc a' x m rtt cg none)),
    ProcRowOk mem laws config key s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      at_ after (synAckInc inc a' x m rtt cg none)

theorem wire_bit (f b : U8) (k : Nat) (hb : b.val = 2 ^ k) :
    f.val.testBit k = ((f &&& b) != 0#u8) :=
  ok_inj ((TcpLayerArrive.has_bit f b k hb).symm.trans
    (TcpLayerTopCloseArriveSpec.arrive_has_spec f b))


theorem localAddress_of_network {p : Pair Address} {n : Network}
    (h : network p = some n) : p.localSocket.address = n.localAddress := by
  unfold network at h
  cases hla : p.localSocket.address <;> cases hra : p.remoteSocket.address <;>
    simp [hla, hra] at h <;> subst h <;> rfl

theorem peerSendMss_default {n : fictionet_proto_tcp.segment.Network}
    {r : fictionet_proto_tcp.segment.Network} (h : NetMatches n r) :
    TcpLayerTier1.peerSendMss r none =
      defaultSendMss (TcpLayerTopHandshakeArriveBase.netSwap (TcpSegmentRfc.netOf n)).version := by
  cases n <;> cases r <;> unfold NetMatches at h <;>
    first
      | exact False.elim h
      | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4, conn.DEFAULT_MSS_V6]; rfl)

/-- `arrive_synSent_synAck_textOut` also for a `<SYN,ACK>` with a FIN, no URG
and no text on a zero window `win` (RFC 9293 section 3.10.7.4, eighth check:
the FIN is outside the window and not taken, the row stays ESTABLISHED and
owes an ACK). -/
theorem arrive_synSent_synAck_past_records {M Bf Rn Rw Ow : Type}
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
      SynSentSynAckPastGuard mem row decoded bytes
        (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckTextProcRowOk) :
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
  obtain ⟨urgClear, finOk, htextPos⟩ := textAll sg segment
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
  have specUrgOff : spec.header.flags.urg = false := wireUrg.trans urgClear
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
  have recordsB := carry records0
  obtain ⟨fx, sackCong⟩ := facts baseRel reads rows recordsB slot state sent list matched
  have rowR : TcpLayerTopRowsInvPlus.RowRecords (runsLaw laws) row inc :=
    (recordsB at_ row slot).last inc (by rw [list]; simp)
  obtain ⟨syn, hlastSyn, hsynWin⟩ := synw baseRel reads rows slot state sent list matched
  have hlt : sg.text.val < 4294967296 := by rw [textEq]; omega
  have htext65 : sg.text.val < 65535 := by rw [textEq]; omega
  have hfit : sg.at.val + sg.text.val ≤ bytes.length := by rw [atEq, textEq]; omega
  have textual : TcpLayerTopHandshakeSynSentEstText.Textual sg = true := by
    unfold TcpLayerTopHandshakeSynSentEstText.Textual
    rcases htextPos with htx | ⟨finSet, -⟩
    · have h0 : sg.text > 0#usize := htx
      simp [h0]
    · simp [finSet]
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
  obtain ⟨-, offered, irs, nxt, edge, ours, smss, cgN, rttN, kact, hf, o_recv, o_early, o_rbuf,
      hirsv, hnxtv, lower, hedgeB, hA, hrtA, hnextA, hlenA, hbytesA, hun1, hackt, haoA, hkf,
      hsmss⟩ :=
    TcpLayerTopHandshakeSynSentEstTextRun.synAck_plainPast_after (lwB := bufLaw laws) (runsLaw laws)
      (c := c) state maxBound early0 rbuf0 rfin0 fx.early_far hwf rttValid rttBounded ackSet lifted
      good accepts noRst synSet roomAll shiftBound hshiftC hfit arrival urgClear finOk
      (htextPos.imp id fun ⟨finSet, win0⟩ => ⟨finSet, by
        show ((bufLaw laws).view row.recv_buffer.storage).length = 0
        omega⟩)
      htext65 fx.ack_far fx.unacked_zero
  have hcongA : after.incarnation.congestion = offered.incarnation.congestion := by rw [hA]
  have hrttA : after.incarnation.rtt = offered.incarnation.rtt := by rw [hA]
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
  let cg := congOf after
  obtain ⟨hcgIw, hcgSl⟩ := TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
    (p := inc.proto ++ [Event.received x]) (v := cg) hf (by omega)
    (fun hl => fx.recovery.syn_resent_timeout state
      (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc hinit hl))
    ⟨by show after.incarnation.congestion.cwnd.val = _; rw [hcongA],
      by show after.incarnation.congestion.mss.val = _; rw [hcongA]⟩
  have hurgNone : rxUrgentOffset a' inc.proto x = none := by
    unfold rxUrgentOffset rxUrgent
    rw [show x.seg.header.flags.urg = false from specUrgOff]
    rfl
  -- The log after the arrival.
  obtain ⟨traceNew, noPendNew⟩ := TcpLayerTopHandshakeSynSentEstHost.synAck_trace
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m rtt cg none traceOld matched.no_pending_obl noPeer
    phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call hnoLoss entryTimes rfl rfl challenge hloc rfl hports hcap agreedOk receive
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
  have hle : nxt.val ≤ offered.recv.next.val := by
    show nxt.val ≤ offered.incarnation.recv.next.val
    rw [o_recv]
  have hedge : offered.recv.edge.val - nxt.val ≤ 1073741824 := by
    show offered.incarnation.recv.edge.val - nxt.val ≤ _
    rw [o_recv]
    exact hedgeB
  have heq : offered.send.una = offered.send.max := by
    show offered.incarnation.send.una = offered.incarnation.send.max
    rw [hf.send]
    apply UScalar.eq_of_val_eq
    show ack.val = row.send.max.val
    omega
  have htaken : x.taken = true := rfl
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
  have hseqw : x.seg.header.seq = UInt32.ofNat irs.val := by
    show spec.header.seq = _
    rw [specSeq, hirsv, hc]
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
  have hrttA' : after.rtt = offered.rtt := hrttA
  have hobsO := hobs
  rw [hrttA'] at hobsO
  have hnine := TcpLayerTopHandshakeSynSentEstTextRun.synAck_nine (l' := (l ++ prelude) ++ es)
    (rtt := rtt) (cg := cg) (urg := none) (m := m) matchedC state hs maxEq una
    fxc.ts_bytes_small fxc.ts_bytes_at_le fx.prev_loss_zero fx.ece_clear fx.hold_clear hdata
    (notBefore.rtt_min_floor at_ row slot).2 hf ackVal hle hedge heq
    ⟨by show after.incarnation.congestion.cwnd.val = _; rw [hcongA],
      by show after.incarnation.congestion.ssthresh.val = _; rw [hcongA],
      by show after.incarnation.congestion.mss.val = _; rw [hcongA]⟩
    hobsO noProc fx.bytes_zero hnoLoss hrp hcn fx.contains rfl noPendNew hest
    hacks rfl specAckOn specSynOn rfl callTime.symm hws htsv hlas hackw hwin hflags
  -- The log's reading of the text.
  have hdlen : x.seg.data.length = sg.text.val := textLen.symm
  obtain ⟨-, -, hdataX, -⟩ :=
    TcpLayerTopDataGeneralGo.segRel_of_take decode segment received optionsRep
  have hposOff : receivePositions a' inc.proto x =
      TcpLayerTopHandshakeSynSentEstTextRecv.synTextPositions x.seg.header.seq
        (min sg.text.val (min ((bufLaw laws).view c.recv_buffer.storage).length 65535)) ∧
      (x.seg.header.flags.fin &&
        (TcpLayerTopHandshakeSynSentEstTextRecv.synTextPositions x.seg.header.seq
          (min sg.text.val (min ((bufLaw laws).view c.recv_buffer.storage).length 65535))).contains
          (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false := by
    by_cases finClear : ((sg.flags &&& arrive.FIN) != 0#u8) = false
    · have specFinOff : spec.header.flags.fin = false := wireFin.trans finClear
      refine ⟨?_, by show (spec.header.flags.fin && _) = false; rw [specFinOff]; rfl⟩
      rw [TcpLayerTopHandshakeSynSentEstTextRecv.receivePositions_synText noProc specSynOn
        specFinOff hlastSyn (by rw [hdlen]; omega), hdlen, hsynWin]
    · have finSet : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
        cases hb : ((sg.flags &&& arrive.FIN) != 0#u8)
        · exact absurd hb finClear
        · rfl
      have specFinOn : spec.header.flags.fin = true := wireFin.trans finSet
      have hout : min ((bufLaw laws).view c.recv_buffer.storage).length 65535 ≤ sg.text.val := by
        rcases finOk with h | h
        · exact absurd h finClear
        · exact h
      have hlenx : x.seg.segLen = sg.text.val + 2 := by
        show spec.data.length + (if spec.header.flags.syn then 1 else 0) +
          (if spec.header.flags.fin then 1 else 0) = _
        rw [← textLen, specSynOn, specFinOn]
        rfl
      have hmin : min sg.text.val (min ((bufLaw laws).view c.recv_buffer.storage).length 65535) =
          min (sg.text.val + 1) (min ((bufLaw laws).view c.recv_buffer.storage).length 65535) := by
        omega
      refine ⟨?_, ?_⟩
      · rw [hmin, TcpLayerTopHandshakeSynSentEstTextRecv.receivePositions_synSeg (n := sg.text.val + 1)
          noProc hlenx hlastSyn (by omega), hsynWin]
      · show (spec.header.flags.fin && _) = false
        rw [specFinOn, Bool.true_and,
          TcpLayerTopHandshakeSynSentEstTextRecv.finPosition_synText hlenx]
        exact TcpLayerTopHandshakeSynSentEstTextRecv.contains_synTextPositions_end _
          (Nat.min_le_left _ _) (by omega)
  obtain ⟨hpos, hnofin⟩ := hposOff
  have hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from sg.window).val := by
    unfold peerWindow
    simp only [show x.seg.isSyn = true from specSynOn, ↓reduceIte,
      core.convert.num.FromU64U16.from_val_eq]
    exact hwin
  have matchedAfter := TcpLayerTopHandshakeSynSentEstTextRow.synAck_plainOff_rowMatchesInc
    (bytes := bytes) (es := es) matchedC state sent maxBound una early0 rfin0 hf good o_recv
    o_early hnxtv hA hrtA hnextA hlenA hbytesA hun1 hackt haoA hkf noProc phaseEq hfin0 hrs hsa0
    rfl specAckOn specUrgOff specSynOn htaken rfl hnofin hpos (by omega)
    (by rw [hdlen]; exact Nat.min_le_left _ _) (by rw [hdlen]; omega)
    (fun j hj => hdataX j (lt_of_lt_of_le hj (Nat.min_le_left _ _))) hackw hseqw hw
    specWindow.symm validNew hest fx.urgent_clear fx.no_owed hnine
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
  have rowClauses := procRow (s' := afterHost)
    reads rows notBefore slot list matched sackCong state fx.early_far oldClock ackSet lifted good
    accepts noRst synSet roomAll rfl hlt hfit arrival textual hdata hobs noProc traceAll matchedAfter
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names
    rw [list] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have out := TcpLayerTopHandshakeSynSentEstOut.synAck_procOut (s' := afterHost)
    (t := r.clock (l ++ prelude) effective) a' reads
    matched.in_names list hstart noProc matched.not_ended (by rw [phaseEq]; decide) hostTimes rfl
    specSynOn ports dispatch
    traceAll clock.symm (fun hcr => matched.our_syns_ws hcr) (by rw [hA]; exact hf.generation)
    (by rw [hA]; exact hf.ends) (Or.inl (by rw [hA]; exact hf.state))
    (by
      rw [hA]
      show offered.now.val ≤ _
      rw [clock, hf.now]
      exact callTime.le)
    (by rw [hA]; exact hf.cold_deferred) (by rw [hA]; exact hf.reports)
    (by
      rw [hA]
      show offered.incarnation.retrans.negative_advice_owed = _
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
  obtain ⟨related, atTime, onTime, records⟩ :=
    TcpLayerTopHandshakeSynSentEstArriveRecords.arrive_process_step_records_of_out (b := b)
      (now := effective) baseRel reads rows notBefore due slot fourTuple list matched reading out
      clockAtMax rfl rfl rfl rfl rfl repEq advEq rfl rfl count other atRow
      (fun rr => TcpLayerTopHandshakeSynSentEstArriveRecords.rowRecords_of_text_taken
        (TcpLayerTopHandshakeSynSentEstRecords.rowRecords_synAck
          (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state hs
          maxEq una noProc hf ackVal hsmss rfl specAckOn specSynOn hackw hacks hflags oursNe
          (by show offered.incarnation.recv.fin = false; rw [o_recv]; exact rfin0)
          (TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync (l' := l ++ prelude)
            (m := m) (cg := cg) (urg := none) matchedC state noProc hest hdata
            (notBefore.rtt_min_floor at_ row slot).2 fx.contains hobsO).2)
        hf.state (Or.inl (by rw [hA]; exact hf.state)) (by rw [hA]) (by rw [hA]) (by rw [hA])
        (by rw [hA]) (by rw [hA]) (by rw [hA]) (by rw [hA]) (by rw [hA]) (by rw [hA]) (by rw [hA])
        (by rw [hA]) (by rw [hA]) (by rw [hA]) (by rw [hA]) (by rw [hA]) (by rw [hA])
        (TcpLayerTopRowReads.finAckOwed_of_owed haoA)
          (TcpLayerTopHandshakeSynSentEstRecords.synAckInc_no_synAck
            (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state
            maxEq noProc specAckOn rfl))
      (TcpLayerTopRowsInvPlus.ReopenKept.of_not_synReceived (by
        have e : after.state = .Established := by rw [hA]; exact hf.state
        rw [e]; intro e'; cases e'))
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, records⟩

#print axioms arrive_synSent_synAck_past_records

/-- `arrive_synSent_synAck_past_records` at the carried relation's witness. -/
theorem arrive_synSent_synAck_past {M Bf Rn Rw Ow : Type}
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
      SynSentSynAckPastGuard mem row decoded bytes
        (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckTextProcRowOk) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveObl_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_past_records H.toRel reads rows notBefore due records target state
        sent quiet controls facts react synw procRow

#print axioms arrive_synSent_synAck_past

/-- `arrive_synSent_synAck_past_records` at the carried relation's witness, its records
step carrying the relation. -/
theorem arrive_synSent_synAck_past_plus {M Bf Rn Rw Ow : Type}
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
      SynSentSynAckPastGuard mem row decoded bytes
        (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckTextProcRowOk) :
    TcpLayerTopRowsInvPlus.ArriveOblPlus mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveOblPlus_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_past_records H.toRel reads rows notBefore due records target state
        sent quiet controls facts react synw procRow

#print axioms arrive_synSent_synAck_past_plus

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN,ACK>` that
acknowledges it and carries text, no URG, and no FIN or a FIN at or past the
window our SYN offered (the FIN is then outside it and not taken) (RFC 9293 section
3.10.7.3, first, second and fourth checks, then section 3.10.7.4, seventh
check): the row moves to ESTABLISHED with the text queued and no reply, and
the record's log takes the processed arrival and its reactions. `facts`,
`react`, `synw` and `procRow` are the named inputs. -/
theorem arrive_synSent_synAck_textOut {M Bf Rn Rw Ow : Type}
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
      SynSentSynAckTextOutGuard mem row decoded bytes
        (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckTextProcRowOk) :
    ArriveObl mem laws config key s l h now b :=
  arrive_synSent_synAck_past H target state sent quiet
    (fun hb ha hn hd hdec => by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb ha hn hd hdec
      exact ⟨g1, g2, g3, g4, g5, fun sg hsg => by
        obtain ⟨u, f, t⟩ := g6 sg hsg
        exact ⟨u, f, Or.inl t⟩⟩)
    facts react synw procRow

#print axioms arrive_synSent_synAck_textOut

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN,ACK>` that
acknowledges it and carries a FIN and no URG, its text and FIN inside the
window our SYN offered (RFC 9293 section 3.10.7.3, first, second and fourth
checks, then section 3.10.7.4, seventh and eighth checks): the row moves to
CLOSE-WAIT with the text queued, and the record's log takes the processed
arrival and its reactions. `facts`, `react`, `synw` and `procRow` are the
named inputs. -/
theorem arrive_synSent_synAck_finIn_records {M Bf Rn Rw Ow : Type}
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
      SynSentSynAckFinInGuard mem row decoded bytes
        (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckTextProcRowOk) :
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
  obtain ⟨urgClear, finSet, hfinIn⟩ := textAll sg segment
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
  have specUrgOff : spec.header.flags.urg = false := wireUrg.trans urgClear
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
  obtain ⟨-, -, hdataX, -⟩ :=
    TcpLayerTopDataGeneralGo.segRel_of_take decode segment received optionsRep
  have hw : peerWindow x.seg 0 = (core.convert.num.FromU64U16.from sg.window).val := by
    unfold peerWindow
    simp only [show x.seg.isSyn = true from specSynOn, ↓reduceIte,
      core.convert.num.FromU64U16.from_val_eq]
    exact hwin
  obtain ⟨-, closeWait, offered, irs, nxt, ours, smss, cgN, rttN, kact, hf, hirsv, hnxtv, hnextO,
      hedgeO, hcongA,
      hrttA, hgenA, hendsA, hnowA, hrepA, hretA, hdefA, hsmss, hfinO, hsendK, hscK, hagK, hkaK,
      hprK, hecnK, hchK, hpaK, hkarnK, hlsK, hsackK, haoK, matchOf⟩ :=
    TcpLayerTopHandshakeSynSentEstTextRun.synAck_fin_run_rowMatchesInc (lwB := bufLaw laws)
      (lwE := runsLaw laws) (l := l ++ prelude) (m := m)
      (urg := none) (x := x) (a' := a')
      matchedC state sent maxBound una early0 rbuf0 rfin0 fx.early_far hwf rttValid rttBounded
      ackSet lifted good accepts noRst synSet roomAll shiftBound hshiftC hfit arrival urgClear
      finSet htext65 hfinIn noProc phaseEq hfin0 hrs hsa0 hac ⟨syn, hlastSyn, hsynWin⟩ rfl
      specAckOn specSynOn specFinOn htaken rfl hdlen (fun j hj => hdataX j hj) hackw specSeq hw
      specWindow.symm validNew hest fx.ack_far fx.unacked_zero fx.no_owed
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
    TcpLayerTopHandshakeSynSentEstOut.synAckRest (slotRecordId at_ row) x.t rtt cg
  obtain ⟨hcgIw, hcgSl⟩ := TcpLayerTopHandshakeSynSentEstFields.synAck_cong_inputs
    (p := inc.proto ++ [Event.received x]) (v := cg) hf (by omega)
    (fun hl => fx.recovery.syn_resent_timeout state
      (TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck (x := x) noProc hinit hl))
    ⟨by show after.incarnation.congestion.cwnd.val = _; rw [hcongA],
      by show after.incarnation.congestion.mss.val = _; rw [hcongA]⟩
  have hurgNone : rxUrgentOffset a' inc.proto x = none := by
    unfold rxUrgentOffset rxUrgent
    rw [show x.seg.header.flags.urg = false from specUrgOff]
    rfl
  -- The log after the arrival.
  obtain ⟨traceNew, noPendNew⟩ := TcpLayerTopHandshakeSynSentEstHost.synAck_trace
    (tcpLocalConfigOf config.receive_bytes) key net' 0 tcpEndpointConfig inc.agreed a'
    (entries inc.log) inc.start.isReopened x m rtt cg none traceOld matched.no_pending_obl noPeer
    phaseEq matched.not_ended matched.not_awaiting_rst matched.not_pending_abort
    matched.no_abort_call hnoLoss entryTimes rfl rfl challenge hloc rfl hports hcap agreedOk receive
    hest hcgIw hcgSl hcgSmss hrttSome hrttNone (fun n hn => by cases hn)
    (fun _ _ uOff hu => by
      change rxUrgentOffset a' inc.proto x = some uOff at hu
      rw [hurgNone] at hu; cases hu)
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
    (rtt := rtt) (cg := cg) (urg := none) (m := m) matchedC state hs maxEq una
    fxc.ts_bytes_small fxc.ts_bytes_at_le fx.prev_loss_zero fx.ece_clear fx.hold_clear hdata
    (notBefore.rtt_min_floor at_ row slot).2 hf ackVal (by rw [hnextO]) hedgeO heq
    ⟨by show after.incarnation.congestion.cwnd.val = _; rw [hcongA],
      by show after.incarnation.congestion.ssthresh.val = _; rw [hcongA],
      by show after.incarnation.congestion.mss.val = _; rw [hcongA]⟩
    hobsO noProc fx.bytes_zero hnoLoss hrp hcn fx.contains rfl noPendNew hest
    hacks rfl specAckOn specSynOn rfl callTime.symm hws htsv hlas hackw hwin hflags
  have matchedAfter := matchOf hnine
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
  have rowClauses := procRow (s' := afterHost)
    reads rows notBefore slot list matched sackCong state fx.early_far oldClock ackSet lifted good
    accepts noRst synSet roomAll rfl hlt hfit arrival textual hdata hobs noProc traceAll matchedAfter
  have hstart : inc.start = .fresh ∨ inc.start = .listen := by
    have hrecs := reads.1 _ matched.in_names
    rw [list] at hrecs
    exact TcpLayerTopHandshakeSynSentCrossingArrive.start_fresh_or_listen_of_noProc hrecs noProc
  have out := TcpLayerTopHandshakeSynSentEstOut.synAck_procOut (s' := afterHost)
    (t := r.clock (l ++ prelude) effective) a' reads
    matched.in_names list hstart noProc matched.not_ended (by rw [phaseEq]; decide) hostTimes rfl
    specSynOn ports dispatch
    traceAll clock.symm (fun hcr => matched.our_syns_ws hcr) (by rw [hgenA]; exact hf.generation)
    (by rw [hendsA]; exact hf.ends) (Or.inr closeWait)
    (by
      rw [hnowA]
      show offered.now.val ≤ _
      rw [clock, hf.now]
      exact callTime.le)
    (by rw [hdefA]; exact hf.cold_deferred) (by rw [hrepA]; exact hf.reports)
    (by
      rw [hretA]
      show offered.incarnation.retrans.negative_advice_owed = _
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
  obtain ⟨related, atTime, onTime, records⟩ :=
    TcpLayerTopHandshakeSynSentEstArriveRecords.arrive_process_step_records_of_out (b := b)
      (now := effective) baseRel reads rows notBefore due slot fourTuple list matched reading out
      clockAtMax rfl rfl rfl rfl rfl repEq advEq rfl rfl count other atRow
      (fun rr => TcpLayerTopHandshakeSynSentEstArriveRecords.rowRecords_of_text_taken
        (TcpLayerTopHandshakeSynSentEstRecords.rowRecords_synAck
          (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state hs
          maxEq una noProc hf ackVal hsmss rfl specAckOn specSynOn hackw hacks hflags oursNe hfinO
          (TcpLayerTopHandshakeSynSentEstFields.synAck_rto_sync (l' := l ++ prelude)
            (m := m) (cg := cg) (urg := none) matchedC state noProc hest hdata
            (notBefore.rtt_min_floor at_ row slot).2 fx.contains hobsO).2)
        hf.state (Or.inr closeWait) hsendK hcongK hretA hscK hagK hendsA hkaK hprK hecnK hnowA
        hchK hpaK hkarnK hrttK hlsK hsackK (TcpLayerTopRowReads.finAckOwed_of_owed haoK)
          (TcpLayerTopHandshakeSynSentEstRecords.synAckInc_no_synAck
            (TcpLayerTopRowsInvPlusSteps.rowRecords_of_bump nativeClock oldClock rr) matchedC state
            maxEq noProc specAckOn rfl))
      (TcpLayerTopRowsInvPlus.ReopenKept.of_not_synReceived (by
        rw [closeWait]; intro e'; cases e'))
  rw [clock] at atTime onTime
  exact ⟨at_, afterHost, _, take, related, atTime, onTime, records⟩

#print axioms arrive_synSent_synAck_finIn_records

/-- `arrive_synSent_synAck_finIn_records` at the carried relation's witness. -/
theorem arrive_synSent_synAck_finIn {M Bf Rn Rw Ow : Type}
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
      SynSentSynAckFinInGuard mem row decoded bytes
        (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckTextProcRowOk) :
    ArriveObl mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveObl_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_finIn_records H.toRel reads rows notBefore due records target
        state sent quiet controls facts react synw procRow

#print axioms arrive_synSent_synAck_finIn

/-- `arrive_synSent_synAck_finIn_records` at the carried relation's witness, its records step carrying the
relation. -/
theorem arrive_synSent_synAck_finIn_plus {M Bf Rn Rw Ow : Type}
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
      SynSentSynAckFinInGuard mem row decoded bytes
        (min ((bufLaw laws).view row.recv_buffer.storage).length 65535))
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckTextProcRowOk) :
    TcpLayerTopRowsInvPlus.ArriveOblPlus mem laws config key s l h now b :=
  TcpLayerTopHandshakeSynSentEstArriveRecords.arriveOblPlus_of_records_at H
    fun _ reads rows notBefore due records =>
      arrive_synSent_synAck_finIn_records H.toRel reads rows notBefore due records target
        state sent quiet controls facts react synw procRow

#print axioms arrive_synSent_synAck_finIn_plus

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN,ACK>` that
acknowledges it and carries text and neither URG nor FIN (RFC 9293 section
3.10.7.3, first, second and fourth checks, then section 3.10.7.4, seventh
check): the row moves to ESTABLISHED with the text queued and no reply, and
the record's log takes the processed arrival and its reactions. `facts`,
`react`, `synw` and `procRow` are the named inputs. -/
theorem arrive_synSent_synAck_text {M Bf Rn Rw Ow : Type}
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
      SynSentSynAckTextGuard mem row decoded bytes)
    (facts : SynSentFactsOk) (react : SynAckReactOk) (synw : SynWindowOk)
    (procRow : SynAckTextProcRowOk) :
    ArriveObl mem laws config key s l h now b :=
  arrive_synSent_synAck_textOut H target state sent quiet
    (fun hb addresses netRead datagram decode => by
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := controls hb addresses netRead datagram decode
      exact ⟨g1, g2, g3, g4, g5, fun sg hsg => by
        obtain ⟨u, f, t⟩ := g6 sg hsg
        exact ⟨u, Or.inl f, t⟩⟩)
    facts react synw procRow

#print axioms synWindowOk
#print axioms arrive_synSent_synAck_text

end TcpLayerTopHandshakeSynSentEstTextArrive
