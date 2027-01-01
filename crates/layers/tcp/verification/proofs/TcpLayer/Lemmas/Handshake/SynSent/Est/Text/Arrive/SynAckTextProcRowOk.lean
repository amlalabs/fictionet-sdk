import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.EstRxTrace.AnyAbortCallEstBurst
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Text.SynAckOfferedReady
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Arrive.EchoesUnsent
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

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

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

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

variable {M Bf Rn Rw Ow : Type}

/-- The native text `<SYN,ACK>` branch of `arrive.Conn.arrive_syn_sent`: ACK
set and acceptable, no RST, a SYN, a nonzero effective send MSS, text and
neither URG nor FIN (RFC 9293 section 3.10.7.3). -/
def SynSentSynAckTextGuard (mem : memory.Memory M Bf Rn Rw Ow) (time : Nat)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8) :
    Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time
        (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) = false) ∧
  (∃ v : U64, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok v ∧ v ≠ 0#u64) ∧
  (∀ sg, arrive.seg_of decoded (Slice.len bytes) = ok sg →
    ((sg.flags &&& arrive.URG) != 0#u8) = false ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    0 < sg.text.val)

/-- `SynSentSynAckTextGuard` with the FIN allowed when the text reaches the
window `win` our SYN offered (the FIN then lies outside it and is not taken). -/
def SynSentSynAckTextOutGuard (mem : memory.Memory M Bf Rn Rw Ow) (time : Nat)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (win : Nat) : Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time
        (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) = false) ∧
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
def SynSentSynAckPastGuard (mem : memory.Memory M Bf Rn Rw Ow) (time : Nat)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (win : Nat) : Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time
        (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) = false) ∧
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
def SynSentSynAckFinInGuard (mem : memory.Memory M Bf Rn Rw Ow) (time : Nat)
    (row : conn.Conn Bf Rn) (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (win : Nat) : Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = true ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  (∀ ack, seq.lift_seq row.send.una decoded.fields.acknowledgment = ok ack →
    (((ack <= row.send.iss) || (ack > row.send.max)) ||
      TcpEffect.echoesUnsentAt row time
        (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) = false) ∧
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
def SynWindowOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg},
    TcpTopRel mem laws config key cookieKey deviceMtu base l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu base cs l →
    SlotSome mem base at_ row → row.state = .SynSent → row.send.iss.val < row.send.max.val →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    ∃ syn, (ourSyns inc.proto).getLast? = some syn ∧
      syn.header.window.toNat = min row.recv_buffer.size.val 65535

/-- `SynWindowOk` holds: the row's match gives the window of every SYN of ours
(`RowMatchesInc.syn_sent_syns`), and a SYN-SENT row whose SYN was sent
(ISS < SND.MAX, phase `synSent`) has one in its log. -/
theorem synWindowOk : (SynWindowOk cookieKey deviceMtu) := by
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
    exact ⟨syn, last, (hm.syn_sent_syns hst syn member).2.2.2.2.1⟩

/-- Named: `TcpLayerTopHandshakeSynSentEstProcRow.synAck_procRowOk` for a
`<SYN,ACK>` with URG, text or FIN (`Textual seg = true` in place of
`Textual seg = false`). -/
def SynAckTextProcRowOk (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {ack : U64} {rep : arrive.Reply} {dataRtt : fictionet_core.rtt.Tcp}
    -- the relation before the arrival, at the SYN-SENT row's slot
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hsack : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hst : row.state = .SynSent)
    (far : row.incarnation.recv_cold.early_fin = seq.FAR)
    (hhold : row.ecn.timer_hold = false)
    (hclock : row.now.val ≤ clock.val)
    -- the native run on the row at the arrival's clock
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq row.send.una seg.ack = ok ack)
    (good : ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (echoOk : TcpEffect.echoesUnsent { row with now := clock } seg.stamps = false)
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
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg none) inc.start.isReopened staleOffer handedOff cookie)
    (hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      (slotRecordId at_ row) after (synAckInc inc a' x m rtt cg none)),
    ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      at_ after (synAckInc inc a' x m rtt cg none)

theorem wire_bit (f b : U8) (k : Nat) (hb : b.val = 2 ^ k) :
    f.val.testBit k = ((f &&& b) != 0#u8) :=
  ok_inj ((TcpLayerHas.has_bit f b k hb).symm.trans
    (TcpLayerHas.has_eq f b))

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
      | (simp only [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]; rfl)

#print axioms synWindowOk
end TcpLayerTopHandshakeSynSentEstTextArrive
