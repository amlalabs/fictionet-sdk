import TcpLayer.Lemmas.Handshake.Arrive.Base.CeRoute
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
import TcpLayer.Effect.Arrive.ResetFor
import TcpLayer.Effect.Arrive.SendMssFor
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Tw.Classify.Facts
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Recv
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Rst.Log
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.AckDeadlinesSnocRst
import TcpLayer.Lemmas.Handshake.Conn.Rst.Step.ConnRstStepRel
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Rst.Item
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.SynSent.Classify
import TcpLayer.Lemmas.Handshake.SynSent.ConnRstRow
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Spec.ReducedThisWindowSnocNp
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Step.PhaseSynSentOfRow
import TcpLayer.Lemmas.Handshake.SynSent.Process.Step
import TcpLayer.Lemmas.Handshake.SynSent.Recv
import TcpLayer.Lemmas.Handshake.SynSent.Take
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rfc.RmiEcnHoldClear
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Frame.V6Device

/-! # SYN-SENT arrivals that leave no send room (RFC 9293 §3.10.7.3, §3.7.1)

RFC 9293 §3.10.7.3, SYN-SENT, fourth check, with the named rule of
`TcpProtoSpec.noSendRoom` (§3.7.1): a SYN whose effective send MSS would be
zero is answered with a reset instead of being processed. The reset has the
form §3.5.2 gives (`RstFormOk`): `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`
for a `<SYN>` without ACK, `<SEQ=SEG.ACK><CTL=RST>` for a `<SYN,ACK>`.

* `reset_for_noAck_spec`: the native `reset_for` of a segment without ACK or
  RST is `ResetAck` of `SEG.SEQ+SEG.LEN`.
* `owedItem_rstTx_noAck`: the item the host queues for that reset matches the
  reset `rstTx` the record's log sends.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopDataGeneralRx (rxRcvNxt rxRcvWnd)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopHandshakeSynRecvArmRstItem (tx_tos_rst_spec)
open TcpLayerTopHandshakeSynRecvRstObs (rstHeld rstHeld_ok)
open TcpLayerTopHandshakeSynRecvRstRfc (rstTx rstTx_fields rstTx_noAck_fields rstTx_encodes)
open TcpLayerTopHandshakeSynRecvArmRstItem (rstStamp rstMore encode_sent_eq tos_mask_mod4
  diffservNow_snoc_received ttlNow_snoc_received)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynSentZeroMss

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The native reset for a segment without ACK -/

/-- `reset_for` of a segment with neither ACK nor RST:
`<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`, the ACK field `SEG.SEQ+SEG.LEN`
modulo 2^32 with `SEG.LEN` the text and the SYN and FIN flags. -/
theorem reset_for_noAck_spec (sg : arrive.Seg)
    (noAck : ((sg.flags &&& arrive.ACK) != 0#u8) = false)
    (noRst : ((sg.flags &&& arrive.RST) != 0#u8) = false)
    (textBound : sg.text.val < 4294967296) :
    ∃ reply : U32, arrive.reset_for sg = ok (.ResetAck reply) ∧
      reply.val = (sg.seq.val + (sg.text.val +
        (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then 1 else 0) +
        (if (TcpProtoSpec.Flags.ofNat sg.flags.val).fin then 1 else 0))) % 4294967296 := by
  have hnr : (sg.flags &&& arrive.RST) = 0#u8 := by simpa using noRst
  have hna : (sg.flags &&& arrive.ACK) = 0#u8 := by simpa using noAck
  obtain ⟨L, hL, hLv⟩ := ok_of_spec (TcpLayerArrive.segment_length_spec sg textBound)
  have hcast : (UScalar.cast UScalarTy.U64 sg.seq).val = sg.seq.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by have := sg.seq.hBounds; simp at this; omega)
  have hadd_le : (UScalar.cast UScalarTy.U64 sg.seq).val + L.val ≤ UScalar.max .U64 := by
    rw [hcast, hLv]
    have hs := sg.seq.hBounds
    simp at hs
    have h1 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true then 1 else 0) ≤ 1 := by
      split <;> omega
    have h2 : (if (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true then 1 else 0) ≤ 1 := by
      split <;> omega
    simp only [UScalar.max, UScalarTy.numBits]
    omega
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 sg.seq) (y := L) hadd_le)
  obtain ⟨i3, hi3, hi3v⟩ := TcpLayerDispatch.seq_wire_spec i2
  refine ⟨i3, (TcpEffect.reset_for_effect sg (.ResetAck i3)).mpr (.no_ack hnr hna hL hi2 hi3), ?_⟩
  rw [hi3v, hi2v, hcast, hLv]

/-! ## The queued item for `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` -/

/-- The item `owe_with_ts` queues for the reset of a segment without ACK
matches the reset `rstTx` the record's log sends, with the item's TSval `tv`. -/
theorem owedItem_rstTx_noAck_ts {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} (o : Owed) (x : Rx) (m : RecvMore) (t : Nat) (present : Bool) (ecr : U32)
    (held : UInt32 → Bool)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hnet : network inc.pair = some net)
    (hnoack : x.seg.header.flags.ack = false)
    (hends : o.ends = row.ends) (htos : o.tos = row.tos &&& 252#u8)
    (hhop : o.hop_limit = row.hop_limit)
    (hpres : o.ts_present = present) {tv : U32} (hval : o.ts_val = tv) (hecr : o.ts_ecr = ecr)
    (hseq : o.seq = 0#u32)
    (hak : x.seg.header.seq + UInt32.ofNat x.seg.segLen = UInt32.ofNat o.ack.val)
    (hfl : o.flags = (arrive.RST ||| arrive.ACK))
    (hdp : x.seg.header.dstPort = inc.pair.localSocket.port)
    (hsp : x.seg.header.srcPort = inc.pair.remoteSocket.port)
    (hitem_mss : o.syn_mss = 0#u16 := by first | rfl | assumption) :
    OwedItemMatches o (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (rstTx net x.seg t (rstStamp present ecr) held (tsval := UInt32.ofNat tv.val))
      (rstMore inc x m)) := by
  have hinfo := TcpLayerTopCloseHelpers.network_of_endsToPair (hm.pair_eq hft)
  have hnet_eq : net = (match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hinfo.network_eq] at hnet; exact Option.some.inj hnet.symm
  have hf := rstTx_fields net x.seg t (rstStamp present ecr) held (tsval := UInt32.ofNat tv.val)
  have hn := rstTx_noAck_fields net x.seg t (rstStamp present ecr) held hnoack
    (tsval := UInt32.ofNat tv.val)
  unfold OwedItemMatches
  rw [hends]
  dsimp only
  refine {
    source := hinfo.local_address, destination := hinfo.remote_address, diffserv := ?_, ttl := ?_, source_port := ?_
    destination_port := ?_, sequence := ?_, acknowledgment := ?_, flags := ?_, window := ?_
    urgent := ?_, payload := ?_, options := ?_, bytes := ?_, dont_fragment := ?_, ect := ?_
    encodes := ?_
  }
  · have hds := hm.settings_sync.2.2.2.2.2.2.2.1
    show o.tos.val / 4 = diffservNow tcpEndpointConfig (entries inc.log ++ [.received x m])
    rw [diffservNow_snoc_received, hds, htos]
    exact TcpLayerTopCloseHelpers.tos_mask_div4 row.tos
  · intro v hv
    have httl := hm.settings_sync.2.2.2.2.2.2.2.2.1
    show v.val = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m])
    rw [ttlNow_snoc_received, httl, ← hhop, hv]
  · rw [hf.1, hdp, hinfo.local_port]
  · rw [hf.2.1, hsp, hinfo.remote_port]
  · rw [hn.1, hseq]; rfl
  · rw [hn.2.1, hak]
  · rw [hn.2.2, hfl, show (arrive.RST ||| arrive.ACK) = 20#u8 by
      rewrite [arrive.RST_eq, arrive.ACK_eq]; decide]
    rfl
  · exact hf.2.2.1
  · exact hf.2.2.2.1
  · exact hf.2.2.2.2.2
  · rw [hf.2.2.2.2.1, hpres, hval, hecr]
    cases present <;> rfl
  · show WireRoundTrip.encode net _ = WireRoundTrip.encode _ (WireRoundTrip.sent net _)
    rw [hnet_eq]
    exact (encode_sent_eq _ _).symm
  · rfl
  · show false = ((o.tos.val % 4 == 2) || (o.tos.val % 4 == 1))
    rw [htos, tos_mask_mod4]; rfl
  · have he := rstTx_encodes net x.seg t (rstStamp present ecr) held (tsval := UInt32.ofNat tv.val)
    rw [hnet_eq] at he ⊢
    exact he

/-- `owedItem_rstTx_noAck_ts` for an item with TSval 0. -/
theorem owedItem_rstTx_noAck {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} (o : Owed) (x : Rx) (m : RecvMore) (t : Nat) (present : Bool) (ecr : U32)
    (held : UInt32 → Bool)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hnet : network inc.pair = some net)
    (hnoack : x.seg.header.flags.ack = false)
    (hends : o.ends = row.ends) (htos : o.tos = row.tos &&& 252#u8)
    (hhop : o.hop_limit = row.hop_limit)
    (hpres : o.ts_present = present) (hval : o.ts_val = 0#u32) (hecr : o.ts_ecr = ecr)
    (hseq : o.seq = 0#u32)
    (hak : x.seg.header.seq + UInt32.ofNat x.seg.segLen = UInt32.ofNat o.ack.val)
    (hfl : o.flags = (arrive.RST ||| arrive.ACK))
    (hdp : x.seg.header.dstPort = inc.pair.localSocket.port)
    (hsp : x.seg.header.srcPort = inc.pair.remoteSocket.port)
    (hitem_mss : o.syn_mss = 0#u16 := by first | rfl | assumption) :
    OwedItemMatches o (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (rstTx net x.seg t (rstStamp present ecr) held) (rstMore inc x m)) := by
  have h := owedItem_rstTx_noAck_ts o x m t present ecr held hm hft hnet hnoack hends htos hhop hpres
    hval hecr hseq hak hfl hdp hsp
  rw [show (0#u32 : U32).val = 0 from rfl, show UInt32.ofNat 0 = (0 : UInt32) from rfl] at h
  exact h

/-! ## Facts the zero-MSS SYN-SENT branch reads -/

/-- `send_mss_for` reads neither the row's clock nor its `owes` flag. -/
theorem send_mss_for_frame {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (n : U64) (o : Bool) (mss : Option U16) (stamps : Bool) :
    arrive.Conn.send_mss_for bR bM eR eM { c with now := n, owes := o } mss stamps =
      arrive.Conn.send_mss_for bR bM eR eM c mss stamps := by
  rw [TcpEffect.send_mss_for_eq, TcpEffect.send_mss_for_eq]
  rfl

theorem isSome_map {α β : Type} (o : Option α) (f : α → β) :
    core.option.Option.is_some (o.map f) = core.option.Option.is_some o := by
  cases o <;> rfl

/-- A SYN-SENT row's Timestamps offer is that of the SYN in its log
(`RowMatchesInc.syn_sent_syns`), and a log in SYN-SENT holds a SYN of ours. -/
theorem ourTsOffered_of_row {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hst : row.state = .SynSent)
    (hph : phase inc.agreed inc.proto = .synSent) :
    TcpLayerUser.connSynTimestampOffer row = true → ourTsOffered inc.proto = true := by
  intro offer
  cases syns : ourSyns inc.proto with
  | nil =>
    unfold phase at hph
    rw [syns] at hph
    split at hph
    · cases hph
    · split at hph
      · cases hph
      · simp at hph
  | cons ours rest =>
    have member : ours ∈ ourSyns inc.proto := by rw [syns]; exact List.mem_cons_self ..
    have stamped := (hm.syn_sent_syns hst ours member).2.1
    rw [offer] at stamped
    unfold ourTsOffered
    rw [syns]
    simp [List.any_cons, stamped]

/-- RFC 9293 §3.10.7.3, fourth check, in SYN-SENT for a `<SYN>` without ACK or
RST: the segment is processed, or (`noSendRoom`, §3.7.1) answered with a
reset. -/
theorem actionOk_synSent_bare {net : TcpProtoSpec.Network} (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx)
    (hph : phase a p = .synSent) (hack : x.seg.header.flags.ack = false)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = true) :
    ActionOk net cfg a p x ↔
      (x.d.action = .process ∨
        (noSendRoom (pathLimit (cfg.pathVersion net.version) p) (tsUsedWith (ourTsOffered p) x.seg) x.seg =
          true ∧ x.d.action = .replyRst)) := by
  unfold ActionOk
  simp [hph, hack, hrst, hsyn]

private theorem tsValues_head_eq {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {segSpec : TcpProtoSpec.Segment}
    (hrep : TcpSegmentRfc.Rep decoded.options segSpec.options)
    (hstmp : seg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo))) :
    (segSpec.tsValues.map (·.1)).head? =
      seg.stamps.map (fun p => UInt32.ofNat p.1.val) := by
  have hts : segSpec.tsValues = segSpec.options.filterMap TcpSegmentRfc.tsOf := rfl
  rw [hts, List.head?_map, ← hrep.ts, hstmp]
  cases decoded.options.timestamps with
  | none => rfl
  | some ts0 => rfl

/-- The reset's Timestamps echo is the TSval of the segment it answers
(RFC 7323 §4.2). -/
theorem stamp_mem_tsValues {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {spec : TcpProtoSpec.Segment} {present : Bool} {ecr : U32} {e : UInt32}
    (hrep : TcpSegmentRfc.Rep decoded.options spec.options)
    (hst : sg.stamps = (decoded.options.timestamps.map fun ts => (ts.value, ts.echo)))
    (marks : TcpLayerTopHandshakeSynRecvTake.StampMarks sg present ecr)
    (same : rstStamp present ecr = some e) :
    e ∈ spec.tsValues.map (·.1) := by
  have head := tsValues_head_eq hrep hst
  rcases marks with ⟨_, rfl, -⟩ | ⟨echo, stamps, rfl⟩
  · simp [rstStamp] at same
  · simp only [rstStamp, ↓reduceIte, Option.some.injEq] at same
    subst same
    rw [stamps] at head
    exact List.mem_of_mem_head? (by rw [head]; rfl)

/-! ## A `<SYN>` without ACK that leaves no send room -/

variable {M Bf Rn Rw Ow : Type}

/-- The native zero-MSS `<SYN>` branch of `arrive.Conn.arrive_syn_sent`: no
ACK, no RST, a SYN, an effective send MSS of zero, and room in the reset
ring. -/
def SynSentZeroBareGuard {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn)
    (decoded : fictionet_proto_tcp.segment.Decoded) : Prop :=
  ((decoded.fields.flags &&& arrive.ACK) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.RST) != 0#u8) = false ∧
  ((decoded.fields.flags &&& arrive.SYN) != 0#u8) = true ∧
  arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss
    (core.option.Option.is_some decoded.options.timestamps) = ok 0#u64 ∧
  s.owed_len.val < ((owedLaw laws).view s.owed).length

/-- A quiet SYN-SENT row whose SYN was sent takes a `<SYN>` without ACK that
leaves no send room: RFC 9293 §3.10.7.3 with `noSendRoom` (§3.7.1), the row
stays in SYN-SENT and `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>` is queued.
`hpath`: the row's path MSS leaves room past the Timestamps option; `stampsOff`:
the row has no Timestamps in use. -/
theorem arrive_synSent_zeroMss_bare_taken
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroBareGuard laws s row decoded)
    (stampsOff : row.agreed.stamps = .Off) :
    TcpLayerTopHandshakeSynSentDue.TakenArriveObl mem laws config key cookieKey deviceMtu s l h now b := by
  refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast_taken rel target ?_ (TcpLayerArriveSynMtu.ceRoute_of_row rel target
      (fun e => nomatch state.symm.trans e) (fun e => nomatch state.symm.trans e)
      (fun e => nomatch state.symm.trans e) quiet
      (by unfold ClosingTimerInactive; rw [state]; simp))
  intro proto dg src dst net bytes sy ce base effective r t prelude hb addresses netRead datagram
    unicast synsRead _ baseObservation baseRel clock selected
  obtain ⟨p, packet, source, destination, selectedNet, selectedBytes, decoded, selectedSyns,
    input, addr, network, data, decode, syns, ignore, find, slot, _⟩ := selected
  have sameDatagram : packet = dg := by
    have equal := input.symm.trans hb
    cases equal
    rfl
  subst packet
  rw [addresses] at addr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addr)
  rw [netRead] at network
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj network)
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
  obtain ⟨sg, segment, _, ackBits, flags, _, _, _, _, _⟩ :=
    TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes dataFits
  have notIgnored : syn_ignored sg.flags sy net = ok false := by rw [flags]; exact ignore
  obtain ⟨noAck, noRst, synSet, zero, originalRoom⟩ := controls hb addresses netRead datagram decode
  rw [← flags] at noAck noRst synSet
  obtain ⟨spec, received, _, optionsRep, dataEq, _, _, _, _, textEq, stampsEq, flagSpec, seqSpec, specAck, _,
    sourcePort, destPort⟩ := decode_received_ok_spec_facts decode segment
  have textBound : sg.text.val < 4294967296 := by
    have := TcpLayerTopCloseArriveTwClassify.seg_text_le_65535 received dataEq textEq
    omega
  have zeroAt : ∀ (n : U64) (o : Bool), arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := n, owes := o }
      decoded.options.mss (core.option.Option.is_some sg.stamps) = ok 0#u64 := by
    intro n o
    rw [send_mss_for_frame, stampsEq, isSome_map]
    exact zero
  have wireAck : spec.header.flags.ack = ((sg.flags &&& arrive.ACK) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_ack sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.ACK))
  have wireRst : spec.header.flags.rst = ((sg.flags &&& arrive.RST) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_rst sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.RST))
  have wireSyn : spec.header.flags.syn = ((sg.flags &&& arrive.SYN) != 0#u8) := by
    rw [flagSpec]
    exact TcpLayerArrive.ok_inj ((TcpLayerArrive.has_syn sg.flags).symm.trans
      (TcpLayerHas.has_eq sg.flags arrive.SYN))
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
  let x : Rx :=
    { t := t
      bytes := tcpOcts bytes.val
      arrival := dgArrival dg net spec
      d :=
        { rcvNxt := rxRcvNxt row
          rcvWnd := rxRcvWnd row
          inWindow := spec.isSyn
          tsVal := none
          invalidate := false
          verdict := .outsideWindow
          action := .replyRst
          ceHonored := false
          queued := ((receiveState inc.agreed inc.proto).map (·.queued)).getD []
          rstEcho := if spec.header.flags.rst then (spec.tsValues.map (·.2)).head? else none } }
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have reading : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)) := by
    rw [hb, remoteAddr, localAddr]
    refine (below_transport_exact h proto dg addresses netRead datagram).trans ?_
    simp only [Rx.input, x, m, dgArrival, source]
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
  have bound := (rows.slot_wf at_ row slot).connected fourTuple
  have cycle := bound.iss_min
  have issUna := bound.iss_le_una
  have unaNext := bound.una_le_next
  have nextMax := bound.next_le_max
  have maxLimit := bound.max_lt_limit
  have flight := bound.send_room
  have cycleValue : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  rw [cycleValue] at cycle
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have unaLimit : row.send.una.val < 2 ^ 62 := by rw [limit] at maxLimit; omega
  have una := (rows.syn_una_iss_sync at_ row slot fourTuple).1 (Or.inl state)
  have maxBound := ((rows.pre_sync_clean at_ row slot).2.2 state).2.2.1
  have maxEq : row.send.max.val = row.send.iss.val + 1 := by omega
  obtain ⟨reply, resetRun, replyValue⟩ := reset_for_noAck_spec sg noAck noRst textBound
  have nativeArrive : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row decoded.options.mss decoded.options.window_scale
      decoded.options.sack_permitted sg bytes 0#u8 = ok (.ResetAck reply, { row with owes := true }) := by
    rw [TcpLayerTopHandshakeSynSentProcessStep.arrive_syn_sent_zeroMss_bare_spec _ _ _ _ row _ _ _ sg bytes
      0#u8 noAck noRst synSet (zeroAt row.now true), resetRun, bind_ok]
  have phaseSent := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have hours : TcpLayerUser.connSynTimestampOffer row = true → ourTsOffered inc.proto = true :=
    ourTsOffered_of_row matched state phaseSent
  have hseqX : x.seg.header.seq = UInt32.ofNat sg.seq.val := seqSpec
  have hackX : x.seg.header.ack = UInt32.ofNat sg.ack.val := specAck
  have hflagX : x.seg.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := flagSpec
  have ackOff : x.seg.header.flags.ack = false := wireAck.trans noAck
  have rstOff : x.seg.header.flags.rst = false := wireRst.trans noRst
  have synOn : x.seg.header.flags.syn = true := wireSyn.trans synSet
  have clean := (rows.pre_sync_clean at_ row slot).2.2 state
  obtain ⟨act, actOk, -, -, -, processed⟩ := TcpLayerTopHandshakeSynSentClassify.classify_synSent (net := netSwap (TcpSegmentRfc.netOf net))
    (config.receive_bytes (slotRecordId at_ row)) key matched decoded sg bytes 0#u8 (.ResetAck reply) x state sent
    (by omega) (by rw [cycleValue]; exact cycle) (by have := maxLimit; rw [limit] at this ⊢; omega)
    una clean.1 clean.2.2.2.2 hseqX hackX hflagX textEq textBound (Slice.len bytes) optionsRep segment
    hpath
    (by revert reverseNetwork; cases net <;> cases row.ends.network <;> intro h <;> first | rfl | exact h.elim)
    hours (fun h => by rw [ackOff] at h; cases h) nativeArrive
  have noRoom : noSendRoom (pathLimit ((tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).pathVersion (netSwap (TcpSegmentRfc.netOf net)).version)
      inc.proto) (tsUsedWith (ourTsOffered inc.proto) x.seg) x.seg = true := by
    rcases (actionOk_synSent_bare _ inc.agreed inc.proto { x with d := { x.d with action := act } }
      phaseSent ackOff rstOff synOn).mp actOk with
      proc | ⟨room, -⟩
    · cases (processed proc).1
    · exact room
  have action : ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x :=
    (actionOk_synSent_bare _ inc.agreed inc.proto x phaseSent ackOff rstOff synOn).mpr
      (Or.inr ⟨noRoom, rfl⟩)
  have outside : x.d.inWindow = x.seg.isSyn := rfl
  have challenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x := by
    simp [ChallengeArrivalOk, x]
  have echo : if x.seg.header.flags.rst then OptionChoice (x.seg.tsValues.map (·.2)) x.d.rstEcho
      else x.d.rstEcho = none := by
    dsimp only [x, Rx.seg, dgArrival]
    by_cases reset : spec.header.flags.rst = true
    · simpa only [reset, ↓reduceIte] using
        TcpLayerTopDataGeneralRxRecv.optionChoice_head (spec.tsValues.map (·.2))
    · simp only [reset, Bool.false_eq_true, ↓reduceIte]
  have returnRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood := by
    change false = true → _
    intro impossible
    cases impossible
  have receivedInput : ∀ n, HostForm.network inc.pair = some n → Received n x.bytes (.accept x.seg) := by
    intro n same
    rw [pairNetwork] at same
    cases same
    exact received
  have readAction : ∀ n, HostForm.network inc.pair = some n →
      if discardsSyn x.arrival || (x.seg.header.flags.syn && n.localGroup) then
        x.d.action = .dropSilent else ActionOk (netSwap (TcpSegmentRfc.netOf net)) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x := by
    intro n found
    rw [pairNetwork] at found
    cases found
    have kept : discardsSyn x.arrival = false := noIgnore
    have unicast : (x.seg.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup) = false :=
      localAdmitted
    simp only [kept, unicast, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact action
  obtain ⟨nativeClock, _, nativeTime, _, _⟩ :=
    TcpLayerStepClock.step_clock_spec mem base effective
  have clockAtMax : nativeClock.val = max (callTime effective) base.clock.val :=
    nativeTime.trans (Nat.max_comm _ _)
  have nativeAt : nativeClock.val = t := by
    rw [clockAtMax, baseRel.clock_inv.clock_eq]
    exact clock
  have oldClock : row.now.val ≤ nativeClock.val :=
    (baseRel.clock_inv.row_now_le at_ row slot).trans (by rw [clockAtMax]; exact Nat.le_max_right _ _)
  have quietAtClock : ¬ (row.timers.wake ≤ nativeClock ∧ row.timers.wake < seq.FAR) := by
    rintro ⟨due, finite⟩
    have dueTime : row.timers.wake.val ≤ nativeClock.val := due
    rw [nativeAt] at dueTime
    exact quiet ⟨dueTime, finite⟩
  have nativeFind : Tcp.find_for mem { base with clock := nativeClock } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerFindFor.find_for_same find rfl
  have notTimeWait : row.state ≠ .TimeWait := by
    rw [state]
    intro impossible
    cases impossible
  have far : ¬ (nativeClock = seq.FAR ∧ row.incarnation.tw_at_far = true) := by
    rintro ⟨_, flag⟩
    have twFar : row.incarnation.tw_at_far = false := (notBefore.time_wait_only at_ row slot
      ⟨notTimeWait, Or.inl (by rw [state]; exact conn.State.noConfusion)⟩).2
    rw [twFar] at flag
    cases flag
  have room : base.owed_len.val < ((owedLaw laws).view base.owed).length := by
    cases ce
    · have eq := baseObservation.1.1
      have owedEq : base.owed = s.owed :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed) eq).trans (by split <;> rfl)
      have lenEq : base.owed_len = s.owed_len :=
        (congrArg (fun host : Tcp M Bf Rn Rw Ow => host.owed_len) eq).trans (by split <;> rfl)
      rw [owedEq, lenEq]
      exact originalRoom
    · have eq := baseObservation.1
      subst base
      exact originalRoom
  have geometry := baseRel.clock_inv
  obtain ⟨after, rowsFinal, ends, present, ecr, tos, item, reply', take, frame, count, atRow, other,
    ⟨cap, len, older, queuedItem⟩, endRead, marks, tosRead, replyRun, itemEnds, itemTos, itemHop,
    itemPresent, itemStamp, itemEcho, itemMss, itemSeq, itemAck, itemFlags⟩ :=
    TcpLayerTopHandshakeSynSentProcessStep.take_general_synSent_zeroMss_bare
      mem laws base net bytes sy ce effective decode segment notIgnored nativeFind slot state sent
      clockAtMax oldClock quietAtClock far unaLimit una textBound noAck noRst synSet
      (zeroAt nativeClock true)
      geometry.owed_cap_pos geometry.owed_cap_ok geometry.owed_start_lt room
      stampsOff
  have sameReply : reply' = reply := by
    have equal := TcpLayerArrive.ok_inj (replyRun.symm.trans resetRun)
    cases equal
    rfl
  have endMatch : ends = row.ends :=
    TcpLayerArrive.ok_inj (endRead.symm.trans (ends_of_eq_row_ends reverseNetwork
      sourceEq.symm destEq.symm))
  have tosMatch : tos = row.tos &&& 252#u8 :=
    TcpLayerArrive.ok_inj (tosRead.symm.trans (tx_tos_rst_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := nativeClock, owes := true }))
  let hold := rstHeld inc.agreed (inc.proto ++ [.received x])
  have ackField : x.seg.header.seq + UInt32.ofNat x.seg.segLen = UInt32.ofNat item.ack.val := by
    rw [itemAck, sameReply]
    show spec.header.seq + UInt32.ofNat spec.segLen = UInt32.ofNat reply.val
    rw [replyValue]
    unfold Segment.segLen
    rw [seqSpec, ← textEq, flagSpec]
    apply UInt32.toNat_inj.mp
    simp only [UInt32.toNat_add, UInt32.toNat_ofNat']
    omega
  have itemMatches := owedItem_rstTx_noAck item x m t present ecr hold matched fourTuple pairNetwork
    ackOff (itemEnds.trans endMatch) (itemTos.trans tosMatch) itemHop itemPresent itemStamp itemEcho
    itemSeq ackField itemFlags ports.1 ports.2.1
  have stampEcho : x.seg.header.flags.ack = false → ∀ e, rstStamp present ecr = some e →
      e ∈ x.seg.tsValues.map (·.1) := fun _ e same => stamp_mem_tsValues optionsRep stampsEq marks same
  have noPeer := TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched
  have notCrossing :=
    TcpLayerTopHandshakeSynSentDropSpec.crossingSynAck_false_of_peerSyn_none noPeer x
  have receive := TcpLayerTopHandshakeSynSentRecv.recvOk_preSync_np _ _ inc.agreed inc.proto x
    noPeer (by change RxAction.replyRst ≠ .process; decide)
    (receivedInput _ pairNetwork) echo rfl rfl rfl rfl rfl
    (readAction _ pairNetwork) rfl outside
  have phaseEq := TcpLayerTopHandshakeSynSentDropStep.phase_synSent_of_row matched state sent
  have phaseStarted : phase inc.agreed inc.proto ≠ .start := by rw [phaseEq]; decide
  have reports : (row.reports.pending || base.reports_owed) = base.reports_owed := by
    cases pending : base.reports_owed
    · rw [baseRel.host_queue.reports_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have advice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases pending : base.advice_owed
    · rw [baseRel.host_queue.advice_owed_sound pending at_ row slot]; rfl
    · exact Bool.or_true _
  have ip := TcpLayerTopDataReclaim.abortRstMore_ipFields tcpEndpointConfig
    inc.pair.localSocket.address (entries inc.log ++ [.received x m])
  have bounds : TcpLayerTopFrame.RowBounds row :=
    TcpLayerTopFrame.rowBounds_of_rowsInv rows slot fourTuple
  have timeEq : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ prelude) effective = t := clock
  have stateFacts := matched.state_sync fourTuple
  have notTw : timeWait inc.agreed inc.proto = false := by rw [stateFacts.1, state]
  have notLastAck : lastAck inc.agreed inc.proto = false := by rw [stateFacts.2.2.1, state]
  have flightBound : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤
        2147483648 := by
    intro _
    have sync := matched.snd_sync fourTuple sent
    rw [sync.2.1, sync.2.2.1, UInt32.toNat_sub]
    simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
    omega
  have hostTimes : ∀ e ∈ toHostLog (l ++ prelude), ∀ te, e.time = some te → te ≤ t := by
    intro e member te recorded
    have before := baseRel.clock_inv.host_time_le e member te recorded
    rw [← nativeAt, clockAtMax]
    exact Nat.le_trans before (Nat.le_max_right _ _)
  obtain ⟨-, -, noPending, -⟩ := TcpLayerTopHandshakeConnRstLog.connRst_hostReads_rstTx
    (stamp := rstStamp present ecr) (hold := hold) (more := rstMore inc x m)
    reads matched.in_names list pairNetwork hostTimes rfl matched.not_ended
    matched.not_awaiting_rst matched.not_pending_abort notLastAck notTw matched.no_abort_call
    matched.no_pending_obl phaseStarted flightBound matched.path_room
    (by
      cases net <;> simp only [Network.version, LocalConfig.pathVersion,
        fixedHeaderLen, netSwap, TcpSegmentRfc.netOf]
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v4
          rel.clock_inv.device_mtu_range (fun e => nomatch e)
      · exact TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range .v6
          rel.clock_inv.device_mtu_range
          (fun _ => (matched.v6_version fourTuple pairNetwork rfl).imp id
            (fun _ => by omega))) rfl
    challenge receive rfl stampEcho
    (fun _ => .inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
      (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched)⟩)
      (fun _ h => (h rfl).elim)
    notCrossing ports returnRoute dispatch (rstHeld_ok _ _) rfl ip rows.handOffs_complete
  have matchedAfter := TcpLayerTopHandshakeSynSentConnRstRow.rowMatchesInc_snoc_synSent_connRst_rstTx
    (bufLaw laws) (runsLaw laws) (t := t) (row := { row with now := nativeClock }) state
    (TcpLayerTopTimersTickRfc.rmi_now_bump matched oldClock) rfl rfl bounds noPending
  have step := TcpLayerTopHandshakeConnRstStep.connRst_step_rel_rstTx
    (s' := after) (x := x) (m := m) (stamp := rstStamp present ecr) (hold := hold)
    (more := rstMore inc x m) (item := item) (ow := true) (hs'_gen := by rw [frame])
    (hs'_ck := by rw [frame]) (hs'_am := by rw [frame]) (hs'_dev := by rw [frame])
    baseRel reads rows notBefore due slot (Or.inl state) list matched phaseStarted pairNetwork
    rfl stampEcho
    (fun _ => .inr ⟨rfl, TcpLayerTopHandshakeSynSentRecv.tsOkNow_false_of_peerSyn_none _
      (TcpLayerTopHandshakeSynSentDropRow.peerSyn_none_of_synSent state matched)⟩)
      (fun _ h => (h rfl).elim)
    notCrossing clock.symm reading ports returnRoute dispatch challenge receive
    (rstHeld_ok _ _) rfl ip (by rw [frame]; exact clockAtMax) (by rw [frame]) cap len room
    older queuedItem (by rw [timeEq]; exact itemMatches) (by rw [frame]) (by rw [frame])
    (by rw [frame]; exact reports) (by rw [frame]; exact advice) (by rw [frame]) (by rw [frame])
    (by rw [frame]; exact count) (fun j ne => by rw [frame]; exact other j ne)
    nativeClock oldClock (by rw [frame]) (by rw [frame]; exact atRow) (fun _ => rfl)
    (by rw [timeEq]; exact matchedAfter)
  obtain ⟨related, atTime, onTime⟩ := step
  rw [clock] at related atTime onTime
  exact ⟨at_, after, _, take, related, atTime, onTime⟩


#print axioms reset_for_noAck_spec
#print axioms owedItem_rstTx_noAck
theorem arrive_synSent_zeroMss_bare
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl} {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (target : TargetsRow mem s b at_ row hasFin)
    (state : row.state = .SynSent) (sent : row.send.iss.val < row.send.max.val)
    (quiet : ¬ (row.timers.wake.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now ∧
      row.timers.wake < seq.FAR))
    (hpath : 12 < row.send_cold.path_mss.val)
    (controls : ∀ {proto dg src dst net bytes decoded},
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
      SynSentZeroBareGuard laws s row decoded)
    (stampsOff : row.agreed.stamps = .Off) :
    ArriveObl mem laws config key cookieKey deviceMtu s l h now b :=
  (arrive_synSent_zeroMss_bare_taken rel target state sent quiet hpath controls stampsOff).toArriveObl

#print axioms arrive_synSent_zeroMss_bare

end TcpLayerTopHandshakeSynSentZeroMss
