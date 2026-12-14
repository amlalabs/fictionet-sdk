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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Reclaim.NoPendingSnocNonClosed
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # The reset a SYN-RECEIVED row owes for a bad ACK, as the host queues it

RFC 9293 §3.10.7.4 (SYN-RECEIVED, fifth check): an <ACK> at or below SND.UNA
is answered with `<SEQ=SEG.ACK><CTL=RST>`. `Tcp.take_general` queues it with
`Tcp.owe_with_ts`: the row's ends, the row's TOS with the ECN bits cleared,
the row's hop limit, and a Timestamps option `<TSval=0, TSecr=e>` when the
segment carried TSval `e` (RFC 7323 §4.2).

* `tx_tos_rst_spec`: `conn.Conn.tx_tos` of a reset is the row's TOS with the
  ECN bits cleared.
* `tos_mask_mod4`: that TOS carries no ECN codepoint.
* `encode_sent_eq`: `WireRoundTrip.encode` reads no framing field `sent` sets.
* `rstStamp`: the reset's Timestamps echo from what `take_general` reads.
* `rstMore`: the reset's IP-level send facts, read off the record's log with
  the arrival (`TcpLayerTopDataReclaim.abortRstMore`).
* `owedItem_replyRst`: the queued item matches the reset the record's log
  sends (`OwedItemMatches ... (.conn ...)`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopHandshakeSynRecvRstRfc (replyRstTx replyRstBase rstOpts replyRstTx_fields
  replyRstTx_encodes)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmRstItem

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A TOS with the ECN bits cleared carries no ECN codepoint. -/
theorem tos_mask_mod4 (v : U8) : (v &&& 252#u8).val % 4 = 0 := by
  let a : BitVec 8 := v.bv
  let b : BitVec 8 := (252#u8).bv
  let c : BitVec 8 := (3#u8).bv
  have h1 : (a &&& b) &&& c = 0#8 := by
    rw [BitVec.and_assoc]
    have : b &&& c = 0#8 := by decide
    rw [this, BitVec.and_zero]
  have h2 : ((a &&& b) &&& c).toNat = 0 := by rw [h1]; rfl
  rw [BitVec.toNat_and] at h2
  have hc3 : c.toNat = 3 := by decide
  rw [hc3] at h2
  have h3 : (a &&& b).toNat &&& 3 = (a &&& b).toNat % 4 := by
    simpa using (Nat.and_two_pow_sub_one_eq_mod (a &&& b).toNat 2)
  change (a &&& b).toNat % 4 = 0
  rw [← h3]; exact h2

/-- `encode` reads no framing field `sent` sets. -/
theorem encode_sent_eq (net : Network) (s : Segment) :
    WireRoundTrip.encode net (WireRoundTrip.sent net s) = WireRoundTrip.encode net s := by
  have hframe : ∀ c, WireRoundTrip.frame (WireRoundTrip.sent net s) c = WireRoundTrip.frame s c :=
    fun _ => rfl
  have hraw : WireRoundTrip.raw (WireRoundTrip.sent net s) = WireRoundTrip.raw s := by
    unfold WireRoundTrip.raw
    rw [hframe 0]; rfl
  have hchk : WireRoundTrip.checksumOf net (WireRoundTrip.sent net s) =
      WireRoundTrip.checksumOf net s := by
    unfold WireRoundTrip.checksumOf
    rw [hraw]
  unfold WireRoundTrip.encode
  rw [hchk, hframe]; rfl

/-- The reset's Timestamps echo: the segment's TSval when it carried one. -/
def rstStamp (present : Bool) (ecr : U32) : Option UInt32 :=
  if present then some (UInt32.ofNat ecr.val) else none

/-- The reset's IP-level send facts, read off the record's log with the arrival. -/
def rstMore (inc : Inc Msg) (x : Rx) (m : RecvMore) : SendMore :=
  TcpLayerTopDataReclaim.abortRstMore tcpEndpointConfig inc.pair.localSocket.address
    (entries inc.log ++ [.received x m])

theorem diffservNow_snoc_received (inc : Inc Msg) (x : Rx) (m : RecvMore) :
    diffservNow tcpEndpointConfig (entries inc.log ++ [.received x m]) =
      diffservNow tcpEndpointConfig (entries inc.log) := by
  unfold diffservNow settingsNow
  rw [Settings.read_append]
  rfl

theorem ttlNow_snoc_received (inc : Inc Msg) (x : Rx) (m : RecvMore) :
    ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) =
      ttlNow tcpEndpointConfig (entries inc.log) := by
  unfold ttlNow settingsNow
  rw [Settings.read_append]
  rfl

/-- The item `owe_with_ts` queues for a SYN-RECEIVED row's reset matches the
reset `replyRstTx` the record's log sends, with the item's TSval `tv`. -/
theorem owedItem_replyRst_ts {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} (o : Owed) (x : Rx) (m : RecvMore) (t : Nat) (present : Bool) (ecr : U32)
    (held : UInt32 → Bool)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hnet : network inc.pair = some net)
    (hends : o.ends = row.ends) (htos : o.tos = row.tos &&& 252#u8)
    (hhop : o.hop_limit = row.hop_limit)
    (hpres : o.ts_present = present) {tv : U32} (hval : o.ts_val = tv) (hecr : o.ts_ecr = ecr)
    (hseq : x.seg.header.ack = UInt32.ofNat o.seq.val) (hack : o.ack = 0#u32)
    (hfl : o.flags = arrive.RST)
    (hdp : x.seg.header.dstPort = inc.pair.localSocket.port)
    (hsp : x.seg.header.srcPort = inc.pair.remoteSocket.port)
    (hitem_mss : o.syn_mss = 0#u16 := by first | rfl | assumption) :
    OwedItemMatches o (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (replyRstTx net x.seg t (rstStamp present ecr) held (tsval := UInt32.ofNat tv.val))
      (rstMore inc x m)) := by
  have hinfo := TcpLayerTopCloseHelpers.network_of_endsToPair (hm.pair_eq hft)
  have hnet_eq : net = (match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hinfo.network_eq] at hnet; exact Option.some.inj hnet.symm
  have hf := replyRstTx_fields net x.seg t (rstStamp present ecr) held (tsval := UInt32.ofNat tv.val)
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
  · rw [hf.2.2.1, hseq]
  · rw [hf.2.2.2.1, hack]; rfl
  · rw [hf.2.2.2.2.1, hfl, show arrive.RST = 4#u8 by rewrite [arrive.RST_eq]; rfl]; rfl
  · exact hf.2.2.2.2.2.1
  · exact hf.2.2.2.2.2.2.1
  · exact hf.2.2.2.2.2.2.2.2
  · rw [hf.2.2.2.2.2.2.2.1, hpres, hval, hecr]
    cases present <;> rfl
  · show WireRoundTrip.encode net _ = WireRoundTrip.encode _ (WireRoundTrip.sent net _)
    rw [hnet_eq]
    exact (encode_sent_eq _ _).symm
  · rfl
  · show false = ((o.tos.val % 4 == 2) || (o.tos.val % 4 == 1))
    rw [htos, tos_mask_mod4]; rfl
  · have he := replyRstTx_encodes net x.seg t (rstStamp present ecr) held (tsval := UInt32.ofNat tv.val)
    rw [hnet_eq] at he ⊢
    exact he


/-- `owedItem_replyRst_ts` for an item with TSval 0. -/
theorem owedItem_replyRst {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} (o : Owed) (x : Rx) (m : RecvMore) (t : Nat) (present : Bool) (ecr : U32)
    (held : UInt32 → Bool)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hnet : network inc.pair = some net)
    (hends : o.ends = row.ends) (htos : o.tos = row.tos &&& 252#u8)
    (hhop : o.hop_limit = row.hop_limit)
    (hpres : o.ts_present = present) (hval : o.ts_val = 0#u32) (hecr : o.ts_ecr = ecr)
    (hseq : x.seg.header.ack = UInt32.ofNat o.seq.val) (hack : o.ack = 0#u32)
    (hfl : o.flags = arrive.RST)
    (hdp : x.seg.header.dstPort = inc.pair.localSocket.port)
    (hsp : x.seg.header.srcPort = inc.pair.remoteSocket.port)
    (hitem_mss : o.syn_mss = 0#u16 := by first | rfl | assumption) :
    OwedItemMatches o (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (replyRstTx net x.seg t (rstStamp present ecr) held) (rstMore inc x m)) := by
  have h := owedItem_replyRst_ts o x m t present ecr held hm hft hnet hends htos hhop hpres hval hecr
    hseq hack hfl hdp hsp
  rw [show (0#u32 : U32).val = 0 from rfl, show UInt32.ofNat 0 = (0 : UInt32) from rfl] at h
  exact h

/-- A row's reset TSval (`resetTimestampValue`) with Timestamps in use is the RFC clock of
its connection at the row's clock (RFC 7323 section 4.3). -/
theorem resetTimestampValue_tsValue {B E : Type} {rb : Usize} {key : Std.Array U8 32#usize}
    {net : Network} {dp sp : UInt16} {t : Nat} (c : conn.Conn B E)
    (hlive : c.state ≠ .Closed ∧ c.state ≠ .Listen) (hon : c.agreed.stamps = .On)
    (hoff : c.send_cold.ts_offset.val = tcpTsOffset key net dp sp % 4294967296)
    (hclock : c.now.val = t) :
    UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c).val =
      (tcpLocalConfigOf rb deviceMtu key).tsValue net dp sp t := by
  have hon' : c.incarnation.agreed.stamps = .On := hon
  have hrv : TcpLayerTopCloseSpec.resetTimestampValue c = TcpLayerTopCloseSpec.txTimestampValue c := by
    unfold TcpLayerTopCloseSpec.resetTimestampValue TcpLayerTopCloseSpec.negotiatedResetTimestampValue
    cases hs : c.incarnation.state <;>
      first
        | exact absurd hs hlive.1
        | exact absurd hs hlive.2
        | simp only [hon']
  rw [hrv]
  apply UInt32.toNat_inj.mp
  simp only [TcpLayerTopCloseSpec.txTimestampValue, LocalConfig.tsValue, tcpLocalConfigOf,
    UScalar.ofNatCore_val_eq, UInt32.toNat_ofNat', UInt32.toNat_add, id_eq, Nat.zero_add, hoff,
    hclock, Nat.reducePow]
  omega

variable {M Bf Rn Rw Ow : Type}

/-- The reset TSval `tv` of a row `c` read off the live row `row` of its slot and its
record's log, as the reset traces take it (`SendRules`, RFC 7323 sections 3.2 and 4.3): with
Timestamps in use, the RFC clock of the connection at `c`'s clock, with the timestamp clock
bound of the log; otherwise 0 with no Timestamps in use on any log. -/
theorem resetTsval_ok {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row c : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network}
    {dp sp : UInt16} {t : Nat}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ row)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (four : HasFourTuple row.state) (hnss : row.state ≠ .SynSent)
    (hnet : network inc.pair = some net)
    (hdp : dp = inc.pair.localSocket.port) (hsp : sp = inc.pair.remoteSocket.port)
    (hstate : c.state = row.state) (hstamps : c.agreed.stamps = row.agreed.stamps)
    (hoffset : c.send_cold.ts_offset = row.send_cold.ts_offset) (hclock : c.now.val = t) :
    (UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c).val =
        (tcpLocalConfigOf config.receive_bytes deviceMtu key).tsValue net dp sp t ∨
      (UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c).val = 0 ∧
        ∀ p, tsOkNow inc.agreed p = false)) ∧
    (UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c).val ≠ 0 →
      TsClockOk (tcpLocalConfigOf config.receive_bytes deviceMtu key).clock 0 (bytesSent inc.proto) mslMs) := by
  have hlive : c.state ≠ .Closed ∧ c.state ≠ .Listen := by
    rw [hstate]
    exact ⟨fun h0 => by rw [h0] at four; exact four, fun h0 => by rw [h0] at four; exact four⟩
  have hoff0 := hRows.ts_offset_sync at_ row hslot four
  have hinfo := TcpLayerTopCloseHelpers.network_of_endsToPair (hm.pair_eq four)
  have hnet_eq : net = (match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hinfo.network_eq] at hnet; exact Option.some.inj hnet.symm
  have hoff : row.agreed.stamps = .On →
      c.send_cold.ts_offset.val = tcpTsOffset key net dp sp % 4294967296 := by
    intro hon
    have hoff1 := hoff0 (Or.inl hon)
    dsimp only at hoff1
    rw [hoffset, hdp, hsp, hinfo.local_port, hinfo.remote_port, hnet_eq]
    exact hoff1
  cases hon : row.agreed.stamps with
  | On =>
    have hcon : c.agreed.stamps = .On := hstamps.trans hon
    have hstep := (hm.ts_sync four hon).2.2.2.1
    refine ⟨Or.inl (resetTimestampValue_tsValue c hlive hcon (hoff hon) hclock), fun _ => ?_⟩
    exact TcpLayerTopTimersSendRfc.tsClockOk_of_bytesSent_step inc.proto (fun t0 => by
      rw [show (2 : Nat) ^ 31 = 2147483648 from rfl]
      exact hstep t0)
  | Off =>
    have hcoff : c.incarnation.agreed.stamps = .Off := hstamps.trans hon
    have hzero : TcpLayerTopCloseSpec.resetTimestampValue c = 0#u32 := by
      unfold TcpLayerTopCloseSpec.resetTimestampValue TcpLayerTopCloseSpec.negotiatedResetTimestampValue
      cases hs : c.incarnation.state <;> simp only [hcoff]
    have hv : UInt32.ofNat (TcpLayerTopCloseSpec.resetTimestampValue c).val = 0 := by
      rw [hzero]; rfl
    have htsok := (hm.agreed_sync four hnss).2.2.2.1
    rw [hon] at htsok
    refine ⟨Or.inr ⟨hv, fun p => ?_⟩, fun h0 => absurd hv h0⟩
    simp [tsOkNow, htsok]

end TcpLayerTopHandshakeSynRecvArmRstItem
