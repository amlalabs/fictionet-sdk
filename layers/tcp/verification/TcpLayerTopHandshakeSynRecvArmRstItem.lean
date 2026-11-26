import TcpLayerTopHandshakeSynRecvRstArm
import TcpLayerTopCloseHelpers
import TcpLayerTopDataReclaim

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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvArmRstItem

/-- `tx_tos` of a reset: the row's TOS with the ECN bits cleared. -/
theorem tx_tos_rst_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    conn.Conn.tx_tos iR iM eR eM c 0#u64 0#u64 arrive.RST = ok (c.tos &&& 252#u8) := by
  unfold conn.Conn.tx_tos
  cases c.agreed.ecn with
  | Off => simp [bind_ok]
  | On =>
    have hbit : (arrive.RST &&& (arrive.SYN ||| arrive.RST) != 0#u8) = true := by
      unfold arrive.SYN arrive.RST; decide
    simp [bind_ok, lift, hbit]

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
  unfold diffservNow lastCall; rw [List.reverse_append, List.filterMap_append]; simp

theorem ttlNow_snoc_received (inc : Inc Msg) (x : Rx) (m : RecvMore) :
    ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m]) =
      ttlNow tcpEndpointConfig (entries inc.log) := by
  unfold ttlNow lastCall; rw [List.reverse_append, List.filterMap_append]; simp

/-- The item `owe_with_ts` queues for a SYN-RECEIVED row's reset matches the
reset `replyRstTx` the record's log sends. -/
theorem owedItem_replyRst {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {net : Network} (o : Owed) (x : Rx) (m : RecvMore) (t : Nat) (present : Bool) (ecr : U32)
    (held : UInt32 → Bool)
    (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hnet : network inc.pair = some net)
    (hends : o.ends = row.ends) (htos : o.tos = row.tos &&& 252#u8)
    (hhop : o.hop_limit = row.hop_limit)
    (hpres : o.ts_present = present) (hval : o.ts_val = 0#u32) (hecr : o.ts_ecr = ecr)
    (hseq : x.seg.header.ack = UInt32.ofNat o.seq.val) (hack : o.ack = 0#u32)
    (hfl : o.flags = arrive.RST)
    (hdp : x.seg.header.dstPort = inc.pair.localSocket.port)
    (hsp : x.seg.header.srcPort = inc.pair.remoteSocket.port) :
    OwedItemMatches o (.conn inc.pair.localSocket.address inc.pair.remoteSocket.address
      (replyRstTx net x.seg t (rstStamp present ecr) held) (rstMore inc x m)) := by
  have hinfo := TcpLayerTopCloseHelpers.network_of_endsToPair (hm.pair_eq hft)
  have hnet_eq : net = (match row.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hinfo.1] at hnet; exact Option.some.inj hnet.symm
  have hf := replyRstTx_fields net x.seg t (rstStamp present ecr) held
  unfold OwedItemMatches
  rw [hends]
  dsimp only
  refine ⟨hinfo.2.1, hinfo.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hds := hm.settings_sync.2.2.2.2.2.2.2.2.1
    show o.tos.val / 4 = diffservNow tcpEndpointConfig (entries inc.log ++ [.received x m])
    rw [diffservNow_snoc_received, hds, htos]
    exact TcpLayerTopCloseHelpers.tos_mask_div4 row.tos
  · intro v hv
    have httl := hm.settings_sync.2.2.2.2.2.2.2.2.2.1
    show v.val = ttlNow tcpEndpointConfig (entries inc.log ++ [.received x m])
    rw [ttlNow_snoc_received, httl, ← hhop, hv]
  · rw [hf.1, hdp, hinfo.2.2.2.1]
  · rw [hf.2.1, hsp, hinfo.2.2.2.2.1]
  · rw [hf.2.2.1, hseq]
  · rw [hf.2.2.2.1, hack]; rfl
  · rw [hf.2.2.2.2.1, hfl, show arrive.RST = 4#u8 by unfold arrive.RST; rfl]; rfl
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
  · have he := replyRstTx_encodes net x.seg t (rstStamp present ecr) held
    rw [hnet_eq] at he ⊢
    exact he

end TcpLayerTopHandshakeSynRecvArmRstItem
