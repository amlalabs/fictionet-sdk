import Library
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.Icmp.PathMtu
import TcpLayer.Effect.Output.Options
import TcpLayer.Effect.Output.Outgoing
import TcpLayer.Effect.Output.ShiftFor
import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.SynSent.ZeroMss
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff

/-! # Device-MTU MSS readbacks and send/receive MSS separation

Companion theorems for per-call device IP MTU selection:

- `device_mss_readback`: exact readback of `conn.device_mss` from accepted device
  IP MTU and family header widths (`20` IPv4 / `40` IPv6 + `20` TCP), capped by
  `segment.max_segment_len` (`65515` IPv4 / `65535` IPv6), with `mtu = 0` giving
  the standalone defaults (`1460` / `1220`), and exact non-truncating wire `u16`
  cast.
- `deviceMss_gt_12_of_valid`, `deviceMss_gt_12_of_net_mtu`,
  `deviceMss_gt_12_standalone`, `deviceMss_small_mtu_boundary`: discharge of the
  `12 < receive_mss` handshake room premise for validated Net device MTUs
  (`≥ 576` IPv4 / `≥ 1280` IPv6), for the `0`-sentinel standalone path, and the
  explicit small-MTU boundary (`52` IPv4 / `72` IPv6) where the public call
  accepts `receive_mss ≤ 12`.
- `open_active_with_mtu_mss`, `accept_syn_with_mtu_mss`,
  `listen_with_mtu_syn_ack_mss`: active open and passive accept readbacks
  including the exact wire MSS advertised in outgoing SYN and SYN-ACK segments.
- `ipv6_initial_send_path_above_1280`: initial IPv6 send path above 1280 before
  Path MTU feedback (no 1220 cap on send MSS when peer and device support more).
- `path_mtu_reduces_send_keeps_receive_mss`: valid Path MTU feedback reduces
  effective `send_mss` while keeping advertised `receive_mss` unchanged.
- `no_peer_mss_option_uses_default_keeps_receive`: absent peer MSS option falls
  back to `DEFAULT_MSS_V4` (`536`) / `DEFAULT_MSS_V6` (`1220`), bounded by
  `receive_mss`, while keeping advertised `receive_mss` unchanged.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Library (bind_ok_inv ok_inj)

set_option autoImplicit false

namespace TcpLayerDeviceMss

/-- Valid-MTU room condition guaranteeing `12 < device_mss(network, mtu)`:
either the `0` standalone sentinel, or a positive device IP MTU with room for
the fixed IP header (`20`/`40`), fixed TCP header (`20`), and 12-octet
Timestamps option (`≥ 53` IPv4, `≥ 73` IPv6). -/
def ValidMssRoomMtu (network : fictionet_proto_tcp.segment.Network) (mtu : U32) : Prop :=
  mtu = 0#u32 ∨
    match network with
    | .V4 _ _ => 53 ≤ mtu.val
    | .V6 _ _ => 73 ≤ mtu.val

/-- Validated Net device IP MTU floor (RFC 791 `≥ 576` on IPv4, RFC 8200
`≥ 1280` on IPv6, enforced when building the IP layer). -/
def ValidNetDeviceMtu (network : fictionet_proto_tcp.segment.Network) (mtu : U32) : Prop :=
  match network with
  | .V4 _ _ => 576 ≤ mtu.val
  | .V6 _ _ => 1280 ≤ mtu.val

/-- Exact readback of `conn.device_mss`, its natural-number value, and its
non-truncating wire `u16` cast. -/
theorem device_mss_readback (network : fictionet_proto_tcp.segment.Network) (mtu : U32) :
    conn.device_mss network mtu = ok (TcpEffect.deviceMss network mtu) ∧
    (TcpEffect.deviceMss network mtu).val = TcpEffect.deviceMssNat network mtu.val ∧
    (UScalar.cast .U16 (TcpEffect.deviceMss network mtu) : U16).val =
      TcpEffect.deviceMssNat network mtu.val := by
  refine ⟨TcpEffect.device_mss_eq network mtu, TcpEffect.deviceMss_val network mtu, ?_⟩
  rw [UScalar.cast_val_eq]
  have hlt := TcpEffect.deviceMss_lt_65536 network mtu
  have hbits : 2 ^ UScalarTy.U16.numBits = 65536 := by decide
  rw [hbits, Nat.mod_eq_of_lt hlt, TcpEffect.deviceMss_val]

/-- Valid-MTU room premise discharges `12 < device_mss(network, mtu)`. -/
theorem deviceMss_gt_12_of_valid (network : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (hvalid : ValidMssRoomMtu network mtu) :
    12 < (TcpEffect.deviceMss network mtu).val :=
  TcpEffect.deviceMss_gt_12 network mtu hvalid

/-- Validated Net device MTUs (`≥ 576` IPv4 / `≥ 1280` IPv6) satisfy the room
premise and discharge `12 < device_mss(network, mtu)`. -/
theorem deviceMss_gt_12_of_net_mtu (network : fictionet_proto_tcp.segment.Network) (mtu : U32)
    (hnet : ValidNetDeviceMtu network mtu) :
    12 < (TcpEffect.deviceMss network mtu).val := by
  apply deviceMss_gt_12_of_valid
  right
  cases network <;> dsimp only [ValidNetDeviceMtu] at hnet ⊢ <;> omega

/-- Standalone `0`-sentinel calls discharge `12 < device_mss(network, 0)` from
defaults (`1460` IPv4 / `1220` IPv6). -/
theorem deviceMss_gt_12_standalone (network : fictionet_proto_tcp.segment.Network) :
    12 < (TcpEffect.deviceMss network 0#u32).val :=
  TcpEffect.deviceMss_zero_gt_12 network

/-- Sharp small-MTU boundary: positive MTUs of `52` (IPv4) or `72` (IPv6) yield
`device_mss = 12`, showing why a valid-MTU premise is required to establish
`12 < receive_mss` after an active open. -/
theorem deviceMss_small_mtu_boundary (network : fictionet_proto_tcp.segment.Network) :
    (match network with
      | .V4 _ _ => (TcpEffect.deviceMss network 52#u32).val = 12
      | .V6 _ _ => (TcpEffect.deviceMss network 72#u32).val = 12) := by
  cases network <;> dsimp only <;> rw [TcpEffect.deviceMss_val] <;> simp [TcpEffect.deviceMssNat]

/-- Any outgoing segment with the `SYN` flag set carries `some (u16(receive_mss))`
as its wire MSS option. -/
theorem outgoing_syn_wire_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (plan : output.Plan) (window : U16)
    (out : fictionet_proto_tcp.segment.Outgoing)
    (hsyn : ((plan.flags &&& arrive.SYN) != 0#u8) = true)
    (hout : output.Conn.outgoing iR iM eR eM c plan window = ok out) :
    out.options.mss = some (UScalar.cast .U16 c.incarnation.agreed.receive_mss) := by
  cases (TcpEffect.outgoing_effect iR iM eR eM c plan window out).mp hout with
  | mk _ _ _ hopt =>
    cases (TcpEffect.options_effect iR iM eR eM c plan.flags (plan.text > 0#u64) _).mp hopt with
    | syn _ _ => rfl
    | no_sack hnsyn _ _ => rw [hsyn] at hnsyn; cases hnsyn
    | sack_zero_cap hnsyn _ _ _ _ => rw [hsyn] at hnsyn; cases hnsyn
    | sack_filled hnsyn _ _ _ _ _ => rw [hsyn] at hnsyn; cases hnsyn

private theorem syn_flag_set : ((arrive.SYN &&& arrive.SYN) != 0#u8) = true := by
  rw [arrive.SYN_eq]; decide

private theorem syn_ack_flag_set : (((arrive.SYN ||| arrive.ACK) &&& arrive.SYN) != 0#u8) = true := by
  rw [arrive.SYN_eq, arrive.ACK_eq]; decide

/-- Active open with per-call device IP MTU `mtu`: sets `state = SynSent`,
`receive_mss = device_mss(ends.network, mtu)`,
`send_mss = min(default_send_mss, receive_mss)`, discharges `12 < receive_mss`
under `ValidMssRoomMtu`, and advertises the exact wire MSS in the outgoing SYN. -/
theorem open_active_with_mtu_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self c' : conn.Conn B E) (ends : conn.Ends) (now generation : U64) (mtu : U32)
    (hopen : user.Conn.open_active_with_mtu iR iM eR eM self ends now generation mtu =
      ok (.Ok (), c')) :
    c'.incarnation.state = .SynSent ∧
    c'.incarnation.agreed.receive_mss = TcpEffect.deviceMss ends.network mtu ∧
    c'.incarnation.agreed.send_mss =
      TcpEffect.lesser (TcpEffect.defaultSendMss ends.network)
        (TcpEffect.deviceMss ends.network mtu) ∧
    (ValidMssRoomMtu ends.network mtu → 12 < c'.incarnation.agreed.receive_mss.val) ∧
    (∀ (plan : output.Plan) (window : U16) (out : fictionet_proto_tcp.segment.Outgoing),
      plan.flags = arrive.SYN →
      output.Conn.outgoing iR iM eR eM c' plan window = ok out →
      ∃ m : U16, out.options.mss = some m ∧ m.val = TcpEffect.deviceMssNat ends.network mtu.val) := by
  cases (TcpEffect.open_active_with_mtu_effect iR iM eR eM self ends now generation mtu _).mp hopen with
  | opened _ _ _ _ _ _ _ _ hrcm =>
    obtain ⟨mask, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    rw [hmask] at hrcm
    obtain rfl := ok_inj hrcm
    refine ⟨rfl, rfl, rfl, fun hvalid => deviceMss_gt_12_of_valid ends.network mtu hvalid, ?_⟩
    intro plan window out hflags hout
    have hsyn : ((plan.flags &&& arrive.SYN) != 0#u8) = true := by rw [hflags]; exact syn_flag_set
    have hm := outgoing_syn_wire_mss iR iM eR eM _ plan window out hsyn hout
    refine ⟨UScalar.cast .U16 (TcpEffect.deviceMss ends.network mtu), hm, ?_⟩
    exact (device_mss_readback ends.network mtu).2.2

/-- Passive accept (`accept_syn_with_mtu`) with per-call device IP MTU `mtu`:
enters `SynReceived`, keeps `receive_mss = device_mss(ends.network, mtu)`,
discharges `12 < receive_mss` under `ValidMssRoomMtu`, and advertises the exact
wire MSS in the outgoing SYN-ACK. -/
theorem accept_syn_with_mtu_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (self c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (ends : conn.Ends) (now : U64) (mtu : U32)
    (hacc : user.Conn.accept_syn_with_mtu iR iM eR eM self mss ws sack seg ends now mtu = ok c') :
    c'.incarnation.state = .SynReceived ∧
    c'.incarnation.agreed.receive_mss = TcpEffect.deviceMss ends.network mtu ∧
    (ValidMssRoomMtu ends.network mtu → 12 < c'.incarnation.agreed.receive_mss.val) ∧
    (∀ (plan : output.Plan) (window : U16) (out : fictionet_proto_tcp.segment.Outgoing),
      plan.flags = arrive.SYN ||| arrive.ACK →
      output.Conn.outgoing iR iM eR eM c' plan window = ok out →
      ∃ m : U16, out.options.mss = some m ∧ m.val = TcpEffect.deviceMssNat ends.network mtu.val) := by
  match (TcpEffect.accept_syn_with_mtu_effect iR iM eR eM self mss ws sack seg ends now mtu c').mp hacc with
  | .accepted (cap := cap) (shiftFor := shiftFor) (agree := hagree) (ece := _) (cwr := _)
      (eceBit := eceBit) (cwrBit := cwrBit) (refreshColdMask := hrcm)
      (offerSynWindow := hoff) .. =>
    rw [TcpEffect.shift_for_eq] at shiftFor
    obtain rfl := ok_inj shiftFor
    have hshLe : (TcpEffect.shiftForValue cap).val ≤ 14 := by
      rw [TcpEffect.shiftForValue_val]
      exact TcpEffect.shiftForGo_le cap.val 14 0
    obtain ⟨ag, hfacts, _⟩ :=
      TcpLayerTopHandshakeConnOps.agree_full_spec iR iM eR eM _ mss ws seg.stamps sack _ hshLe
    obtain rfl := ok_inj (hfacts.1.symm.trans hagree)
    have hrmAg : ag.incarnation.agreed.receive_mss = TcpEffect.deviceMss ends.network mtu :=
      hfacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨mask, hmask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    rw [hmask] at hrcm
    obtain rfl := ok_inj hrcm
    obtain ⟨edge, hedge⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM _ _ hoff
    subst hedge
    have hrmOut : (TcpEffect.synAgreed ag eceBit cwrBit).receive_mss = TcpEffect.deviceMss ends.network mtu := by
      unfold TcpEffect.synAgreed
      split <;> exact hrmAg
    refine ⟨rfl, hrmOut, fun hvalid => by
      change 12 < (TcpEffect.synAgreed ag eceBit cwrBit).receive_mss.val
      rw [hrmOut]
      exact deviceMss_gt_12_of_valid ends.network mtu hvalid, ?_⟩
    intro plan window out hflags hout
    have hsyn : ((plan.flags &&& arrive.SYN) != 0#u8) = true := by
      rw [hflags]; exact syn_ack_flag_set
    have hm := outgoing_syn_wire_mss iR iM eR eM _ plan window out hsyn hout
    have hrmRow : (TcpEffect.synReceivedRow ag (TcpEffect.synAgreed ag eceBit cwrBit)
        (core.convert.num.FromU64U16.from seg.window)).incarnation.agreed.receive_mss =
        TcpEffect.deviceMss ends.network mtu := hrmOut
    refine ⟨UScalar.cast .U16 (TcpEffect.deviceMss ends.network mtu), by simpa [hrmRow] using hm, ?_⟩
    exact (device_mss_readback ends.network mtu).2.2

/-- Listener SYN acceptance (`listen_with_mtu`) with per-call device IP MTU
`mtu`: when the accepted SYN has positive send room (`reply = .None`), the row
enters `SynReceived` with `receive_mss = device_mss(ends.network, mtu)` and
advertises that exact wire MSS in its outgoing SYN-ACK. -/
theorem listen_with_mtu_syn_ack_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row c' : conn.Conn B E) (key : Std.Array U8 32#usize)
    (mss : Option U16) (ws : Option U8) (sack : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (hnoRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hnoAck : ((seg.flags &&& arrive.ACK) != 0#u8) = false)
    (hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (hnoFin : ((seg.flags &&& arrive.FIN) != 0#u8) = false)
    (htext : seg.text.val < 4294967296)
    (hlisten : fictionet_layer_tcp.listen_with_mtu iR iM eR eM row key mss ws sack seg ends now mtu =
      ok (.None, c')) :
    c'.incarnation.state = .SynReceived ∧
    c'.incarnation.agreed.receive_mss = TcpEffect.deviceMss ends.network mtu ∧
    (∀ (plan : output.Plan) (window : U16) (out : fictionet_proto_tcp.segment.Outgoing),
      plan.flags = arrive.SYN ||| arrive.ACK →
      output.Conn.outgoing iR iM eR eM c' plan window = ok out →
      ∃ m : U16, out.options.mss = some m ∧ m.val = TcpEffect.deviceMssNat ends.network mtu.val) := by
  rw [TcpEffect.listen_with_mtu_eq] at hlisten
  simp only [TcpLayerHas.has_eq, hnoRst, hnoAck, hsyn, hnoFin, Bool.false_eq_true, not_false_eq_true,
    Bool.true_and, ↓reduceIte, bind_ok] at hlisten
  obtain ⟨row1, hacc, hlisten⟩ := bind_ok_inv hlisten
  obtain ⟨inc, hstamps, hlisten⟩ := bind_ok_inv hlisten
  have kept : inc.state = row1.incarnation.state ∧
      inc.agreed.receive_mss = row1.incarnation.agreed.receive_mss := by
    split at hstamps
    · obtain ⟨_, _, hstamps⟩ := bind_ok_inv hstamps
      obtain rfl := ok_inj hstamps
      exact ⟨rfl, rfl⟩
    · obtain rfl := ok_inj hstamps
      exact ⟨rfl, rfl⟩
  split at hlisten
  · obtain ⟨row2, _, hlisten⟩ := bind_ok_inv hlisten
    obtain ⟨rep, hrep, hlisten⟩ := bind_ok_inv hlisten
    have hnone := (Prod.mk.inj (ok_inj hlisten)).1
    subst hnone
    obtain ⟨ackVal, hreset, _⟩ :=
      TcpLayerTopHandshakeSynSentZeroMss.reset_for_noAck_spec seg hnoAck hnoRst htext
    cases ok_inj (hrep.symm.trans hreset)
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hlisten)
    obtain ⟨hst, hrm, _, _⟩ :=
      accept_syn_with_mtu_mss iR iM eR eM row row1 mss ws sack seg ends now mtu hacc
    refine ⟨kept.1.trans hst, kept.2.trans hrm, ?_⟩
    intro plan window out hflags hout
    have hsynAck : ((plan.flags &&& arrive.SYN) != 0#u8) = true := by
      rw [hflags]; exact syn_ack_flag_set
    have hm := outgoing_syn_wire_mss iR iM eR eM _ plan window out hsynAck hout
    refine ⟨UScalar.cast .U16 (TcpEffect.deviceMss ends.network mtu), by simpa [kept.2, hrm] using hm, ?_⟩
    exact (device_mss_readback ends.network mtu).2.2

/-- Initial IPv6 send path above 1280 before Path MTU feedback: when an IPv6
connection uses a device MTU above 1280, has no Path MTU reduction yet
(`path_mss = seq.FAR`), and the peer advertises an MSS above `1220 + overhead`,
effective `send_mss` exceeds `1220` (not capped at the 1280-MTU / 1220-MSS floor)
while advertised `receive_mss` remains `device_mss(.V6 src dst, mtu)`. -/
theorem ipv6_initial_send_path_above_1280 {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (src dst : U128) (mtu : U32) (peerMss : U16)
    (ws : Option U8) (stamps : Option (U32 × U32))
    (sack : fictionet_proto_tcp.segment.Permitted) (offeredShift : U8)
    (hshift : offeredShift.val ≤ 14)
    (hv6 : c.incarnation.ends.network = .V6 src dst)
    (hrm : c.incarnation.agreed.receive_mss = TcpEffect.deviceMss (.V6 src dst) mtu)
    (hpath : c.incarnation.send_cold.path_mss = seq.FAR)
    (hmtu : 1280 + (if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0) < mtu.val)
    (hpeer : 1220 + (if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0) < peerMss.val)
    (hagree : arrive.Conn.agree iR iM eR eM c (some peerMss) ws stamps sack offeredShift = ok c') :
    c'.incarnation.agreed.receive_mss = TcpEffect.deviceMss (.V6 src dst) mtu ∧
    c'.incarnation.agreed.send_mss.val =
      min peerMss.val (TcpEffect.deviceMssNat (.V6 src dst) mtu.val) -
        (if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0) ∧
    1220 < c'.incarnation.agreed.send_mss.val := by
  obtain ⟨hsm, _, _⟩ :=
    TcpLayerTier1.agree_parts iR iM eR eM c (some peerMss) ws stamps sack offeredShift c' hagree
  obtain ⟨ag, hfacts, _⟩ :=
    TcpLayerTopHandshakeConnOps.agree_full_spec iR iM eR eM c (some peerMss) ws stamps sack
      offeredShift hshift
  obtain rfl := ok_inj (hfacts.1.symm.trans hagree)
  have hrmKept : ag.incarnation.agreed.receive_mss = TcpEffect.deviceMss (.V6 src dst) mtu :=
    hfacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hrm
  have hval := TcpLayerTier1.send_mss_for_val iR iM eR eM c (some peerMss) stamps.isSome _ hsm
  have hdm := TcpEffect.deviceMss_val (.V6 src dst) mtu
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have hpeerLt : peerMss.val < 65536 := peerMss.hBounds
  have hdmNat : TcpEffect.deviceMssNat (.V6 src dst) mtu.val = min (mtu.val - 40) 65535 - 20 := by
    unfold TcpEffect.deviceMssNat
    have hnz : mtu.val ≠ 0 := by split_ifs at hmtu <;> omega
    simp [hnz]
  have hsmEq : ag.incarnation.agreed.send_mss.val =
      min peerMss.val (TcpEffect.deviceMssNat (.V6 src dst) mtu.val) -
        (if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0) := by
    rw [hval, hv6, hrm, hdm, hpath, hfar]
    simp only [TcpLayerTier1.peerSendMss]
    have hle : min peerMss.val (TcpEffect.deviceMssNat (.V6 src dst) mtu.val) ≤ 18446744073709551615 := by
      omega
    rw [Nat.min_eq_left hle]
  refine ⟨hrmKept, hsmEq, ?_⟩
  rw [hsmEq, hdmNat]
  split_ifs at hmtu hpeer ⊢ <;> omega

/-- Valid Path MTU feedback reduces effective `send_mss` to the path allowance
while keeping advertised `receive_mss` unchanged and distinct. -/
theorem path_mtu_reduces_send_keeps_receive_mss {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mtu : U32) (total ihl : U16)
    (hpmtu : icmp.Conn.path_mtu iR iM eR eM c mtu total ihl = ok c') :
    c'.incarnation.agreed.receive_mss = c.incarnation.agreed.receive_mss ∧
    (∀ (r : U32) (rawMss mss : U64) (cg : congestion.Congestion),
      TcpEffect.PathReported c mtu total ihl (some r) →
      ¬ r < TcpEffect.pathFloor c →
      (TcpEffect.pathIpLen c).val + 20 + (TcpEffect.pathOptions c).val < r.val →
      rawMss.val = r.val - (TcpEffect.pathIpLen c).val - 20 →
      mss.val = rawMss.val - (TcpEffect.pathOptions c).val →
      TcpEffect.PathWindow c mss cg →
      c'.incarnation.agreed.send_mss.val =
        min (r.val - (TcpEffect.pathIpLen c).val - 20 - (TcpEffect.pathOptions c).val)
          c.incarnation.agreed.send_mss.val) := by
  have hrun := (TcpEffect.path_mtu_effect iR iM eR eM c mtu total ihl c').mp hpmtu
  refine ⟨?_, ?_⟩
  · cases hrun <;> rfl
  · intro r rawMss mss cg hrep hfl hroom hraw hmss hwin
    have hwr : icmp.Conn.path_mtu iR iM eR eM c mtu total ihl =
        ok (TcpEffect.pathWritten c rawMss mss cg) :=
      (TcpEffect.path_mtu_effect iR iM eR eM c mtu total ihl _).mpr
        (.written hrep hfl hroom hraw hmss hwin)
    obtain rfl := ok_inj (hpmtu.symm.trans hwr)
    unfold TcpEffect.pathWritten
    dsimp only
    split_ifs with hlt
    · have hltv : mss.val < c.incarnation.agreed.send_mss.val := by simpa using hlt
      rw [hmss, hraw] at hltv ⊢
      omega
    · have hgev : c.incarnation.agreed.send_mss.val ≤ mss.val := by
        have : ¬ mss.val < c.incarnation.agreed.send_mss.val := fun h => hlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      rw [hmss, hraw] at hgev
      omega

/-- When the peer sends no MSS option (`mss = none`), effective `send_mss`
falls back to `DEFAULT_MSS_V4` (`536`) on IPv4 or `DEFAULT_MSS_V6` (`1220`) on
IPv6, bounded by `receive_mss` and `path_mss`, while advertised `receive_mss`
remains unchanged. -/
theorem no_peer_mss_option_uses_default_keeps_receive {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (ws : Option U8) (stamps : Option (U32 × U32))
    (sack : fictionet_proto_tcp.segment.Permitted) (offeredShift : U8)
    (hshift : offeredShift.val ≤ 14)
    (hagree : arrive.Conn.agree iR iM eR eM c none ws stamps sack offeredShift = ok c') :
    c'.incarnation.agreed.receive_mss = c.incarnation.agreed.receive_mss ∧
    c'.incarnation.agreed.send_mss.val =
      min (min
        (match c.incarnation.ends.network with | .V4 _ _ => 536 | .V6 _ _ => 1220)
        c.incarnation.agreed.receive_mss.val)
        c.incarnation.send_cold.path_mss.val -
        (if TcpLayerUser.connSynTimestampOffer c && stamps.isSome then 12 else 0) := by
  obtain ⟨hsm, _, _⟩ :=
    TcpLayerTier1.agree_parts iR iM eR eM c none ws stamps sack offeredShift c' hagree
  obtain ⟨ag, hfacts, _⟩ :=
    TcpLayerTopHandshakeConnOps.agree_full_spec iR iM eR eM c none ws stamps sack
      offeredShift hshift
  obtain rfl := ok_inj (hfacts.1.symm.trans hagree)
  refine ⟨hfacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hval := TcpLayerTier1.send_mss_for_val iR iM eR eM c none stamps.isSome _ hsm
  rw [hval]
  cases c.incarnation.ends.network <;>
    simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_val, conn.DEFAULT_MSS_V6_val]

end TcpLayerDeviceMss
