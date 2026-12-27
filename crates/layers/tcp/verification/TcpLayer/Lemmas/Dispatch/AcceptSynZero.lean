import AddressesRoutes
import TcpLayer.Effect.Arrive.ResetFor
import TcpLayer.Effect.Arrive.Has
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Conn.SendColdEmpty

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerDispatch

open TcpLayerArrive (bind_ok_inv ok_inj has_rst has_syn has_fin has_ack segment_length_spec ofNat32
  ofNat32_eq)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerUser (connSynTimestampOffer)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as `rfc/tcp`'s `Network`. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- A connection's `Ends` (local-first `network`, `local_port`, `remote_port`)
as `rfc/tcp`'s `Lookup.Pair AddressesRoutes.Address`. -/
local notation "endsPair " e:max =>
  ({ localSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := UInt16.ofNat (UScalar.val (conn.Ends.local_port e)) },
     remoteSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := UInt16.ofNat (UScalar.val (conn.Ends.remote_port e)) } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

/-- What a row in `LISTEN` awaits, as `rfc/tcp`'s `Lookup.Awaits`. -/
local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

/-- The `Lookup.Records` of a list of optional rows. -/
local notation "rowsRecords " rs:max =>
  ({ tcbs := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Closed | conn.State.Listen => none
         | _ => some (endsPair (conn.Incarnation.ends (conn.Conn.incarnation r)))
       | none => none) rs,
     listening := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Listen => some (rowAwaits r)
         | _ => none
       | none => none) rs } : TcpProtoSpec.Lookup.Records AddressesRoutes.Address)

/-! # Host dispatch, CLOSED and LISTEN, against `rfc/tcp`

The host-level arrival rules of RFC 9293 sections 3.3.1, 3.9.1.1, 3.5.2 and
3.10.7.1 to 3.10.7.2, proved over the translated functions of `crates/layers/tcp`:

* `write_reset_rfc`: a reset built from `arrive.reset_for` and written by
  `Tcp.write_reset` into a twenty-octet buffer encodes (`TcpProtoSpec.Encodes`)
  a valid TCP segment satisfying `TcpProtoSpec.RstFormOk` (section 3.5.2).
* `closed_rfc`: `arrive.reset_for` with `Tcp.write_reset` meets
  `TcpProtoSpec.ClosedOk` (section 3.10.7.1): an incoming RST is discarded
  (`Reply.None`), and any other non-ignored segment is answered with the
  `RstFormOk` reset.
* `listen_rfc`: `fictionet_layer_tcp.listen` meets `TcpProtoSpec.ListenOk`
  (section 3.10.7.2): an incoming RST is ignored, an ACK is answered with
  `<SEQ=SEG.ACK><CTL=RST>`, a SYN opens a connection into `SYN-RECEIVED`,
  and any other segment is ignored.
* `find_dispatch_rfc`: `Tcp.find_for` over any rows arena represented by a list
  `rs` meets `TcpProtoSpec.Lookup.Dispatch` (sections 3.3.1, 3.9.1.1,
  3.10.7): an exact TCB match takes precedence over every listener, else the
  first matching listener in `LISTEN` takes the segment, else no TCB or
  listener matches (`CLOSED`). -/

/-! ## Notations into `rfc/tcp` (no package definitions in statements) -/

/-! ## Small bit and arithmetic lemmas -/

theorem u16_ofNat_inj (a b : U16) :
    UInt16.ofNat a.val = UInt16.ofNat b.val ↔ a = b := by
  constructor
  · intro h
    have ha : a.val < 65536 := by have := a.hBounds; simpa using this
    have hb : b.val < 65536 := by have := b.hBounds; simpa using this
    have e := congrArg UInt16.toNat h
    rw [UInt16.toNat_ofNat_of_lt' ha, UInt16.toNat_ofNat_of_lt' hb] at e
    exact UScalar.eq_of_val_eq e
  · intro h; rw [h]

theorem bv32_inj (a b : U32) : a.bv = b.bv ↔ a = b := by
  constructor
  · intro h
    have hv : a.val = b.val := congrArg BitVec.toNat h
    exact UScalar.eq_of_val_eq hv
  · intro h; rw [h]

theorem bv128_inj (a b : U128) : a.bv = b.bv ↔ a = b := by
  constructor
  · intro h
    have hv : a.val = b.val := congrArg BitVec.toNat h
    exact UScalar.eq_of_val_eq hv
  · intro h; rw [h]

theorem seq_wire_spec (p : U64) :
    ∃ v : U32, seq.wire p = ok v ∧ v.val = p.val % 4294967296 :=
  TcpEffect.wire_exists p

theorem segLen_eq (s : TcpProtoSpec.Segment) (sg : arrive.Seg)
    (hf : s.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s.data.length) :
    s.segLen = sg.text.val + (if (TcpProtoSpec.Flags.ofNat sg.flags.val).syn then 1 else 0) +
      (if (TcpProtoSpec.Flags.ofNat sg.flags.val).fin then 1 else 0) := by
  unfold TcpProtoSpec.Segment.segLen
  rw [hf, ht]

theorem ofNat32_add (a b : Nat) :
    UInt32.ofNat (a + b) = UInt32.ofNat a + UInt32.ofNat b := by
  apply UInt32.toNat.inj
  simp [UInt32.toNat_add, UInt32.toNat_ofNat]

/-! ## `arrive.reset_for` and `Tcp.write_reset` against `RstFormOk` and `ClosedOk` -/

theorem reset_for_spec (sg : arrive.Seg) (s : TcpProtoSpec.Segment)
    (hseq : s.header.seq = UInt32.ofNat sg.seq.val)
    (hf : s.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val)
    (ht : sg.text.val = s.data.length)
    (hlt : sg.text.val < 4294967296) :
    ∃ rep, arrive.reset_for sg = ok rep ∧
      (s.header.flags.rst = true → rep = .None) ∧
      (s.header.flags.rst = false → s.header.flags.ack = true → rep = .Reset sg.ack) ∧
      (s.header.flags.rst = false → s.header.flags.ack = false →
        ∃ a : U32, rep = .ResetAck a ∧ UInt32.ofNat a.val = s.header.seq + UInt32.ofNat s.segLen) := by
  have hrst_eq : ((sg.flags &&& arrive.RST) != 0#u8) = s.header.flags.rst := by
    rw [hf]
    exact ok_inj ((TcpLayerHas.has_eq sg.flags arrive.RST).symm.trans (has_rst sg.flags))
  have hack_eq : ((sg.flags &&& arrive.ACK) != 0#u8) = s.header.flags.ack := by
    rw [hf]
    exact ok_inj ((TcpLayerHas.has_eq sg.flags arrive.ACK).symm.trans (has_ack sg.flags))
  cases hrst : s.header.flags.rst with
  | true =>
    have hr : (sg.flags &&& arrive.RST) ≠ 0#u8 := bne_iff_ne.mp (hrst_eq.trans hrst)
    refine ⟨.None, TcpEffect.reset_for_rst hr, fun _ => rfl, ?_, ?_⟩ <;> simp
  | false =>
    have hnr : (sg.flags &&& arrive.RST) = 0#u8 := by
      have h0 := hrst_eq.trans hrst; simpa using h0
    cases hackf : s.header.flags.ack with
    | true =>
      have ha : (sg.flags &&& arrive.ACK) ≠ 0#u8 := bne_iff_ne.mp (hack_eq.trans hackf)
      refine ⟨.Reset sg.ack, TcpEffect.reset_for_ack hnr ha, ?_, fun _ _ => rfl, ?_⟩ <;> simp
    | false =>
      have hna : (sg.flags &&& arrive.ACK) = 0#u8 := by
        have h0 := hack_eq.trans hackf; simpa using h0
      obtain ⟨L, hL, hLv⟩ := ok_of_spec (segment_length_spec sg hlt)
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
      obtain ⟨i3, hi3, hi3v⟩ := seq_wire_spec i2
      have hrun := (TcpEffect.reset_for_effect sg (.ResetAck i3)).mpr (.no_ack hnr hna hL hi2 hi3)
      refine ⟨.ResetAck i3, hrun, by simp, by simp, fun _ _ => ⟨i3, rfl, ?_⟩⟩
      rw [hseq, segLen_eq s sg hf ht, ← hLv, ← ofNat32_add, ofNat32_eq]
      rw [hi3v, hi2v, hcast, Nat.mod_mod]

variable {M Bf Rn Rw Ow : Type}

/-- Taking the front reset off a non-empty lawful owed arena always succeeds
and returns the element at `owed_start`. -/
theorem take_owed_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (s : Tcp M Bf Rn Rw Ow) (hq : TcpLayerQueue.HostOk lw s) (hpos : 0 < s.owed_len.val) :
    ∃ o s', Tcp.take_owed mem s = ok (o, s') ∧
      o = (lw.view s.owed).val[s.owed_start.val]'hq.1 ∧
      TcpLayerQueue.HostOk lw s' := by
  obtain ⟨o, ho, hov⟩ := ok_of_spec (Slice.index_usize_spec (lw.view s.owed) s.owed_start hq.1)
  have h1 : s.owed_start.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := (Slice.len (lw.view s.owed)).hBounds
    have hlt : s.owed_start.val < (Slice.len (lw.view s.owed)).val := hq.1
    have h1v : (1#usize : Usize).val = 1 := rfl
    simp only [UScalar.max]
    omega
  obtain ⟨a, ha⟩ : ∃ a, after s.owed_start (Slice.len (lw.view s.owed)) = ok a := by
    simp only [TcpEffect.after_eq]
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := 1#usize) h1)
    rw [hi, bind_ok]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (UScalar.sub_spec (x := s.owed_len) (y := 1#usize) (by simp; omega))
  let dm := s.deferred_mask &&& ~~~DEFERRED_OWED
  let s' : Tcp M Bf Rn Rw Ow :=
    { s with owed_start := a, owed_len := d, deferred_mask := dm,
             deferred_at := if dm = 0#u8 then seq.FAR else s.deferred_at }
  have htake : Tcp.take_owed mem s = ok (o, s') := by
    simp only [TcpEffect.Tcp.take_owed_eq]
    rw [lw.as_ref, bind_ok, ho, bind_ok]
    rw [ha, bind_ok, hd, bind_ok]
    simp only [lift, bind_ok]
    split <;> simp [s', dm, *]
  have hq' := TcpLayerQueue.take_owed_queue lw s s' o hq htake
  exact ⟨o, s', htake, hov, hq'⟩

section ZeroSendMss

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8))
  (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
  (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `arm_idle` leaves the send state's cold half and the agreed values. -/
private theorem arm_idle_cold (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.send_cold = x.send_cold := by
  rw [TcpEffect.arm_idle_eq] at h
  rw [← ok_inj h]

/-- `start_sending` resets the path MSS and the prior active SYN offer. -/
private theorem start_sending_path_and_offer (x d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM x = ok d) :
    d.send_cold.path_mss = seq.FAR ∧ d.send_cold.active_ts_offer = .Current := by
  match (TcpEffect.start_sending_effect iR iM eR eM x d).mp h with
  | .started (settleIdle := settleRun) (startIdle := startRun) (refreshColdMask := refreshRun) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d refreshRun
    rw [TcpEffect.start_idle_arm] at startRun
    rw [arm_idle_cold iR iM eR eM _ _ startRun]
    rw [TcpLayerSettleIdle.settle_idle_eq] at settleRun
    rw [← ok_inj settleRun]
    simp [conn.Conn.send_cold, conn.SendCold.EMPTY_eq, TcpEffect.initializedSendRow]

/-- `seat_iss` leaves the Timestamps setting. -/
private theorem seat_iss_offer (x d : conn.Conn B E) (iss : U32)
    (h : user.Conn.seat_iss iR iM eR eM x iss = ok d) : d.offer_timestamps = x.offer_timestamps := by
  cases (TcpEffect.seat_iss_effect iR iM eR eM x iss d).mp h <;> rfl

/-- `arm_idle` leaves the Timestamps setting. -/
private theorem arm_idle_offer (x d : conn.Conn B E) (h : alive.Conn.arm_idle iR iM eR eM x = ok d) :
    d.offer_timestamps = x.offer_timestamps := by
  rw [TcpEffect.arm_idle_eq] at h
  rw [← ok_inj h]

/-- `start_sending` leaves the Timestamps setting. -/
private theorem start_sending_offer (x d : conn.Conn B E)
    (h : user.Conn.start_sending iR iM eR eM x = ok d) : d.offer_timestamps = x.offer_timestamps := by
  match (TcpEffect.start_sending_effect iR iM eR eM x d).mp h with
  | .started (seatIss := seatRun) (settleIdle := settleRun) (startIdle := startRun)
      (refreshColdMask := refreshRun) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ d refreshRun
    rw [TcpEffect.start_idle_arm] at startRun
    rw [arm_idle_offer iR iM eR eM _ _ startRun]
    rw [TcpLayerSettleIdle.settle_idle_eq] at settleRun
    have unchanged := seat_iss_offer iR iM eR eM _ _ _ seatRun
    rw [← ok_inj settleRun]
    exact unchanged

/-- RFC 9293 section 3.7.1 on `send_mss_for`, with the send MSS floor: with
a local MSS and a path MSS above the twelve octets of the Timestamps option,
Eff.snd.MSS is never zero, since the peer's MSS option counts at least
`MIN_SEND_MSS` (48) and the default is 536 or 1220. -/
theorem send_mss_for_ne_zero (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v)
    (hrecv : 12 < c.incarnation.agreed.receive_mss.val)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val) : v.val ≠ 0 := by
  have hv := TcpLayerTier1.send_mss_for_val iR iM eR eM c mss b v h
  cases mss with
  | none =>
    have hdef : 12 < TcpLayerTier1.peerSendMss c.incarnation.ends.network none := by
      cases c.incarnation.ends.network <;>
        simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]
    split at hv <;> omega
  | some m =>
    have hm : TcpLayerTier1.peerSendMss c.incarnation.ends.network (some m) = max m.val 48 := rfl
    rw [hm] at hv
    split at hv <;> omega

/-- RFC 9293 section 3.7.1 on `send_mss_for`: with a path MSS above the
twelve octets of the Timestamps option, Eff.snd.MSS is zero only for an MSS
option of 0, or of at most 12 when this end offers Timestamps and the segment
carries them; with the send MSS floor, never (`send_mss_for_ne_zero`). -/
theorem send_mss_for_zero (c : conn.Conn B E) (mss : Option U16) (b : Bool) (v : U64)
    (h : arrive.Conn.send_mss_for iR iM eR eM c mss b = ok v)
    (hrecv : 12 < c.incarnation.agreed.receive_mss.val)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val) (hzero : v.val = 0) :
    ∃ m : U16, mss = some m ∧
      (m.val = 0 ∨ (m.val ≤ 12 ∧ connSynTimestampOffer c = true ∧ b = true)) :=
  absurd hzero (send_mss_for_ne_zero iR iM eR eM c mss b v h hrecv hpath)

/-- `accept_syn` agrees a send MSS of zero only for a SYN whose MSS option is
0, or at most 12 when the row offers Timestamps and the SYN carries them (RFC
9293 section 3.7.1); the path MSS it starts from is `FAR`. -/
theorem accept_syn_zero (row row1 : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM row mss window_scale sack_permitted sg ends now = ok row1)
    (hzero : row1.agreed.send_mss = 0#u64) :
    ∃ m : U16, mss = some m ∧
      (m.val = 0 ∨ (m.val ≤ 12 ∧ row.offer_timestamps = true ∧ sg.stamps.isSome = true)) := by
  simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRowMtu, TcpEffect.synReceivedRow] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rename_i a ha
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
  obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hs3
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM _ _ hs4
  have ha_mss : a.send_mss = s2.agreed.send_mss := by
    split at ha <;> obtain rfl := ok_inj ha <;> rfl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp only [seq.FAR_eq, core.num.U64.MAX, UScalar.val]; decide
  have hmss := (TcpLayerTier1.agree_parts iR iM eR eM _ _ _ _ _ _ s2 hs2).1
  have hoff := start_sending_offer iR iM eR eM _ _ hs1
  obtain ⟨hpath, hsnap⟩ := start_sending_path_and_offer iR iM eR eM _ _ hs1
  obtain ⟨m, hm, hmv⟩ := send_mss_for_zero iR iM eR eM _ mss _ _ hmss
    (TcpEffect.deviceMss_gt_12 ends.network 0#u32 (Or.inl rfl))
    (by show 12 < s1.send_cold.path_mss.val; rw [hpath, hfar]; omega)
    (by have hz : (0#u64 : U64).val = 0 := rfl; rw [← ha_mss, ← hz, ← hzero])
  refine ⟨m, hm, ?_⟩
  rcases hmv with h0 | ⟨h12, ho, hst⟩
  · exact Or.inl h0
  · have hrow : connSynTimestampOffer s1 = true := ho
    unfold connSynTimestampOffer at hrow
    rw [hsnap] at hrow
    change s1.offer_timestamps = true at hrow
    rw [hoff] at hrow
    exact Or.inr ⟨h12, hrow, hst⟩

/-- With the send MSS floor `accept_syn` never agrees a send MSS of zero: the
local MSS of a SYN taken without a device MTU and the path allowance it starts
from are above the Timestamps option, and the peer's MSS option counts at
least `MIN_SEND_MSS` (`send_mss_for_ne_zero`). -/
theorem accept_syn_ne_zero (row row1 : conn.Conn B E) (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends)
    (now : U64)
    (h : user.Conn.accept_syn iR iM eR eM row mss window_scale sack_permitted sg ends now = ok row1) :
    row1.agreed.send_mss ≠ 0#u64 := by
  intro hzero
  simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRowMtu, TcpEffect.synReceivedRow] at h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rename_i a ha
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
  obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ hs3
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result iR iM eR eM _ _ hs4
  have ha_mss : a.send_mss = s2.agreed.send_mss := by
    split at ha <;> obtain rfl := ok_inj ha <;> rfl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp only [seq.FAR_eq, core.num.U64.MAX, UScalar.val]; decide
  have hmss := (TcpLayerTier1.agree_parts iR iM eR eM _ _ _ _ _ _ s2 hs2).1
  obtain ⟨hpath, _⟩ := start_sending_path_and_offer iR iM eR eM _ _ hs1
  exact send_mss_for_ne_zero iR iM eR eM _ mss _ _ hmss
    (TcpEffect.deviceMss_gt_12 ends.network 0#u32 (Or.inl rfl))
    (by show 12 < s1.send_cold.path_mss.val; rw [hpath, hfar]; omega)
    (by have hz : (0#u64 : U64).val = 0 := rfl; rw [← ha_mss, ← hz, ← hzero])

/-- The MSS option the decoder takes from a segment is one of its MSS options,
and it takes a Timestamps option only from a segment that carries one
(`TcpSegmentRfc.Rep`, `seg_of`). -/
theorem decoded_mss_ts (d : fictionet_proto_tcp.segment.Decoded) (s : TcpProtoSpec.Segment)
    (len : Usize) (sg : arrive.Seg) (hrep : TcpSegmentRfc.Rep d.options s.options)
    (hsg : arrive.seg_of d len = ok sg) :
    (∀ m : U16, d.options.mss = some m → m.val ∈ s.mssValues) ∧
    (sg.stamps.isSome = true → s.tsValues ≠ []) := by
  obtain ⟨-, -, -, -, -, -, -, hst⟩ := TcpLayerArrive.seg_of_facts d len sg hsg
  refine ⟨fun m hm => ?_, fun hs => ?_⟩
  · have h := hrep.mss
    rw [hm] at h
    have hmem := List.mem_of_mem_head? h.symm
    exact hmem
  · rw [hst] at hs
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (by simpa using hs)
    have h := hrep.ts
    rw [ht] at h
    have hmem := List.mem_of_mem_head? h.symm
    exact List.ne_nil_of_mem hmem

/-- An effective send MSS of zero from `send_mss_for` on the decoder's MSS
and Timestamps options is the spec's `noSendRoom` for the segment the decoder
read, with Timestamps counted when this end's offer is `ourTs`'s (RFC 9293
section 3.7.1): MMS_S is at most this end's receive MSS plus the TCP header,
the path MSS is above the twelve octets of the Timestamps option, and the
peer's MSS counts at least `MIN_SEND_MSS`, so only MMS_S leaves no room. -/
theorem noSendRoom_of_send_mss_zero {mmsS : Nat} (c : conn.Conn B E) (d : fictionet_proto_tcp.segment.Decoded)
    (s : TcpProtoSpec.Segment) (len : Usize) (sg : arrive.Seg) (ourTs : Bool) (v : U64)
    (hrep : TcpSegmentRfc.Rep d.options s.options) (hsg : arrive.seg_of d len = ok sg)
    (h : arrive.Conn.send_mss_for iR iM eR eM c d.options.mss sg.stamps.isSome = ok v)
    (hmms : mmsS ≤ c.incarnation.agreed.receive_mss.val + 20)
    (hpath : 12 < c.incarnation.send_cold.path_mss.val) (hzero : v.val = 0)
    (hours : connSynTimestampOffer c = true → ourTs = true) :
    TcpProtoSpec.noSendRoom mmsS (TcpProtoSpec.tsUsedWith ourTs s) s = true := by
  have hv := TcpLayerTier1.send_mss_for_val iR iM eR eM c d.options.mss sg.stamps.isSome v h
  have hpeer : 12 < TcpLayerTier1.peerSendMss c.incarnation.ends.network d.options.mss := by
    cases hm : d.options.mss with
    | none =>
      cases c.incarnation.ends.network <;>
        simp [TcpLayerTier1.peerSendMss, conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]
    | some m =>
      show 12 < max m.val 48
      omega
  have hts := (decoded_mss_ts d s len sg hrep hsg).2
  unfold TcpProtoSpec.noSendRoom TcpProtoSpec.synHdrSize TcpProtoSpec.tsUsedWith
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  right
  cases hb : (connSynTimestampOffer c && sg.stamps.isSome) with
  | false =>
    rw [hb] at hv
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hv
    split <;> omega
  | true =>
    rw [hb] at hv
    simp only [↓reduceIte] at hv
    obtain ⟨hoff, hst⟩ := Bool.and_eq_true _ _ |>.mp hb
    have hne : s.tsValues ≠ [] := hts hst
    have hiso : s.tsValues.isEmpty = false := by
      cases hl : s.tsValues with
      | nil => exact absurd hl hne
      | cons _ _ => rfl
    simp only [hours hoff, hiso, Bool.not_false, Bool.and_self, ↓reduceIte]
    omega

end ZeroSendMss
end TcpLayerDispatch
