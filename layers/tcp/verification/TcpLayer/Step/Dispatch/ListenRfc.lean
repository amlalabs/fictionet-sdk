import AddressesRoutes
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import Pool
import TcpProtoSpec.SackRecovery
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Tcp.Listen
import TcpLayer.Effect.User.AcceptSyn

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

section ZeroSendMss

variable {B E : Type} (iR : core.convert.AsRef B (Slice U8))
  (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
  (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `listen` against `ListenOk` (RFC 9293 section 3.10.7.2) -/

private theorem sat_sub_val (a b : U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  simp only [core.num.U64.saturating_sub, UScalar.saturating_sub]
  have ha := a.hBounds
  simp only [UScalar.val, BitVec.toNat_ofNat] at *
  simp only [UScalarTy.numBits] at *
  omega

end ZeroSendMss

/-- RFC 9293 section 3.10.7.2 (`ListenOk`): for any non-ignored segment
`arr` (`discardsSyn arr = false`), `fictionet_layer_tcp.listen` on a row in
LISTEN:
* ignores an incoming RST (`ListenOk arr .ignore`, row unchanged);
* answers an ACK (without RST) with `Reply.Reset seg.ack` (row unchanged),
  so any `RstFormOk` reset it builds meets `ListenOk arr (.reply r)`;
* takes a SYN (without RST or ACK) into `State.SynReceived` (`ListenOk arr .opens`),
  except, by the named rule of `TcpProtoSpec.noSendRoom` (RFC 9293 section
  3.7.1), a SYN whose effective send MSS would be zero: that one is answered
  with the reset of `arrive.reset_for`, which `ListenOk arr (.reply r)` allows;
* ignores any other segment (`ListenOk arr .ignore`, row unchanged).
The listener's setting `tsForNew` of `ListenOk` is the row's: it offers
Timestamps (`offer_timestamps`). `arr.segment` is the segment the decoder read
(`hhdr`, `hrep`: what `decode_received` gives, `TcpLayerCalls`), and `sg` its
fields (`seg_of`). -/
theorem listen_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Array U8 32#usize)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (arr : TcpProtoSpec.Arrival) (rep : arrive.Reply) (row' : conn.Conn B E) (len : Usize)
    (admitted : TcpProtoSpec.Lookup.discardsIngress arr = false)
    (hhdr : ({
      srcPort := UInt16.ofNat d.fields.source_port.val,
      dstPort := UInt16.ofNat d.fields.destination_port.val,
      seq := UInt32.ofNat d.fields.sequence.val, ack := UInt32.ofNat d.fields.acknowledgment.val,
      dataOffset := d.fields.data_offset.val, reserved := d.fields.reserved.val,
      flags := TcpProtoSpec.Flags.ofNat d.fields.flags.val, window := UInt16.ofNat d.fields.window.val,
      checksum := UInt16.ofNat d.fields.checksum.val,
      urgent := UInt16.ofNat d.fields.urgent.val } : TcpProtoSpec.Header) = arr.segment.header)
    (optionsRead : d.options.mss.map (·.val) = arr.segment.mssValues.head? ∧
      d.options.window_scale.map (·.val) = arr.segment.wsValues.head? ∧
      d.options.timestamps.map (fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val)) =
        arr.segment.tsValues.head? ∧
      (match d.options.sack_permitted with | .Yes => true | .No => false) = arr.segment.hasSackPermitted ∧
      d.options.sack_len.val ≤ 4 ∧
      ((d.options.sack.val.take d.options.sack_len.val).map (fun block =>
        (⟨UInt32.ofNat block.left.val, UInt32.ofNat block.right.val⟩ : TcpProtoSpec.SackBlock))) =
        arr.segment.sackValues.flatten)
    (hsg : arrive.seg_of d len = ok sg)
    (h : fictionet_layer_tcp.listen iR iM eR eM row key d.options.mss d.options.window_scale
      d.options.sack_permitted sg ends now = ok (rep, row')) :
    (arr.segment.header.flags.rst = true →
      rep = .None ∧ row' = row ∧ TcpProtoSpec.ListenOk row.settings.offer_timestamps arr .ignore true) ∧
    (arr.segment.header.flags.rst = false → arr.segment.header.flags.ack = true →
      rep = .Reset sg.ack ∧ row' = row ∧
        ∀ r, TcpProtoSpec.RstFormOk arr.segment r →
          TcpProtoSpec.ListenOk row.settings.offer_timestamps arr (.reply r) true) ∧
    (arr.segment.header.flags.rst = false → arr.segment.header.flags.ack = false →
      arr.segment.header.flags.syn = true → arr.segment.header.flags.fin = false →
      (rep = .None ∧ row'.incarnation.state = .SynReceived ∧ TcpProtoSpec.ListenOk row.settings.offer_timestamps arr .opens true) ∨
      (arrive.reset_for sg = ok rep ∧
        ∀ r, TcpProtoSpec.RstFormOk arr.segment r →
          TcpProtoSpec.ListenOk row.settings.offer_timestamps arr (.reply r) true)) ∧
    (arr.segment.header.flags.rst = false → arr.segment.header.flags.ack = false →
      (arr.segment.header.flags.syn = false ∨ arr.segment.header.flags.fin = true) →
      rep = .None ∧ row' = row ∧ TcpProtoSpec.ListenOk row.settings.offer_timestamps arr .ignore true) := by
  obtain ⟨group, hdisc⟩ := Bool.or_eq_false_iff.mp admitted
  have hf : arr.segment.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := by
    rw [← hhdr, (TcpLayerArrive.seg_of_facts d len sg hsg).2.2.1]
  obtain ⟨mss, ws, stamps, permitted, sackLength, sack⟩ := optionsRead
  have hrep : TcpSegmentRfc.Rep d.options arr.segment.options := ⟨mss, ws, stamps, permitted, sackLength, sack⟩
  obtain ⟨hmss, hts⟩ := decoded_mss_ts d arr.segment len sg hrep hsg
  simp only [TcpEffect.listen_eq] at h
  rw [has_rst, bind_ok, ← hf] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    rw [hr] at h
    simp only [↓reduceIte] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨e1.symm, e2.symm, Or.inr (Or.inr (Or.inl hr))⟩
  · intro hr ha
    rw [hr] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_ack, bind_ok, ← hf, ha] at h
    simp only [↓reduceIte] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨e1.symm, e2.symm, fun r hok => ⟨hdisc, group, hr, Or.inl ha, hok⟩⟩
  · intro hr ha hs hfin
    rw [hr] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_ack, bind_ok, ← hf, ha] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_syn, bind_ok, has_fin, bind_ok, ← hf, hs, hfin] at h
    simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte] at h
    obtain ⟨row1, hacc, h⟩ := bind_ok_inv h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hik : i.agreed = row1.incarnation.agreed ∧ i.state = row1.incarnation.state := by
      split at hi
      · obtain ⟨_, -, hi⟩ := bind_ok_inv hi
        rw [← ok_inj hi]; exact ⟨rfl, rfl⟩
      · rw [← ok_inj hi]; exact ⟨rfl, rfl⟩
    rw [hik.1] at h
    split at h
    · -- The effective send MSS is zero: the SYN is answered with a reset.
      rename_i hzero
      right
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨r0, hr0, h⟩ := bind_ok_inv h
      obtain ⟨e1, -⟩ := Prod.mk.inj (ok_inj h)
      refine ⟨by rw [hr0, e1], fun r hok => ⟨hdisc, group, hr, Or.inr ⟨hs, Or.inr hfin, ?_⟩, hok⟩⟩
      obtain ⟨m, hm, hmv⟩ := accept_syn_zero iR iM eR eM _ _ _ _ _ _ _ _ hacc hzero
      unfold TcpProtoSpec.noSendRoom
      refine List.any_eq_true.mpr ⟨m.val, hmss m hm, decide_eq_true ?_⟩
      unfold TcpProtoSpec.synHdrSize TcpProtoSpec.tsUsedWith
      rcases hmv with h0 | ⟨h12, hoff, hst⟩
      · split <;> omega
      · have hne := hts hst
        have hemp : arr.segment.tsValues.isEmpty = false := by
          cases hl : arr.segment.tsValues with
          | nil => exact absurd hl hne
          | cons _ _ => rfl
        change row.settings.offer_timestamps = true at hoff
        rw [hemp, hoff]; simp only [Bool.not_false, Bool.and_self, ↓reduceIte]; omega
    · left
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      have hst : row1.state = .SynReceived := by
        simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRow, TcpEffect.synReceivedRow] at hacc
        iterate 18 (obtain ⟨_, _, hacc⟩ := bind_ok_inv hacc)
        obtain ⟨r3, hr3, hacc⟩ := bind_ok_inv hacc
        obtain ⟨r4, hr4, hacc⟩ := bind_ok_inv hacc
        rw [← ok_inj hacc]
        have hr3_st : r3.state = .SynReceived := by
          obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ hr3
          rfl
        obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result _ _ _ _ _ _ hr4
        exact hr3_st
      exact ⟨e1.symm, by rw [← e2]; exact hik.2.trans hst, ⟨hdisc, group, hr, ha, hs, Or.inr hfin⟩⟩
  · intro hr ha hdrop
    rw [hr] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_ack, bind_ok, ← hf, ha] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [has_syn, bind_ok, has_fin, bind_ok, ← hf] at h
    have hcond : (arr.segment.header.flags.syn && decide (¬ arr.segment.header.flags.fin = true)) = false := by
      rcases hdrop with hs | hfin
      · simp [hs]
      · simp [hfin]
    rw [hcond] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨e1.symm, e2.symm, Or.inr (Or.inr (Or.inr ⟨hr, ha, hdrop.imp id (fun hfin => ⟨rfl, hfin⟩)⟩))⟩

#print axioms listen_rfc
end TcpLayerDispatch
