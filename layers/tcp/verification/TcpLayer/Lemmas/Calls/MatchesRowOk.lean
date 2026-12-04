import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import StorageLaws
import TcpProtoSpec.Cubic
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_addresses
import LayerRfc
import AddressOctets
import RfcFormTcpHost
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import RttProofs
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerCalls

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

local notation "net⟦" n "⟧" => (match (generalizing := false) n with
  | fictionet_proto_tcp.segment.Network.V4 s d =>
    TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d =>
    TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

local notation "RFCERR " e:max => (match e with
  | user.CallError.ConnectionDoesNotExist => TcpProtoSpec.CallError.connectionDoesNotExist
  | user.CallError.ConnectionClosing => TcpProtoSpec.CallError.connectionClosing
  | user.CallError.ConnectionAlreadyExists => TcpProtoSpec.CallError.connectionAlreadyExists
  | user.CallError.RemoteSocketUnspecified => TcpProtoSpec.CallError.remoteSocketUnspecified
  | user.CallError.InvalidRemote => TcpProtoSpec.CallError.invalidRemote
  | user.CallError.InsufficientResources => TcpProtoSpec.CallError.insufficientResources
  | user.CallError.PortInUse => TcpProtoSpec.CallError.connectionAlreadyExists)

local notation "LIVE " a:max tr:max =>
  TcpProtoSpec.connectionLive a tr = true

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

local notation "inPair(" n ", " seg ")" =>
  ({ localSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := (TcpProtoSpec.Segment.header seg).dstPort },
     remoteSocket :=
       { address := match (generalizing := false) n with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := (TcpProtoSpec.Segment.header seg).srcPort } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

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

local notation "inArrival(" d ", " n ", " seg ")" =>
  ({ segment := seg,
     broadcastDestination :=
       (fictionet_interface_datagrams.Datagram.directed_broadcast d ||
       (match (generalizing := false) fictionet_interface_datagrams.Datagram.link d with
        | .Unicast => false
        | _ => true)) ||
       TcpProtoSpec.Network.localGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src)),
     sourceValid :=
       !fictionet_interface_datagrams.Datagram.source_directed_broadcast d &&
       !fictionet_interface_datagrams.Datagram.source_anycast d &&
       !(TcpProtoSpec.Network.remoteGroup (match (generalizing := false) n with
         | fictionet_proto_tcp.segment.Network.V4 src dst =>
           TcpProtoSpec.Network.ipv4 (UScalar.bv dst) (UScalar.bv src)
         | fictionet_proto_tcp.segment.Network.V6 src dst =>
           TcpProtoSpec.Network.ipv6 (UScalar.bv dst) (UScalar.bv src))),
     sourceUnspecified := TcpProtoSpec.unspecifiedSource (match (generalizing := false) n with
       | fictionet_proto_tcp.segment.Network.V4 src _ => AddressesRoutes.Address.v4 src.bv
       | fictionet_proto_tcp.segment.Network.V6 src _ => AddressesRoutes.Address.v6 src.bv) } :
    TcpProtoSpec.Arrival)

/-! ## Whole-host ingress (`Tcp.take`) -/

private theorem parseOptions_err : ∀ (n : Nat) (bs : TcpProtoSpec.Bytes) (e : TcpProtoSpec.DecodeError),
    bs.length ≤ n → TcpProtoSpec.parseOptions bs = .error e →
    (∃ k, e = .illegalOptionLength k) ∨ e = .nonZeroPadding
  | 0, [], _, _, h => by simp [TcpProtoSpec.parseOptions] at h
  | 0, _ :: _, _, hn, _ => by simp at hn
  | n + 1, [], _, _, h => by simp [TcpProtoSpec.parseOptions] at h
  | n + 1, [k], e, _, h => by
    unfold TcpProtoSpec.parseOptions at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact Or.inl ⟨k, rfl⟩
  | n + 1, k :: l :: body, e, hn, h => by
    unfold TcpProtoSpec.parseOptions at h
    by_cases h1 : k = TcpProtoSpec.kindEol
    · simp only [h1, ↓reduceIte] at h
      split at h
      · cases h
      · cases h; exact Or.inr rfl
    · simp only [h1, ↓reduceIte] at h
      by_cases h2 : k = TcpProtoSpec.kindNop
      · simp only [h2, ↓reduceIte] at h
        exact parseOptions_err n (l :: body) e (by simp only [List.length_cons] at hn ⊢; omega) h
      · simp only [h2, ↓reduceIte] at h
        by_cases h3 : l.toNat < 2 ∨ body.length < l.toNat - 2
        · simp only [h3, ↓reduceIte] at h; cases h; exact Or.inl ⟨k, rfl⟩
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : TcpProtoSpec.wrongLength k l.toNat = true
          · simp only [h4, ↓reduceIte] at h; cases h; exact Or.inl ⟨k, rfl⟩
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
            cases hr : TcpProtoSpec.parseOptions (body.drop (l.toNat - 2)) with
            | ok _ => rw [hr] at h; cases h
            | error e' =>
              rw [hr] at h
              have heq : e' = e := Except.error.inj h
              subst heq
              exact parseOptions_err n (body.drop (l.toNat - 2)) e'
                (by simp only [List.length_cons] at hn; have := List.length_drop (l := body) (i := l.toNat - 2); omega) hr

theorem decode_err_received (net : TcpProtoSpec.Network) (bs : TcpProtoSpec.Bytes)
    (e : TcpProtoSpec.DecodeError) (h : TcpProtoSpec.decode net bs = .error e) :
    TcpProtoSpec.Received net bs (.drop e) := by
  unfold TcpProtoSpec.Received
  unfold TcpProtoSpec.decode at h
  by_cases h1 : bs.length < TcpProtoSpec.fixedHeaderLen
  · simp only [h1, ↓reduceIte, Except.error.injEq] at h; subst h; exact h1
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : TcpProtoSpec.maxSegmentLen net < bs.length
    · simp only [h2, ↓reduceIte, Except.error.injEq] at h; subst h; exact h2
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (TcpProtoSpec.parseHeader bs).dataOffset < 5
      · simp only [h3, ↓reduceIte, Except.error.injEq] at h; subst h; exact ⟨by omega, h3⟩
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : bs.length < 4 * (TcpProtoSpec.parseHeader bs).dataOffset
        · simp only [h4, ↓reduceIte, Except.error.injEq] at h; subst h; exact ⟨by omega, h4⟩
        · simp only [h4, ↓reduceIte] at h
          cases h5 : TcpProtoSpec.checksumOk net bs with
          | false =>
            simp only [h5, Bool.not_false, ↓reduceIte, Except.error.injEq] at h
            subst h; exact ⟨by omega, h5⟩
          | true =>
            simp only [h5, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases hp : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea bs) with
            | ok _ => rw [hp] at h; cases h
            | error e' =>
              rw [hp] at h
              have heq : e' = e := Except.error.inj h
              subst heq
              rcases parseOptions_err _ _ e' (Nat.le_refl _) hp with ⟨k, rfl⟩ | rfl
              · exact ⟨by omega, by omega, by omega, by omega, h5, hp⟩
              · exact ⟨by omega, by omega, by omega, by omega, h5, hp⟩

theorem optionsTolerated_exists : ∀ bs : TcpProtoSpec.Bytes,
    ∃ os, TcpProtoSpec.OptionsTolerated bs os := by
  intro bs
  induction h : bs.length using Nat.strong_induction_on generalizing bs with
  | h n ih =>
    cases bs with
    | nil => exact ⟨[], .nil⟩
    | cons k rest =>
      by_cases heol : k = TcpProtoSpec.kindEol
      · subst heol; exact ⟨[], .eol rest⟩
      · by_cases hnop : k = TcpProtoSpec.kindNop
        · subst hnop
          obtain ⟨os, hos⟩ := ih rest.length (by simp at h; omega) rest rfl
          exact ⟨os, .nop hos⟩
        · cases rest with
          | nil => exact ⟨[], .stopIllegal heol hnop trivial⟩
          | cons l body =>
            by_cases hill : l.toNat < 2 ∨ body.length < l.toNat - 2
            · exact ⟨[], .stopIllegal heol hnop hill⟩
            · push Not at hill
              have hlt : (body.drop (l.toNat - 2)).length < n := by
                simp at h; simp; omega
              obtain ⟨os, hos⟩ := ih _ hlt (body.drop (l.toNat - 2)) rfl
              cases hw : TcpProtoSpec.wrongLength k l.toNat with
              | true =>
                exact ⟨os, .skipWrongLength heol hnop hill.1 hill.2 hw hos⟩
              | false =>
                exact ⟨TcpProtoSpec.decodeOption k (body.take (l.toNat - 2)) :: os,
                  .option heol hnop hill.1 hill.2 hw hos⟩

theorem matches_row_ok {B E : Type} (row : conn.Conn B E) (ends : conn.Ends) :
    ∃ m, matches_row row ends = ok m := by
  obtain ⟨m, hm, -, -⟩ := TcpLayerDispatch.matches_row_spec row ends
  exact ⟨m, hm⟩

theorem be32_facts (bytes : Slice U8) (at' : Usize) (k : Nat) (hk : at'.val = k) (w : U32)
    (h : be32 bytes at' = ok w) :
    k + 4 ≤ bytes.length ∧
    w.val = bytes.val[k]!.val * 16777216 + bytes.val[k + 1]!.val * 65536 +
      bytes.val[k + 2]!.val * 256 + bytes.val[k + 3]!.val ∧
    (Wire.words16 [bytes.val[k]!, bytes.val[k + 1]!,
      bytes.val[k + 2]!, bytes.val[k + 3]!]).sum % 65535 = w.val % 65535 := by
  subst hk
  have hb_eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := by
    unfold be32 fictionet_proto_tcp.segment.be32; rfl
  rw [hb_eq] at h
  have hlt : at'.val + 4 ≤ bytes.length := by
    unfold fictionet_proto_tcp.segment.be32 at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
    obtain ⟨_, hi6, _⟩ := bind_ok_inv h
    have h1 := TcpLayerArrive.add_ok _ _ _ hi1
    have h3 := TcpLayerArrive.add_ok _ _ _ hi3
    have h5 := TcpLayerArrive.add_ok _ _ _ hi5
    have hi6lt : i5.val < bytes.length := by
      unfold Slice.index_usize at hi6
      split at hi6
      · simp at hi6
      · rename_i x hget
        have hget' : bytes.val[i5.val]? = some x := hget
        exact (List.getElem?_eq_some_iff.mp hget').1
    simp at h5; omega
  obtain ⟨w', hw', hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt)
  rw [h] at hw'
  obtain rfl := ok_inj hw'
  have h0 : bytes.val[at'.val]!.val < 256 := by have := bytes.val[at'.val]!.hBounds; simpa using this
  have h1 : bytes.val[at'.val + 1]!.val < 256 := by have := bytes.val[at'.val + 1]!.hBounds; simpa using this
  have h2 : bytes.val[at'.val + 2]!.val < 256 := by have := bytes.val[at'.val + 2]!.hBounds; simpa using this
  have h3 : bytes.val[at'.val + 3]!.val < 256 := by have := bytes.val[at'.val + 3]!.hBounds; simpa using this
  have hwv' : w.val = bytes.val[at'.val]!.val * 16777216 + bytes.val[at'.val + 1]!.val * 65536 +
      bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val := by
    rw [hwv]; omega
  refine ⟨hlt, hwv', ?_⟩
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [hwv']
  have : bytes.val[at'.val]!.val * 16777216 + bytes.val[at'.val + 1]!.val * 65536 +
      bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val =
      (bytes.val[at'.val]!.val * 256 + bytes.val[at'.val + 1]!.val) * 65535 +
      (bytes.val[at'.val]!.val * 256 + bytes.val[at'.val + 1]!.val +
        (bytes.val[at'.val + 2]!.val * 256 + bytes.val[at'.val + 3]!.val)) := by ring
  rw [this, Nat.mul_add_mod_self_right]

theorem pseudo_const_flip (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends) :
    fictionet_proto_tcp.segment.pseudo_const ends.network =
      fictionet_proto_tcp.segment.pseudo_const net := by
  cases net with
  | V4 s d =>
    unfold ends_of at hends; obtain rfl := ok_inj hends
    unfold fictionet_proto_tcp.segment.pseudo_const
    simp only [lift, bind_ok]
    have hs : (UScalar.cast UScalarTy.U64 s).val < 4294967296 := by
      rw [UScalar.cast_val_eq]; have := s.hBounds; simp at this ⊢; omega
    have hd : (UScalar.cast UScalarTy.U64 d).val < 4294967296 := by
      rw [UScalar.cast_val_eq]; have := d.hBounds; simp at this ⊢; omega
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 d)
      (y := UScalar.cast UScalarTy.U64 s) (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast UScalarTy.U64 s)
      (y := UScalar.cast UScalarTy.U64 d) (by scalar_tac))
    have hab : a = b := UScalar.eq_of_val_eq (by omega)
    rw [ha, hb, hab]
  | V6 s d =>
    unfold ends_of at hends; obtain rfl := ok_inj hends
    unfold fictionet_proto_tcp.segment.pseudo_const
    dsimp only
    obtain ⟨qs, hqs, -, hqsl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec s)
    obtain ⟨qd, hqd, -, hqdl⟩ := ok_of_spec (TcpSegmentRfc.quads_spec d)
    simp only [hqs, hqd, bind_ok]
    obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := qd) (y := qs) (by scalar_tac))
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (UScalar.add_spec (x := qs) (y := qd) (by scalar_tac))
    have hab : a = b := UScalar.eq_of_val_eq (by omega)
    rw [ha, hb, hab]

theorem max_segment_len_flip (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (ends : conn.Ends) (hends : ends_of net sp dp = ok ends) :
    fictionet_proto_tcp.segment.max_segment_len ends.network =
      fictionet_proto_tcp.segment.max_segment_len net := by
  cases net <;> unfold ends_of at hends <;> obtain rfl := ok_inj hends <;> rfl

theorem holds_value_iff_checksumOk (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (h20 : 20 ≤ bytes.length)
    (hmax : bytes.length ≤ TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net))
    (sum : fictionet_codec.checksum.Internet) (v : U16)
    (hh : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val))
    (hv : fictionet_codec.checksum.Internet.value sum = ok v) :
    (v = 0#u16) ↔ TcpProtoSpec.checksumOk (TcpSegmentRfc.netOf net) (TcpSegmentRfc.tb bytes.val) = true := by
  obtain ⟨b, hb, hbeq⟩ := ok_of_spec (TcpSegmentRfc.checksum_ok_spec net bytes h20 hmax)
  have hmx : TcpProtoSpec.maxSegmentLen (TcpSegmentRfc.netOf net) ≤ 65535 := by
    cases net <;> simp [TcpSegmentRfc.netOf, TcpProtoSpec.maxSegmentLen]
  unfold fictionet_proto_tcp.segment.checksum_ok at hb
  dsimp only at hb
  obtain ⟨p, hp, hp_mod, hp_ge, hp_wge, -⟩ := ok_of_spec
    (TcpSegmentRfc.pseudo_sum_spec net (Slice.len bytes) (by simp only [Slice.len_val]; omega))
  rw [hp, bind_ok] at hb
  simp only [Slice.len_val] at hp_mod hp_wge
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (CodecMeaning.internet_spec bytes)
  rw [hc, bind_ok] at hb
  simp only [lift, bind_ok] at hb
  obtain ⟨tot, htot, hb⟩ := bind_ok_inv hb
  obtain ⟨st, hst, hb⟩ := bind_ok_inv hb
  obtain ⟨v', hv', hb⟩ := bind_ok_inv hb
  have hbe : b = decide (v' = 0#u16) := (ok_inj hb).symm
  have hnot : (~~~c).val = 65535 - c.val := by
    show (~~~c.bv).toNat = _; rw [BitVec.toNat_not]; rfl
  have hfrom := core.convert.num.FromU64U16.from_val_eq (~~~c)
  have hos : Wire.onesSum bytes.val = Wire.foldCarries (Wire.words16 bytes.val).sum := rfl
  have hos1 := Wire.foldCarries_lt (Wire.words16 bytes.val).sum
  have hic : Wire.internetChecksum bytes.val = 65535 - Wire.onesSum bytes.val := rfl
  have htotv : tot.val = p.val + Wire.foldCarries (Wire.words16 bytes.val).sum := by
    rw [TcpLayerArrive.add_ok _ _ _ htot, hfrom, hnot, hcv, hic, hos]; omega
  have hfc_mod := TcpSegmentRfc.foldCarries_mod65535 (Wire.words16 bytes.val).sum
  have hmod : tot.val % 65535 =
      (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum % 65535 := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _), htotv,
      Nat.add_mod, hp_mod, hfc_mod, ← Nat.add_mod]
  have hsum_pos : 0 < (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum := by
    rw [Wire.words16_sum_append _ _ (TcpSegmentRfc.pseudoBytes_even _ _)]; omega
  have htot_ge : 6 ≤ tot.val := by omega
  obtain ⟨st', hst', hodd', hstv'⟩ := ok_of_spec (CodecMeaning.of_total_spec tot)
  rw [hst] at hst'; obtain rfl := ok_inj hst'
  obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (CodecMeaning.value_spec st)
  rw [hv'] at hv1; obtain rfl := ok_inj hv1
  obtain ⟨v2, hv2, hv2v⟩ := ok_of_spec (CodecMeaning.value_holds sum _ hh)
  rw [hv] at hv2; obtain rfl := ok_inj hv2
  have hfc_eq : Wire.foldCarries tot.val =
      Wire.foldCarries (Wire.words16 (TcpSegmentRfc.pseudoBytes net bytes.length ++ bytes.val)).sum :=
    CodecMeaning.foldCarries_congr hmod (by omega)
  have hvv' : v = v' := by
    apply UScalar.eq_of_val_eq
    rw [hv1v, CodecMeaning.pendingSum, hodd', hstv', hfc_eq, hv2v, Wire.internetChecksum, Wire.onesSum]
  rw [hvv', ← hbeq, hbe]
  simp

theorem copy_into_free_facts {B : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (r r' : ring.Ring B)
    (sum sum' : fictionet_codec.checksum.Internet) (data st : Slice U8)
    (hst : iR.as_ref r.storage = ok st) (hcap : 0 < st.length) (hcnt : 0 < data.length)
    (hsz : data.length + 8 ≤ Usize.max)
    (h : ring.Ring.copy_into_free iR iM r sum data = ok (r', sum')) :
    (∃ st', r' = { r with storage := st' }) ∧ sum' = data.val.foldl CodecMeaning.ibyte sum := by
  unfold ring.Ring.copy_into_free at h
  rw [hst, bind_ok] at h
  have hne0 : ((Slice.len st = 0#usize) || (Slice.len data = 0#usize)) = false := by
    have h1 : Slice.len st ≠ 0#usize := fun e => by
      have := congrArg UScalar.val e; simp only [Slice.len_val] at this; change st.length = 0 at this; omega
    have h2 : Slice.len data ≠ 0#usize := fun e => by
      have := congrArg UScalar.val e; simp only [Slice.len_val] at this; change data.length = 0 at this; omega
    simp [h1, h2]
  simp only [hne0, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨at', _, h⟩ := bind_ok_inv h
  obtain ⟨i1, _, h⟩ := bind_ok_inv h
  obtain ⟨first, hfirst, h⟩ := bind_ok_inv h
  have hfle : first.val ≤ data.length := by
    split at hfirst
    · rw [← ok_inj hfirst]; simp
    · rename_i hlt
      have : ¬ data.length < i1.val := by
        intro h'; apply hlt; simpa [TcpLayerArrive.uscalar_lt_iff] using h'
      rw [← ok_inj hfirst]; omega
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  obtain ⟨s1', hs1', hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first } data hfle)
  rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
  obtain rfl := ok_inj hs1
  obtain ⟨⟨s2, back0⟩, _, h⟩ := bind_ok_inv h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  have hi2v := TcpLayerArrive.add_ok _ _ _ hi2
  obtain ⟨⟨s3, back1⟩, hs3, h⟩ := bind_ok_inv h
  have hs3l : s3.val.length = first.val := by
    have h' := hs3
    simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at h'
    split at h'
    · rename_i hc
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h')
      have hc2 : i2.val ≤ s2.val.length := by
        have := (TcpLayerArrive.uscalar_le_iff i2 (Slice.len s2)).mp hc.2
        simpa [Slice.len_val, Slice.length] using this
      simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop, hi2v]; omega
    · simp at h'
  obtain ⟨⟨_, sum1, s4⟩, hc1, h⟩ := bind_ok_inv h
  have hs1l' : s1'.val.length = first.val := hs1l
  obtain ⟨p1, hp1, -, hsum1, -⟩ := ok_of_spec (CodecMeaning.copy_spec sum s1' s3
    (by rw [hs1l', hs3l])
    (by rw [hs1l']; omega))
  rw [hc1] at hp1
  obtain rfl := ok_inj hp1
  simp only at hsum1
  split at h
  · rename_i hlt
    have hltv : first.val < data.length := by simpa [TcpLayerArrive.uscalar_lt_iff] using hlt
    obtain ⟨s5, hs5, h⟩ := bind_ok_inv h
    have hs5v : s5.val = data.val.slice first.val data.length := by
      have h' := hs5
      simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
        core.slice.index.SliceIndexRangeUsizeSlice.index] at h'
      split at h'
      · rw [← ok_inj h']; simp [Slice.slice, Slice.len_val]
      · simp at h'
    have hs5l' : s5.val.length = data.length - first.val := by
      rw [hs5v]; simp only [List.slice, List.length_take, List.length_drop, Slice.length]; omega
    obtain ⟨⟨s7, back2⟩, _, h⟩ := bind_ok_inv h
    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
    have hi3v := (TcpLayerArrive.sub_ok _ _ _ hi3).2
    simp only [Slice.len_val] at hi3v
    obtain ⟨⟨s8, back3⟩, hs8, h⟩ := bind_ok_inv h
    have hs8l : s8.val.length = data.length - first.val := by
      have h' := hs8
      simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
        core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at h'
      split at h'
      · rename_i hc
        obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj h')
        have hc' : i3.val ≤ s7.val.length := by
          have := (TcpLayerArrive.uscalar_le_iff i3 (Slice.len s7)).mp hc
          simpa [Slice.len_val, Slice.length] using this
        simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop, Nat.sub_zero, hi3v]; omega
      · simp at h'
    obtain ⟨⟨_, sum2, s9⟩, hc2, h⟩ := bind_ok_inv h
    obtain ⟨p2, hp2, -, hsum2, -⟩ := ok_of_spec (CodecMeaning.copy_spec sum1 s5 s8
      (by rw [hs5l', hs8l])
      (by rw [hs5l']; omega))
    rw [hc2] at hp2
    obtain rfl := ok_inj hp2
    simp only at hsum2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [hsum2, hsum1, ← List.foldl_append]
    have hs15 : s1'.val ++ s5.val = data.val := by
      have h1 : s1'.val = data.val.take first.val := by
        simpa [List.slice] using hs1v
      have h5 : s5.val = data.val.drop first.val := by
        rw [hs5v]; simp only [List.slice, Slice.length]
        exact List.take_of_length_le (by simp)
      rw [h1, h5, List.take_append_drop]
    rw [hs15]
  · rename_i hge
    have hfeq : first.val = data.length := by
      have : ¬ first.val < data.length := fun h' => hge (by simpa [TcpLayerArrive.uscalar_lt_iff] using h')
      omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨⟨_, rfl⟩, ?_⟩
    have hs1d : s1'.val = data.val := by
      have : s1'.val = data.val.take first.val := by simpa [List.slice] using hs1v
      rw [this, hfeq, List.take_of_length_le (by simp [Slice.length])]
    rw [hsum1, hs1d]

theorem parseOptions_nop_nop_ts (a b c d e f g h : UInt8) :
    ∃ os, TcpProtoSpec.parseOptions [1, 1, 8, 10, a, b, c, d, e, f, g, h] = .ok os := by
  simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
    TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
    TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
    TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack]

theorem parseOptions_ts_eol_eol (a b c d e f g h : UInt8) :
    ∃ os, TcpProtoSpec.parseOptions [8, 10, a, b, c, d, e, f, g, h, 0, 0] = .ok os := by
  simp [TcpProtoSpec.parseOptions, TcpProtoSpec.kindEol, TcpProtoSpec.kindNop,
    TcpProtoSpec.wrongLength, TcpProtoSpec.lengthRule, TcpProtoSpec.kindMss,
    TcpProtoSpec.kindWindowScale, TcpProtoSpec.kindSackPermitted,
    TcpProtoSpec.kindTimestamps, TcpProtoSpec.kindSack]

private theorem drop_take_step (l : List U8) (k n : Nat) (h : k < l.length) :
    (l.drop k).take (n + 1) = l[k]! :: (l.drop (k + 1)).take n := by
  rw [TcpSegmentRfc.drop_cons_bang l k h, List.take_succ_cons]

private theorem list_take_20 (l : List U8) (h : 20 ≤ l.length) :
    l.take 20 =
      [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!,
       l[10]!, l[11]!, l[12]!, l[13]!, l[14]!, l[15]!, l[16]!, l[17]!, l[18]!, l[19]!] := by
  rw [← List.drop_zero (l := l)]
  repeat (rw [drop_take_step l _ _ (by omega)])
  simp

theorem list_drop20_take12 (l : List U8) (h : 32 ≤ l.length) :
    (l.drop 20).take 12 =
      [l[20]!, l[21]!, l[22]!, l[23]!, l[24]!, l[25]!, l[26]!, l[27]!, l[28]!, l[29]!, l[30]!, l[31]!] := by
  repeat (rw [drop_take_step l _ _ (by omega)])
  simp

theorem words16_take20_mod (l : List U8) (h : 20 ≤ l.length) :
    (Wire.words16 (l.take 20)).sum % 65535 =
      ((Wire.words16 [l[0]!, l[1]!, l[2]!, l[3]!]).sum +
       (Wire.words16 [l[4]!, l[5]!, l[6]!, l[7]!]).sum +
       (Wire.words16 [l[8]!, l[9]!, l[10]!, l[11]!]).sum +
       (Wire.words16 [l[12]!, l[13]!, l[14]!, l[15]!]).sum +
       (Wire.words16 [l[16]!, l[17]!, l[18]!, l[19]!]).sum) % 65535 := by
  rw [list_take_20 l h]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

theorem words16_take12_mod (l : List U8) (h : 32 ≤ l.length) :
    (Wire.words16 ((l.drop 20).take 12)).sum % 65535 =
      ((Wire.words16 [l[20]!, l[21]!, l[22]!, l[23]!]).sum +
       (Wire.words16 [l[24]!, l[25]!, l[26]!, l[27]!]).sum +
       (Wire.words16 [l[28]!, l[29]!, l[30]!, l[31]!]).sum) % 65535 := by
  rw [list_drop20_take12 l h]
  simp only [Wire.words16, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

private theorem settle_listen_owed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s s1 : Tcp M Bf Rn Rw Ow) (idx : Usize) (b : Bool)
    (h : Tcp.settle_listen mem s idx = ok (b, s1)) :
    s1.owed = s.owed ∧ s1.owed_len = s.owed_len := by
  unfold Tcp.settle_listen at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨rfl, rfl⟩
  | some _ =>
    obtain ⟨bc, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨⟨o1, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      cases o1 with
      | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨rfl, rfl⟩
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨rfl, rfl⟩
    · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact ⟨rfl, rfl⟩

theorem tick_row_for_take_owed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (s s1 : Tcp M Bf Rn Rw Ow) (idx : Usize) (now : U64) (b : Bool)
    (h : Tcp.tick_row_for_take mem s idx now = ok (b, s1)) :
    s1.owed = s.owed ∧ s1.owed_len = s.owed_len := by
  unfold Tcp.tick_row_for_take at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨_, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨s_a, _⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have h1o : s_a.owed = s.owed ∧ s_a.owed_len = s.owed_len := by
    split at h1
    · obtain ⟨⟨_, s_b⟩, hset, h1⟩ := bind_ok_inv h1
      simp only [uncurry] at h1
      have e := (Prod.mk.inj (ok_inj h1)).1; subst e
      have hse := settle_listen_owed _ _ _ _ hset
      exact hse
    · have e := (Prod.mk.inj (ok_inj h1)).1; subst e; exact ⟨rfl, rfl⟩
  obtain ⟨s_c, h2, h⟩ := bind_ok_inv h
  have h2o : s_c.owed = s.owed ∧ s_c.owed_len = s.owed_len := by
    split at h2 <;> (rw [← ok_inj h2]; exact h1o)
  split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact h2o)

theorem same_ends_true (a b : conn.Ends) (h : same_ends a b = ok true) : a = b := by
  rcases a with ⟨na, la, ra⟩
  rcases b with ⟨nb, lb, rb⟩
  unfold same_ends at h
  split at h
  · simp at h
  rename_i hports
  have hp : la = lb ∧ ra = rb := by
    by_cases h1 : la = lb
    · by_cases h2 : ra = rb
      · exact ⟨h1, h2⟩
      · exfalso; apply hports; simp [h1, h2]
    · exfalso; apply hports; simp [h1]
  obtain ⟨rfl, rfl⟩ := hp
  cases na <;> cases nb <;> simp only [Bool.and_eq_true, decide_eq_true_eq, ok.injEq] at h
  · obtain ⟨h1, h2⟩ := h; subst h1 h2; rfl
  · cases h
  · cases h
  · obtain ⟨h1, h2⟩ := h; subst h1 h2; rfl

theorem take_fast_opt_4tuple (bytes : Slice U8) (doff : Usize)
    (agreed : conn.Agreed) (paws : Option (U32 × U32) → Result Bool)
    (ag : conn.Agreed) (opt_ok : Bool) (opt_sum : U64) (stamps : Option (U32 × U32))
    (hopt : (if doff = 8#usize then do
        let o0 ← be32 bytes 20#usize
        let o11 ← be32 bytes 24#usize
        let o2 ← be32 bytes 28#usize
        let i20 ← core.convert.num.FromU64U32.from o0 + core.convert.num.FromU64U32.from o11
        let sum ← i20 + core.convert.num.FromU64U32.from o2
        let (ok_ts, ts) ←
          if o0 = 16844810#u32 then ok (true, some (o11, o2))
          else do
            let i22 ← o0 >>> 16#i32
            if (i22 = 2058#u32) && (UScalar.cast .U16 o2 = 0#u16) then do
              let i24 ← o0 <<< 16#i32
              let i25 ← o11 >>> 16#i32
              let i27 ← o11 <<< 16#i32
              let i28 ← o2 >>> 16#i32
              ok (true, some (i24 ||| i25, i27 ||| i28))
            else ok (false, none)
        let b4 ← paws ts
        let (b5, i22, o3) ←
          if ok_ts then do
            let b6 ← if b4 then ok false else ok true
            ok (b6, sum, ts)
          else ok (false, sum, ts)
        ok (agreed, b5, i22, o3)
      else do
        let (s1, b4) ← match agreed.stamps with
          | conn.Stamps.Off => ok (conn.Stamps.Off, true)
          | conn.Stamps.On => ok (conn.Stamps.On, false)
        ok ({ agreed with stamps := s1 }, b4, 0#u64, none)) = ok (ag, opt_ok, opt_sum, stamps)) :
    ag = agreed ∧
    (opt_ok = true →
      (if doff = 8#usize then do
        let o0 ← be32 bytes 20#usize
        let o11 ← be32 bytes 24#usize
        let o2 ← be32 bytes 28#usize
        let i19 ← core.convert.num.FromU64U32.from o0 + core.convert.num.FromU64U32.from o11
        let sum ← i19 + core.convert.num.FromU64U32.from o2
        let (ok_ts, ts) ←
          if o0 = 16844810#u32 then ok (true, some (o11, o2))
          else do
            let i23 ← o0 >>> 16#i32
            if (i23 = 2058#u32) && (UScalar.cast .U16 o2 = 0#u16) then do
              let i25 ← o0 <<< 16#i32
              let i26 ← o11 >>> 16#i32
              let i28 ← o11 <<< 16#i32
              let i29 ← o2 >>> 16#i32
              ok (true, some (i25 ||| i26, i28 ||| i29))
            else ok (false, none)
        let b4 ← paws ts
        ok (ok_ts && !b4, sum, ts)
      else ok (true, 0#u64, none)) = ok (true, opt_sum, stamps)) := by
  by_cases hdo8 : doff = 8#usize
  · simp only [hdo8, ↓reduceIte] at hopt ⊢
    obtain ⟨o0, ho0, hopt⟩ := bind_ok_inv hopt
    obtain ⟨o11, ho11, hopt⟩ := bind_ok_inv hopt
    obtain ⟨o2, ho2, hopt⟩ := bind_ok_inv hopt
    obtain ⟨i20, hi20, hopt⟩ := bind_ok_inv hopt
    obtain ⟨sum, hsum, hopt⟩ := bind_ok_inv hopt
    obtain ⟨⟨ok_ts, ts⟩, hots, hopt⟩ := bind_ok_inv hopt
    obtain ⟨b4, hb4, hopt⟩ := bind_ok_inv hopt
    obtain ⟨⟨b5, i22, o3⟩, hb5, hopt⟩ := bind_ok_inv hopt
    have he := ok_inj hopt
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    refine ⟨rfl, fun htrue => ?_⟩
    rw [ho0, bind_ok, ho11, bind_ok, ho2, bind_ok, hi20, bind_ok, hsum, bind_ok, hots, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hb4, bind_ok]
    subst htrue
    cases ok_ts <;> cases b4 <;> simp at hb5
    obtain ⟨rfl, rfl, rfl⟩ := hb5; rfl
  · simp only [hdo8, ↓reduceIte] at hopt ⊢
    obtain ⟨⟨st_s, b4⟩, hst_s, hopt⟩ := bind_ok_inv hopt
    have hst_eq : st_s = agreed.stamps := by
      cases hst : agreed.stamps <;> rw [hst] at hst_s <;> exact (Prod.mk.inj (ok_inj hst_s)).1.symm
    have he := ok_inj hopt
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨by rw [hst_eq], fun _ => rfl⟩

end TcpLayerCalls

namespace TcpLayerTopDataGeneralRxBridge

open TcpProtoSpec

/-- The Rust segment `sg` and the decoded segment `s` agree. -/
structure SegRel (sg : arrive.Seg) (s : Segment) : Prop where
  flags : s.header.flags = Flags.ofNat sg.flags.val
  seq : s.header.seq = UInt32.ofNat sg.seq.val
  ack : s.header.ack = UInt32.ofNat sg.ack.val
  window : s.header.window = UInt16.ofNat sg.window.val
  text : sg.text.val = s.data.length
  stamps : sg.stamps.map (fun p => (UInt32.ofNat p.1.val, UInt32.ofNat p.2.val)) = s.tsValues.head?
  text_le : sg.text.val ≤ 65535
  /-- The urgent pointer (RFC 9293 section 3.1, SEG.UP). -/
  urgent : s.header.urgent.toNat = sg.urgent.val

end TcpLayerTopDataGeneralRxBridge
