import RouterProofs.Contained.Link.PlacesState
import IpLayer.Top.Given.Lists
import LinkNdModel
import LinkLayer.Lemmas.Receive.Envelope
import LinkLayer.Lemmas.Receive.View
import LinkLayer.Lemmas.Nd.Wire.Octets
import Link.Facts.NoVlan

/-! # Ethernet DAD helpers: `probeNonce`, `ndMessage`, `View.conflicts`, and IPv6 own-table capacity

Shared bridge lemmas connecting concrete `Places` DAD probes, ND packet reception,
and IPv6 address installation to `RouterAccept.{probeNonce, ndMessage, ndOptions,
View.underTest, View.conflicts}` and `PlacesOwnInv.v6_mem`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `probeNonce` of an emitted DAD Neighbor Solicitation -/

private theorem spec_ether_carried (m me payload : Octets) (hm : m.length = 6) (hme : me.length = 6)
    (h46 : 46 ≤ payload.length) :
    _root_.Link.Eth.carried (spec (ether m me 0x86dd ++ payload)) = some (0x86dd, spec payload) := by
  have hlen : 14 ≤ (spec (ether m me 0x86dd ++ payload)).length := by
    simp [spec, ether, Wire.length_beBytes, hm, hme]; omega
  have hbe : _root_.Link.be16At (spec (ether m me 0x86dd ++ payload)) 12 = 0x86dd := by
    unfold _root_.Link.be16At _root_.Link.byteAt spec ether
    have h12 : (m ++ me).length = 12 := by simp [hm, hme]
    have hcat : m ++ me ++ Wire.beBytes 2 0x86dd ++ payload =
        (m ++ me) ++ (0x86#u8 :: 0xdd#u8 :: payload) := by
      simp [Wire.beBytes, Wire.byte, List.append_assoc]; exact ⟨rfl, rfl⟩
    rw [hcat, List.map_append, List.map_cons, List.map_cons]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [List.length_map, h12]),
      List.getElem?_append_right (by rw [List.length_map, h12]; omega)]
    rw [List.length_map, h12]
    simp only [Nat.sub_self, show 12 + 1 - 12 = 1 from rfl, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    decide
  have hc := _root_.Link.Eth.carried_untagged hlen (by rw [hbe]; decide) (by rw [hbe]; decide)
  rw [hbe] at hc
  have hdrop : (spec (ether m me 0x86dd ++ payload)).drop 14 = spec payload := by
    unfold ether
    rw [show spec ((m ++ me ++ Wire.beBytes 2 0x86dd) ++ payload) =
        spec (m ++ me ++ Wire.beBytes 2 0x86dd) ++ spec payload from List.map_append ..]
    have h14 : (spec (m ++ me ++ Wire.beBytes 2 0x86dd)).length = 14 := by
      simp [spec, Wire.length_beBytes, hm, hme]
    rw [← h14]; exact List.drop_left
  rw [hdrop] at hc; exact hc

private theorem byte_ofWire_roundtrip (bs : Octets) :
    (spec bs).map (fun b => Wire.byte b.toNat) = bs := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [spec, List.map_cons]
    refine congrArg₂ List.cons ?_ ih
    apply UScalar.eq_of_val_eq
    rw [Wire.byte_val]
    exact Nat.mod_eq_of_lt x.hBounds

private theorem beBytes6_ne_zero {n : U64} (hnz : n ≠ 0#u64) (hlt : n.val < 2 ^ 48) :
    Wire.beBytes 6 n.val ≠ List.replicate 6 0#u8 := by
  intro heq
  have h1 := congrArg Wire.beNat heq
  rw [Wire.beNat_beBytes 6 n.val, Nat.mod_eq_of_lt (by omega : n.val < 256 ^ 6)] at h1
  have hz : Wire.beNat (List.replicate 6 0#u8) = 0 := by decide
  rw [hz] at h1
  exact hnz (UScalar.eq_of_val_eq h1)

/-- `probeNonce` of a DAD Neighbor Solicitation frame written by `emit_dad`
equals `nonceOpt nonce`. -/
theorem probeNonce_of_dad_frame {m me dst aBytes sum opts W out : Octets} {nonce : U64}
    (hm : m.length = 6) (hme : me.length = 6) (hdst : dst.length = 16)
    (ha : aBytes.length = 16) (hsum : sum.length = 2)
    (hW : W = [135#u8, 0#u8] ++ sum ++ [0#u8, 0#u8, 0#u8, 0#u8] ++ aBytes ++ opts)
    (hW_le : W.length ≤ 65535)
    (hholds : Holds (pseudo W.length (Wire.beBytes 16 0) dst ++ W))
    (hout : out = ether m me 0x86dd ++ header6 0 W.length 255 (Wire.beBytes 16 0) dst ++ W)
    (hopts : (nonce = 0#u64 ∧ opts = []) ∨
      (nonce ≠ 0#u64 ∧ nonce.val < 2 ^ 48 ∧ opts = [14#u8, 1#u8] ++ Wire.beBytes 6 nonce.val)) :
    probeNonce out = nonceOpt nonce := by
  have hW_ge : 24 ≤ W.length := by rw [hW]; simp [hsum, ha] ; omega
  have hhdr_len : (header6 0 W.length 255 (Wire.beBytes 16 0) dst).length = 40 := by
    simp [header6, Wire.length_beBytes, hdst]
  let payload := header6 0 W.length 255 (Wire.beBytes 16 0) dst ++ W
  have hout' : out = ether m me 0x86dd ++ payload := by simp [hout, payload, List.append_assoc]
  have hcar := spec_ether_carried m me payload hm hme (by simp [payload, hhdr_len]; omega)
  have hraw_len : 40 ≤ (spec payload).length := by simp [spec, payload, hhdr_len]
  have hhdr_bytes : header6 0 W.length 255 (Wire.beBytes 16 0) dst =
      [0x60#u8, 0#u8, 0#u8, 0#u8, Wire.byte (W.length / 256), Wire.byte W.length, 58#u8, 255#u8] ++
      Wire.beBytes 16 0 ++ dst := by
    have h60 : Wire.beBytes 2 (0x6000 + 0 * 16) = [0x60#u8, 0#u8] := by decide
    have hlen2 : Wire.beBytes 2 W.length = [Wire.byte (W.length / 256), Wire.byte W.length] := by
      simp [Wire.beBytes]
    have h255 : Wire.byte 255 = 255#u8 := by decide
    unfold header6
    rw [h60, hlen2, h255]
    simp
  have hget : ∀ i (hi : i < 8), ((spec payload).getD i 0).toNat =
      ([0x60#u8, 0#u8, 0#u8, 0#u8, Wire.byte (W.length / 256), Wire.byte W.length, 58#u8, 255#u8][i]'(by simp; omega)).val := by
    intro i hi
    have hsplit : payload =
        [0x60#u8, 0#u8, 0#u8, 0#u8, Wire.byte (W.length / 256), Wire.byte W.length, 58#u8, 255#u8] ++
        (Wire.beBytes 16 0 ++ dst ++ W) := by
      simp [payload, hhdr_bytes, List.append_assoc]
    rw [hsplit, spec, List.map_append, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp; omega), List.getElem?_map,
      List.getElem?_eq_getElem (by simp; omega)]
    rfl
  have hver : ((spec payload).getD 0 0).toNat / 16 = 6 := by
    rw [hget 0 (by decide)]; simp only [List.getElem_cons_zero]; decide
  have hhop : (spec payload).getD 7 0 = 255 := UInt8.toNat_inj.mp (by rw [hget 7 (by decide)]; rfl)
  have hsize : ((spec payload).getD 4 0).toNat * 256 + ((spec payload).getD 5 0).toNat = W.length := by
    rw [hget 4 (by decide), hget 5 (by decide)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, Wire.byte_val]
    omega
  have htake : (spec payload).take (40 + W.length) = spec payload :=
    List.take_of_length_le (by simp [spec, payload, hhdr_len])
  have hnh6 : ((spec payload).getD 6 0).toNat = 58 := by rw [hget 6 (by decide)]; rfl
  have hnh6_u8 : byte payload 6 = 58 := by
    unfold byte; have := hget 6 (by decide)
    simp only [spec, List.getD_eq_getElem?_getD, List.getElem?_map] at this
    rw [List.getD_eq_getElem?_getD]
    cases hg : payload[6]? with
    | none => rw [hg] at this; simp at this
    | some b => rw [hg] at this; exact this
  have hchain : ndExtHeaders payload 58 40 = some 40 := by
    have h40_lt : 40 < payload.length := by simp [payload, hhdr_len]; omega
    rw [ndExtHeaders]; simp [h40_lt]
  have hpkt_eq : (spec payload).map (fun b => Wire.byte b.toNat) = payload := byte_ofWire_roundtrip payload
  have hicmp_eq : payload.drop 40 = W := by
    simp [payload, List.drop_append_of_le_length (le_of_eq hhdr_len.symm), hhdr_len]
  have hsrc_eq : part payload 8 16 = Wire.beBytes 16 0 := by
    have hsplit : payload =
        [0x60#u8, 0#u8, 0#u8, 0#u8, Wire.byte (W.length / 256), Wire.byte W.length, 58#u8, 255#u8] ++
        (Wire.beBytes 16 0 ++ (dst ++ W)) := by
      simp [payload, hhdr_bytes, List.append_assoc]
    unfold part; rw [hsplit, List.drop_append_of_le_length (by simp)]
    simp [Wire.length_beBytes]
  have hdst_eq : part payload 24 16 = dst := by
    have hsplit : payload =
        ([0x60#u8, 0#u8, 0#u8, 0#u8, Wire.byte (W.length / 256), Wire.byte W.length, 58#u8, 255#u8] ++
          Wire.beBytes 16 0) ++ (dst ++ W) := by
      simp [payload, hhdr_bytes, List.append_assoc]
    have h24 : ([0x60#u8, 0#u8, 0#u8, 0#u8, Wire.byte (W.length / 256), Wire.byte W.length, 58#u8, 255#u8] ++
        Wire.beBytes 16 0).length = 24 := by simp [Wire.length_beBytes]
    unfold part; rw [hsplit, ← h24, List.drop_left,
      List.take_append_of_le_length (le_of_eq hdst.symm), List.take_of_length_le (le_of_eq hdst)]
  have hbyte0W : byte W 0 = 135 := by unfold byte; rw [hW]; rfl
  have hcode0 : byte W 1 = 0 := by unfold byte; rw [hW]; rfl
  have hdrop24 : W.drop 24 = opts := by
    have hpre : ([135#u8, 0#u8] ++ sum ++ [0#u8, 0#u8, 0#u8, 0#u8] ++ aBytes).length = 24 := by
      simp [hsum, ha]
    rw [hW, ← hpre, List.drop_left]
  have hnd_opt : ndOptions 135 opts = some (nonceOpt nonce, false) := by
    rcases hopts with ⟨rfl, rfl⟩ | ⟨hnz, hlt, rfl⟩
    · rw [ndOptions.eq_1]; rfl
    · have hlen6 : (Wire.beBytes 6 nonce.val).length = 6 := Wire.length_beBytes 6 nonce.val
      have hne0 := beBytes6_ne_zero hnz hlt
      change ndOptions 135 (14#u8 :: 1#u8 :: Wire.beBytes 6 nonce.val) false none false = _
      rw [ndOptions.eq_3]
      simp only [show (1#u8 : U8).val = 1 from rfl, show (14#u8 : U8).val = 14 from rfl,
        hlen6, Bool.not_false, Bool.true_and, beq_self_eq_true, bne_iff_ne.mpr hne0,
        List.take_of_length_le (le_of_eq hlen6), List.drop_of_length_le (le_of_eq hlen6),
        ndOptions.eq_1, nonceOpt, hnz, ↓reduceIte, show (135 == 136) = false by decide, Bool.false_and,
        Bool.false_eq_true]
      rfl
  have hcsum : Wire.onesSum (pseudo W.length (Wire.beBytes 16 0) dst ++ W) = 65535 := hholds
  have h40W : 40 + W.length ≤ (spec payload).length := by simp [spec, payload, hhdr_len]
  unfold probeNonce ndMessage
  rw [hout', hcar]
  simp only [hraw_len, h40W, hver, hhop, hsize, htake, hpkt_eq, hnh6_u8, hchain, hicmp_eq, hsrc_eq, hdst_eq,
    hW_ge, hbyte0W, hcode0, hcsum, hdrop24, hnd_opt, beq_self_eq_true, decide_true, Bool.and_self,
    ↓reduceIte]

/-! ## 2. IPv6 `ExtensionChain` -> `ndExtHeaders`, checksum, and `ndOptions` bridges -/

theorem ndExtOptionsSkip_of_optionsSkip : ∀ (bs : Octets),
    _root_.Link.Nd.optionsSkip (bs.map _root_.Link.ofWire) = true → ndExtOptionsSkip bs = true := by
  intro bs
  induction bs using (measure List.length).wf.induction with
  | h bs ih =>
    intro hsk
    match bs with
    | [] => rw [ndExtOptionsSkip.eq_def]
    | [k] =>
      simp only [List.map_cons, List.map_nil] at hsk
      rw [_root_.Link.Nd.optionsSkip.eq_def] at hsk
      dsimp only at hsk
      have hk_nat : (_root_.Link.ofWire k).toNat = k.val := rfl
      rw [hk_nat] at hsk
      by_cases hk0 : k.val = 0
      · rw [ndExtOptionsSkip.eq_def]; simp only [hk0, beq_self_eq_true, ↓reduceIte]
        rw [ndExtOptionsSkip.eq_def]
      · rw [ite_eq_right hk0] at hsk; cases hsk
    | k :: len :: tail =>
      simp only [List.map_cons] at hsk
      rw [_root_.Link.Nd.optionsSkip.eq_def] at hsk
      dsimp only at hsk
      have hk_nat : (_root_.Link.ofWire k).toNat = k.val := rfl
      have hlen_nat : (_root_.Link.ofWire len).toNat = len.val := rfl
      rw [ndExtOptionsSkip.eq_def]; dsimp only
      by_cases hk0 : k.val = 0
      · rw [hk_nat, ite_eq_left hk0] at hsk
        simp only [hk0, beq_self_eq_true, ↓reduceIte]
        exact ih (len :: tail) (by change (len :: tail).length < (k :: len :: tail).length; simp) hsk
      · rw [hk_nat, ite_eq_right hk0] at hsk
        simp only [List.length_map, hlen_nat, Bool.and_eq_true, decide_eq_true_eq] at hsk
        have hk64 : (k.val / 64 != 0) = false := by simp [hsk.1.1]
        have hle : len.val ≤ tail.length := hsk.1.2
        simp only [show (k.val == 0) = false by simp [hk0], Bool.false_eq_true, ↓reduceIte, hk64, hle]
        exact ih (tail.drop len.val) (by change (tail.drop len.val).length < (k :: len :: tail).length; simp; omega) (by rw [List.map_drop]; exact hsk.2)

/-- Any IPv6 extension chain accepted with an empty `Ipv6Layer` (no AH/ESP) and
non-empty ICMPv6 payload matches `RouterAccept.ndExtHeaders`. -/
theorem ndExtHeaders_of_extensionChain {packet icmp : _root_.Link.Bytes}
    {first : Bool} {nh : Nat} {wire headers : _root_.Link.Bytes} {extra : Nat}
    {route : Option _root_.Link.Nd.Ip6}
    (hc : _root_.Link.Nd.ExtensionChain {} packet icmp false first nh wire headers extra route) :
    ∀ (pkt : Octets) (pos : Nat),
      40 ≤ pos →
      wire = (pkt.drop pos).map _root_.Link.ofWire →
      first = decide (pos = 40) →
      0 < icmp.length →
      ndExtHeaders pkt nh pos = some (pos + headers.length) := by
  induction hc with
  | upper first =>
    intro pkt pos _ hwire _ hicmp_pos
    have hlt : pos < pkt.length := by
      have hl := congrArg List.length hwire; simp at hl; omega
    rw [ndExtHeaders]
    simp [hlt]
  | options first kind h rest headers _ _ kindOk hopFirst size rcvSkip _ ih =>
    intro pkt pos h40 hwire hfirst hicmp_pos
    have hge8 : 8 ≤ h.length := by omega
    have hlen_le : pos + h.length ≤ pkt.length := by
      have hl := congrArg List.length hwire; simp at hl; omega
    have hbyte_h : ∀ i (hi : i < h.length), byte pkt (pos + i) = _root_.Link.byteAt h i := fun i hi => by
      have hget := congrArg (fun l => l[i]?) hwire
      rw [List.getElem?_append_left hi, List.getElem?_map, List.getElem?_drop] at hget
      unfold byte _root_.Link.byteAt
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      cases hg : pkt[pos + i]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hg; omega
      | some b =>
        rw [hg, Option.map_some] at hget
        rw [hget]; rfl
    have hlen_eq : 8 * (byte pkt (pos + 1) + 1) = h.length := by
      rw [hbyte_h 1 (by omega)]; exact size.symm
    have hdrop_h : ((pkt.drop (pos + 2)).take (h.length - 2)).map _root_.Link.ofWire = h.drop 2 := by
      rw [List.map_take, List.map_drop]
      have h1 := congrArg (List.drop 2) hwire
      rw [List.drop_append_of_le_length (by omega), List.map_drop, List.drop_drop] at h1
      have h2 := congrArg (List.take (h.length - 2)) h1
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at h2
      rw [← h2]
    have hskip : ndExtOptionsSkip ((pkt.drop (pos + 2)).take (h.length - 2)) = true :=
      ndExtOptionsSkip_of_optionsSkip _ (hdrop_h.symm ▸ rcvSkip rfl)
    have hrest_wire : rest = (pkt.drop (pos + h.length)).map _root_.Link.ofWire := by
      have h1 := congrArg (List.drop h.length) hwire
      rw [List.drop_left, List.map_drop, List.drop_drop] at h1
      rw [h1, List.map_drop]
    have hnot40 : decide (pos + h.length = 40) = false := by simp; omega
    have hkind_b : ((kind == 0 || kind == 60 || kind == 43) : Bool) = true := by
      rcases kindOk with rfl | rfl <;> decide
    have hhop_ok : ((kind == 0 && pos != 40) : Bool) = false := by
      rcases kindOk with rfl | rfl
      · have := hopFirst rfl; rw [hfirst] at this
        have hp40 : pos = 40 := of_decide_eq_true this
        simp [hp40]
      · simp
    have hne43 : (kind == 43) = false := by rcases kindOk with rfl | rfl <;> decide
    have hpos8 : pos + 8 ≤ pkt.length := by omega
    rw [ndExtHeaders, hkind_b]
    simp only [↓reduceIte, hhop_ok, Bool.false_eq_true, hpos8, hlen_eq, hlen_le, hne43, hskip]
    rw [show byte pkt pos = _root_.Link.byteAt h 0 from hbyte_h 0 (by omega),
      ih pkt (pos + h.length) (by omega) hrest_wire hnot40.symm hicmp_pos, List.length_append, Nat.add_assoc]
  | routing first h rest headers _ _ _ size rcvZero _ _ ih =>
    intro pkt pos h40 hwire _ hicmp_pos
    have hge8 : 8 ≤ h.length := by omega
    have hlen_le : pos + h.length ≤ pkt.length := by
      have hl := congrArg List.length hwire; simp at hl; omega
    have hbyte_h : ∀ i (hi : i < h.length), byte pkt (pos + i) = _root_.Link.byteAt h i := fun i hi => by
      have hget := congrArg (fun l => l[i]?) hwire
      rw [List.getElem?_append_left hi, List.getElem?_map, List.getElem?_drop] at hget
      unfold byte _root_.Link.byteAt
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      cases hg : pkt[pos + i]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hg; omega
      | some b =>
        rw [hg, Option.map_some] at hget
        rw [hget]; rfl
    have hlen_eq : 8 * (byte pkt (pos + 1) + 1) = h.length := by
      rw [hbyte_h 1 (by omega)]; exact size.symm
    have hseg0 : byte pkt (pos + 3) = 0 := by rw [hbyte_h 3 (by omega)]; exact rcvZero rfl
    have hrest_wire : rest = (pkt.drop (pos + h.length)).map _root_.Link.ofWire := by
      have h1 := congrArg (List.drop h.length) hwire
      rw [List.drop_left, List.map_drop, List.drop_drop] at h1
      rw [h1, List.map_drop]
    have hnot40 : decide (pos + h.length = 40) = false := by simp; omega
    have hpos8 : pos + 8 ≤ pkt.length := by omega
    rw [ndExtHeaders, show (43 == 0 || 43 == 60 || 43 == 43) = true by decide,
      show (43 == 0 && pos != 40) = false by simp]
    simp only [↓reduceIte, Bool.false_eq_true, hpos8, hlen_eq, hlen_le, beq_self_eq_true, hseg0]
    rw [show byte pkt pos = _root_.Link.byteAt h 0 from hbyte_h 0 (by omega),
      ih pkt (pos + h.length) (by omega) hrest_wire hnot40.symm hicmp_pos, List.length_append, Nat.add_assoc]
  | authentication _ _ _ _ _ _ _ _ _ _ hauth _ => cases hauth
  | esp _ _ _ _ _ _ _ hauth _ _ _ => cases hauth

/-- `Link.Nd.checksumValid` implies `Wire.onesSum (pseudo ...) = 65535`. -/
theorem checksumValid_to_onesSum (src dst : U128) (icmp : Octets)
    (hcs : _root_.Link.Nd.checksumValid
      { src := LinkWire.ip6 src.val, dst := LinkWire.ip6 dst.val,
        hopLimit := 255, extensionHeaders := [], securityOverhead := 0,
        checksumDestination := none } (icmp.map _root_.Link.ofWire) = true) :
    Wire.onesSum (pseudo icmp.length (core.num.U128.to_be_bytes src).val
      (core.num.U128.to_be_bytes dst).val ++ icmp) = 65535 := by
  have h1 : _root_.Link.Nd.onesSum (_root_.Link.Nd.pseudoHeader (LinkWire.ip6 src.val)
      (LinkWire.ip6 dst.val) icmp.length ++ icmp.map _root_.Link.ofWire) = 65535 := by
    simpa [_root_.Link.Nd.checksumValid, _root_.Link.Nd.IpFields.pseudoDestination] using hcs
  rw [_root_.Link.Nd.onesSum, List.map_append] at h1
  have hmap_id : ∀ l : Octets, (l.map _root_.Link.ofWire).map _root_.Link.toWire = l := fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hmap_id icmp] at h1
  have hpseudo : (_root_.Link.Nd.pseudoHeader (LinkWire.ip6 src.val) (LinkWire.ip6 dst.val) icmp.length).map
      _root_.Link.toWire =
      pseudo icmp.length (core.num.U128.to_be_bytes src).val (core.num.U128.to_be_bytes dst).val := by
    unfold _root_.Link.Nd.pseudoHeader _root_.Link.u32 pseudo
    simp only [List.map_append, CodecMeaning.u128_to_be_bytes, LinkWire.ip6_bytes]
    have htail : ([0, 0, 0, 58] : _root_.Link.Bytes).map _root_.Link.toWire = Wire.beBytes 4 58 := by decide
    rw [hmap_id (Wire.beBytes 4 icmp.length), htail]
  rw [hpseudo] at h1; exact h1

private theorem ndOptions_step_of_scanOptions (msgKind : Nat) :
    ∀ (opts : Octets) (raws : List _root_.Link.Nd.RawOption) (seen : Bool) (found : Option Octets) (hasSlla : Bool),
      _root_.Link.Nd.scanOptions (opts.map _root_.Link.ofWire) = (raws, none) →
      (msgKind = 136 → ∀ r ∈ raws, r.type = 2 → r.len = 1) →
      ∃ found' hasSlla',
        ndOptions msgKind opts seen found hasSlla = some (found', hasSlla') ∧
        hasSlla' = (hasSlla || raws.any (fun r => r.type == 1)) ∧
        (seen = true → found' = found) ∧
        (seen = false →
          match raws.find? (fun r => r.type == 14) with
          | none => found' = found
          | some r =>
            found' = if r.len == 1 && r.body.map _root_.Link.toWire != List.replicate 6 0#u8
              then some (r.body.map _root_.Link.toWire) else none) := by
  intro opts
  induction opts using (measure List.length).wf.induction with
  | h opts ih =>
    intro raws seen found hasSlla hsc htlla
    match opts with
    | [] =>
      rw [_root_.Link.Nd.scanOptions_eq] at hsc
      obtain ⟨rfl, _⟩ := Prod.mk.inj hsc
      refine ⟨found, hasSlla, ndOptions.eq_1 msgKind _ _ _, by simp, fun _ => rfl, fun _ => rfl⟩
    | [_] =>
      rw [_root_.Link.Nd.scanOptions_eq] at hsc; simp at hsc
    | kind :: len :: rest =>
      rw [_root_.Link.Nd.scanOptions_eq] at hsc
      simp only [List.map_cons] at hsc
      have hlen_val : (_root_.Link.ofWire len).toNat = len.val := rfl
      have hkind_val : (_root_.Link.ofWire kind).toNat = kind.val := rfl
      by_cases hz : len.val = 0
      · simp [hlen_val, hz] at hsc
      have hnot_short : ¬ (8 * len.val - 2 > rest.length) := by
        intro hgt; simp [hlen_val, hz, hgt] at hsc
      simp only [hlen_val, hz, hnot_short, ↓reduceIte, List.length_map, Prod.mk.injEq] at hsc
      obtain ⟨hraws_eq, herr⟩ := hsc
      let total := len.val * 8
      have htotal_eq : total - 2 = 8 * len.val - 2 := by dsimp [total]; omega
      have hle_tot : total ≤ rest.length + 2 := by dsimp [total]; omega
      have hlt_drop : (rest.drop (total - 2)).length < (kind :: len :: rest).length := by
        simp; omega
      have hsc_tail : _root_.Link.Nd.scanOptions ((rest.drop (total - 2)).map _root_.Link.ofWire) =
          ((_root_.Link.Nd.scanOptions ((rest.map _root_.Link.ofWire).drop (8 * len.val - 2))).1, none) := by
        rw [List.map_drop, htotal_eq]; exact Prod.ext rfl herr
      let r0 : _root_.Link.Nd.RawOption :=
        ⟨kind.val, len.val, (rest.map _root_.Link.ofWire).take (8 * len.val - 2)⟩
      have hraws_cons : raws = r0 :: (_root_.Link.Nd.scanOptions ((rest.map _root_.Link.ofWire).drop (8 * len.val - 2))).1 :=
        hraws_eq.symm
      have htlla_tail : msgKind = 136 → ∀ r ∈ (_root_.Link.Nd.scanOptions ((rest.map _root_.Link.ofWire).drop (8 * len.val - 2))).1,
          r.type = 2 → r.len = 1 := fun hm r hr ht => htlla hm r (hraws_cons ▸ List.mem_cons_of_mem _ hr) ht
      have hnot_bad : ((msgKind == 136 && kind.val == 2 && len.val != 1) : Bool) = false := by
        by_cases h1 : msgKind = 136 ∧ kind.val = 2
        · have hl1 := htlla h1.1 r0 (hraws_cons ▸ List.mem_cons_self ..) h1.2
          simp [r0] at hl1; simp [hl1]
        · by_cases hm : msgKind = 136
          · have hk2 : kind.val ≠ 2 := fun h => h1 ⟨hm, h⟩
            simp [hk2]
          · simp [hm]
      have hr0_body : r0.body.map _root_.Link.toWire = rest.take (total - 2) := by
        dsimp [r0]; rw [← List.map_take, htotal_eq]
        induction rest.take (8 * len.val - 2) with
        | nil => rfl
        | cons x xs ihx => simp [ihx]
      have hnd_unfold : ndOptions msgKind (kind :: len :: rest) seen found hasSlla =
          if (!seen && kind.val == 14) = true then
            ndOptions msgKind (rest.drop (total - 2)) true
              (if len.val == 1 && rest.take (total - 2) != List.replicate 6 0#u8
                then some (rest.take (total - 2)) else none)
              (hasSlla || kind.val == 1)
          else
            ndOptions msgKind (rest.drop (total - 2)) seen found (hasSlla || kind.val == 1) := by
        rw [ndOptions.eq_3]
        simp [hz, hnot_bad, total, hle_tot]
      rw [hnd_unfold]
      by_cases h14 : (!seen && kind.val == 14) = true
      · rw [ite_eq_left h14]
        have hseenf : seen = false := by cases seen <;> simp at h14 ⊢
        have hk14 : kind.val = 14 := by simpa [hseenf] using h14
        let n0 := if len.val == 1 && rest.take (total - 2) != List.replicate 6 0#u8
          then some (rest.take (total - 2)) else none
        obtain ⟨f', hs', hrun, hhs, hseen_t, _⟩ :=
          ih (rest.drop (total - 2)) hlt_drop _ true n0 (hasSlla || kind.val == 1) hsc_tail htlla_tail
        refine ⟨f', hs', hrun, ?_, (fun h => by rw [hseenf] at h; cases h), (fun _ => ?_)⟩
        · rw [hhs, hraws_cons, List.any_cons, Bool.or_assoc]
        · rw [hseen_t rfl, hraws_cons, List.find?_cons_of_pos (by simp [r0, hk14])]
          dsimp only; rw [hr0_body]
      · rw [ite_eq_right h14]
        obtain ⟨f', hs', hrun, hhs, hseen_t, hseen_f⟩ :=
          ih (rest.drop (total - 2)) hlt_drop _ seen found (hasSlla || kind.val == 1) hsc_tail htlla_tail
        refine ⟨f', hs', hrun, ?_, hseen_t, (fun hs0 => ?_)⟩
        · rw [hhs, hraws_cons, List.any_cons, Bool.or_assoc]
        · have hk_ne14 : (kind.val == 14) = false := by
            cases hc : (kind.val == 14)
            · rfl
            · exact absurd (by simp [hs0, hc]) h14
          rw [hraws_cons, List.find?_cons_of_neg (by simp [r0, hk_ne14])]
          exact hseen_f hs0

/-- Bridges `Link.Nd.scanOptions` to `RouterAccept.ndOptions` on the ICMPv6 option bytes. -/
theorem ndOptions_of_scanOptions (msgKind : Nat) {opts : Octets} {raws : List _root_.Link.Nd.RawOption}
    (hsc : _root_.Link.Nd.scanOptions (opts.map _root_.Link.ofWire) = (raws, none))
    (htlla : msgKind = 136 → ∀ r ∈ raws, r.type = 2 → r.len = 1) :
    ∃ optNonce hasSlla,
      ndOptions msgKind opts = some (optNonce, hasSlla) ∧
      hasSlla = raws.any (fun r => r.type == 1) ∧
      match raws.find? (fun r => r.type == 14) with
      | none => optNonce = none
      | some r =>
        optNonce = if r.len == 1 && r.body.map _root_.Link.toWire != List.replicate 6 0#u8
          then some (r.body.map _root_.Link.toWire) else none := by
  obtain ⟨f', hs', hrun, hhs, _, hsf⟩ := ndOptions_step_of_scanOptions msgKind opts raws false none false hsc htlla
  exact ⟨f', hs', hrun, by simpa using hhs, hsf rfl⟩

/-! ## 3. IPv6 own-table capacity pigeonhole (`v6_mem`) -/

/-- Each IPv6 CIDR in `addrs` yields at most two IPv6 `AnswersFor` addresses (itself and its anycast),
so any `Nodup` list of distinct IPv6 `nd.Own` addresses answering for `p` that omits another
IPv6 `AnswersFor` address has length `< 8` when `(IpGiven.sixes addrs).length ≤ 4`. -/
theorem v6_own_len_lt8_of_answers {R : Type} {p : Nat} {set' : PortSet} {v' : View R}
    (hat' : v'.At p set') (hn6 : (IpGiven.sixes set'.addrs).length ≤ 4)
    (xs : List nd.Own) (hnd : (xs.map nd.Own.address).Nodup)
    (hall : ∀ x ∈ xs, v'.AnswersFor p (core.num.U128.to_be_bytes x.address).val)
    (a : U128) (ha : v'.AnswersFor p (core.num.U128.to_be_bytes a).val)
    (hnot : ∀ x ∈ xs, x.address ≠ a) :
    xs.length < 8 := by
  let pool : List U128 := (IpGiven.sixes set'.addrs).flatMap fun c =>
    [c.address, core.num.U128.from_be_bytes (Std.Array.make 16#usize
      (Wire.beBytes 16 ((core.num.U128.to_be_bytes c.address).val |> Wire.beNat |>
        fun n => n / 2 ^ (128 - c.prefix.val) * 2 ^ (128 - c.prefix.val))) (Wire.length_beBytes ..))]
  have hpool_len : pool.length ≤ 8 := by
    have hfl : pool.length = 2 * (IpGiven.sixes set'.addrs).length := by
      dsimp only [pool]; induction IpGiven.sixes set'.addrs with
      | nil => simp
      | cons _ t ih => simp [ih]; omega
    omega
  have hin_pool : ∀ u : U128, v'.AnswersFor p (core.num.U128.to_be_bytes u).val → u ∈ pool := by
    intro u hu
    obtain ⟨own, n, ⟨set1, hat1, c, hc, rfl, rfl⟩, hdisj⟩ := hu
    unfold View.At at hat' hat1; rw [hat'] at hat1; obtain rfl := Option.some.inj (Option.some.inj hat1)
    cases hca : c.address with
    | V4 o =>
      rcases hdisj with heq | hany
      · rw [hca] at heq
        have hl := congrArg List.length heq
        simp [octetsOf, o.property, (core.num.U128.to_be_bytes u).property] at hl
      · obtain ⟨_, _, hcov, _⟩ := hany
        rw [hca] at hcov
        have hl := hcov.1
        simp [octetsOf, o.property, (core.num.U128.to_be_bytes u).property] at hl
    | V6 o =>
      let c6 : fictionet_layer_ip.Cidr6 := ⟨core.num.U128.from_be_bytes o, c.length⟩
      have hc6_mem : c6 ∈ IpGiven.sixes set'.addrs :=
        List.mem_filterMap.mpr ⟨c, hc, by simp [hca, c6]⟩
      refine List.mem_flatMap.mpr ⟨c6, hc6_mem, ?_⟩
      simp only [List.mem_cons]
      rcases hdisj with heq | hany
      · left
        rw [hca] at heq
        have ho_eq : core.num.U128.to_be_bytes u = o := (Array.eq_iff _ _).mpr heq
        dsimp only [c6]
        rw [← ho_eq, AddressOctets.u128_from_to]
      · right
        obtain ⟨_, _, hcov, hhost0⟩ := hany
        rw [hca] at hcov
        have hu_nat : Wire.beNat (core.num.U128.to_be_bytes u).val = u.val := by
          have hlt128 : u.val < 256 ^ 16 := by have := u.hBounds; simp [UScalarTy.numBits] at this; omega
          rw [CodecMeaning.u128_to_be_bytes, Wire.beNat_beBytes 16 u.val, Nat.mod_eq_of_lt hlt128]
        have ho_nat : Wire.beNat o.val = (core.num.U128.from_be_bytes o).val := by
          exact (CodecMeaning.u128_from_be_bytes o).symm
        have hu128 : Wire.beNat (core.num.U128.to_be_bytes u).val < 2 ^ 128 := by
          rw [hu_nat]; exact u.hBounds
        have ho128 : Wire.beNat o.val < 2 ^ 128 := by
          rw [ho_nat]; exact (core.num.U128.from_be_bytes o).hBounds
        have h16u : (core.num.U128.to_be_bytes u).val.length = 16 := (core.num.U128.to_be_bytes u).property
        have hdiv : u.val / 2 ^ (128 - c.length.val) = (core.num.U128.from_be_bytes o).val / 2 ^ (128 - c.length.val) := by
          obtain ⟨_, hc_eq⟩ := hcov
          simp only [FictionetSpec.Router.Route.covers, octetsOf, h16u, show 8 * 16 = 128 from rfl,
            Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hu128, Nat.mod_eq_of_lt ho128] at hc_eq
          rw [← hu_nat, ← ho_nat]; exact hc_eq.2
        have hmod : u.val % 2 ^ (128 - c.length.val) = 0 := by rwa [← hu_nat]
        have hu_eq : u.val = (core.num.U128.from_be_bytes o).val / 2 ^ (128 - c.length.val) * 2 ^ (128 - c.length.val) := by
          have := Nat.div_add_mod u.val (2 ^ (128 - c.length.val))
          rw [hdiv, hmod, Nat.add_zero, Nat.mul_comm] at this; exact this.symm
        left
        apply UScalar.eq_of_val_eq
        rw [CodecMeaning.u128_from_be_bytes, Std.Array.make_val, Wire.beNat_beBytes]
        have hbe_o : Wire.beNat (core.num.U128.to_be_bytes c6.address).val = (core.num.U128.from_be_bytes o).val := by
          dsimp [c6]; rw [AddressOctets.u128_to_from, ho_nat]
        rw [hbe_o, ← hu_eq]
        have hlt128 : u.val < 256 ^ 16 := by have := u.hBounds; simp [UScalarTy.numBits] at this; omega
        exact (Nat.mod_eq_of_lt hlt128).symm
  have hnd' : (a :: xs.map nd.Own.address).Nodup :=
    List.nodup_cons.mpr ⟨fun hm => by obtain ⟨x, hx, hxa⟩ := List.mem_map.mp hm; exact hnot x hx hxa, hnd⟩
  have hsub : ∀ u ∈ a :: xs.map nd.Own.address, u ∈ pool := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | htail
    · exact hin_pool u ha
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp htail; exact hin_pool x.address (hall x hx)
  have hle := List.Subperm.length_le (List.subperm_of_subset hnd' hsub)
  rw [List.length_cons, List.length_map] at hle
  omega

/-! ## 4. `ndwire.envelope` wire bridge and `readFailed` conflict membership -/

theorem ofWire_inj_nd : Function.Injective _root_.Link.ofWire := fun _ _ h =>
  UScalar.eq_of_val_eq (congrArg UInt8.toNat h)

theorem ip6At_to_part (bs : Octets) (off : Nat) (hlen : off + 16 ≤ bs.length) (addr : U128)
    (hip : _root_.Link.Nd.ip6At (bs.map _root_.Link.ofWire) off = LinkLayerState.ip6Of addr) :
    part bs off 16 = (core.num.U128.to_be_bytes addr).val := by
  have hbytes : (core.num.U128.to_be_bytes addr).val.map _root_.Link.ofWire =
      (LinkLayerState.ip6Of addr).toList := by
    change _ = LinkLayerState.bytes16 addr
    exact LinkLayerNdWire.to_be_bytes16_eq addr
  have hpart_map : (part bs off 16).map _root_.Link.ofWire =
      (_root_.Link.Nd.ip6At (bs.map _root_.Link.ofWire) off).toList := by
    unfold part _root_.Link.Nd.ip6At
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      have hi16 : i < 16 := by simpa using hi2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop,
        Vector.getElem_toList, Vector.getElem_ofFn,
        List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show off + i < bs.length by omega)]
      rfl
  rw [hip, ← hbytes] at hpart_map
  exact List.map_injective_iff.mpr ofWire_inj_nd hpart_map

/-- IPv6 header and extension-chain wire facts from `ndwire.envelope p = ok (some env)`,
matching the exact fields checked by `RouterAccept.ndMessage`. -/
theorem envelope_to_ip6_wire {p : Slice U8} {env : ndwire.Envelope}
    (henv : ndwire.envelope p = ok (some env)) :
    let raw := spec p.val
    40 ≤ raw.length ∧
    (raw.getD 0 0).toNat / 16 = 6 ∧
    raw.getD 7 0 = UInt8.ofNat env.hop_limit.val ∧
    env.end.val = 40 + (raw.getD 4 0).toNat * 256 + (raw.getD 5 0).toNat ∧
    ndExtHeaders (p.val.take env.end.val) (byte (p.val.take env.end.val) 6) 40 = some env.start.val ∧
    part (p.val.take env.end.val) 8 16 = (core.num.U128.to_be_bytes env.source).val ∧
    part (p.val.take env.end.val) 24 16 = (core.num.U128.to_be_bytes env.destination).val := by
  obtain ⟨res, hres, hspec⟩ := LinkLayerReceive.envelope_spec p
  rw [henv] at hres; obtain rfl := Library.ok_inj hres
  obtain ⟨h40, hlt, hend, hend_eq, _, hmatch, _⟩ := hspec
  obtain ⟨hdr, payload, route, hpkt, hhlen, hver, hplen, hhop, hsrc, hdst, hchain, hpaylen, _⟩ := hmatch
  have hraw_eq : (p.val.map _root_.Link.ofWire) = spec p.val := rfl
  change env.end.val = 40 + _root_.Link.be16At (spec p.val) 4 at hend_eq
  have htake_eq : (spec p.val).take (40 + _root_.Link.be16At (spec p.val) 4) = (spec p.val).take env.end.val := by
    rw [← hend_eq]
  rw [hraw_eq, htake_eq] at hpkt
  have hhdr_take : hdr = ((spec p.val).take env.end.val).take 40 := by
    have h1 := congrArg (List.take 40) hpkt
    rw [List.take_append_of_le_length (le_of_eq hhlen.symm), List.take_of_length_le (le_of_eq hhlen)] at h1
    exact h1.symm
  have hpay_drop : payload = ((p.val.take env.end.val).drop 40).map _root_.Link.ofWire := by
    have h1 := congrArg (List.drop hdr.length) hpkt
    rw [List.drop_left, hhlen] at h1
    rw [← h1, List.map_drop, List.map_take]; rfl
  have hget_hdr : ∀ i < 40, hdr.getD i 0 = (spec p.val).getD i 0 := fun i hi => by
    rw [hhdr_take, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt hi, List.getElem?_take_of_lt (by omega)]
  have hget_pkt : ∀ i < 40, ((spec p.val).take env.end.val).getD i 0 = hdr.getD i 0 := fun i hi => by
    rw [hget_hdr i hi, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega)]
  have hbe4 : _root_.Link.be16At (spec p.val) 4 = ((spec p.val).getD 4 0).toNat * 256 + ((spec p.val).getD 5 0).toNat := by
    unfold _root_.Link.be16At _root_.Link.byteAt; rfl
  have hhop_u8 : (spec p.val).getD 7 0 = UInt8.ofNat env.hop_limit.val := by
    have h1 : ((spec p.val).getD 7 0).toNat = env.hop_limit.val := by
      rw [← hget_hdr 7 (by decide)]; exact hhop
    have hlt256 : env.hop_limit.val < 256 := env.hop_limit.hBounds
    apply UInt8.toNat_inj.mp; rw [h1]; simp [Nat.mod_eq_of_lt hlt256]
  have hicmp_pos : 0 < (LinkLayerReceive.wireSlice p env.start.val env.end.val).length := by
    rw [LinkLayerReceive.wireSlice_length p env.start.val env.end.val (by omega) hend]; omega
  have hchain_eq := ndExtHeaders_of_extensionChain hchain (p.val.take env.end.val) 40 (le_refl 40) hpay_drop rfl hicmp_pos
  have hext_len : (LinkLayerReceive.wireSlice p 40 env.start.val).length = env.start.val - 40 :=
    LinkLayerReceive.wireSlice_length p 40 env.start.val h40 (by omega)
  rw [hext_len, show 40 + (env.start.val - 40) = env.start.val by omega] at hchain_eq
  have hnh6 : byte (p.val.take env.end.val) 6 = _root_.Link.byteAt hdr 6 := by
    unfold byte _root_.Link.byteAt
    rw [← hget_pkt 6 (by decide), show (spec p.val).take env.end.val = (p.val.take env.end.val).map _root_.Link.ofWire by
      rw [List.map_take]; rfl, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (p.val.take env.end.val)[6]? <;> rfl
  rw [← hnh6] at hchain_eq
  have hip6_end : ∀ off (hoff : off + 16 ≤ 40) (addr : U128),
      _root_.Link.Nd.ip6At hdr off = LinkLayerState.ip6Of addr →
      part (p.val.take env.end.val) off 16 = (core.num.U128.to_be_bytes addr).val := fun off hoff addr ha => by
    apply ip6At_to_part (p.val.take env.end.val) off (by simp; omega) addr
    rw [← ha]
    apply Vector.ext; intro i hi
    simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn]
    rw [List.map_take, hraw_eq, hget_pkt (off + i) (by omega)]
  refine ⟨by simp [spec]; omega,
    by rw [← hget_hdr 0 (by decide)]; exact hver,
    hhop_u8,
    by rw [hend_eq, hbe4]; omega,
    hchain_eq,
    hip6_end 8 (by decide) env.source hsrc,
    hip6_end 24 (by decide) env.destination hdst⟩

/-- Builds `RouterAccept.ndMessage f = some (...)` from `EthCarries`, `ndwire.envelope`,
and the ICMPv6 body/checksum/options facts returned by `ndwire_read_wire_facts`. -/
theorem ndMessage_of_envelope_and_icmp {f : Octets} {data : Slice U8} {env : ndwire.Envelope}
    {target : U128} {optNonce : Option Octets} {hasSlla : Bool}
    (hcar : EthCarries f 0x86dd data.val)
    (henv : ndwire.envelope data = ok (some env))
    (hend : env.end.val ≤ data.val.length)
    (hhop : env.hop_limit.val = 255)
    (hlen24 : 24 ≤ ((data.val.drop env.start.val).take (env.end.val - env.start.val)).length)
    (hcode0 : byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 1 = 0)
    (htgt : part ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 8 16 =
      (core.num.U128.to_be_bytes target).val)
    (hcsum : Wire.onesSum (pseudo ((data.val.drop env.start.val).take (env.end.val - env.start.val)).length
      (core.num.U128.to_be_bytes env.source).val (core.num.U128.to_be_bytes env.destination).val ++
      ((data.val.drop env.start.val).take (env.end.val - env.start.val))) = 65535)
    (hopts : ndOptions (byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0)
      (((data.val.drop env.start.val).take (env.end.val - env.start.val)).drop 24) =
      some (optNonce, hasSlla)) :
    let icmpU8 := (data.val.drop env.start.val).take (env.end.val - env.start.val)
    ndMessage f = some (byte icmpU8 0, byte icmpU8 4,
      (core.num.U128.to_be_bytes env.source).val,
      (core.num.U128.to_be_bytes env.destination).val,
      (core.num.U128.to_be_bytes target).val, optNonce, hasSlla) := by
  obtain ⟨hraw40, hver, hhop7, hend_eq, hchain, hsrc, hdst⟩ := envelope_to_ip6_wire henv
  have hcar' : _root_.Link.Eth.carried (spec f) = some (0x86dd, spec data.val) := hcar
  have hhop255 : (spec data.val).getD 7 0 = 255 := by rw [hhop7, hhop]; rfl
  have htake_rt : ((spec data.val).take env.end.val).map (fun b => Wire.byte b.toNat) =
      data.val.take env.end.val := by
    rw [show (spec data.val).take env.end.val = spec (data.val.take env.end.val) by simp [spec, List.map_take]]
    exact byte_ofWire_roundtrip (data.val.take env.end.val)
  have hicmp_eq : (data.val.take env.end.val).drop env.start.val =
      (data.val.drop env.start.val).take (env.end.val - env.start.val) := List.drop_take
  unfold ndMessage
  rw [hcar']
  have hsz_eq' : 40 + (((spec data.val).getD 4 0).toNat * 256 + ((spec data.val).getD 5 0).toNat) = env.end.val := by
    omega
  have hraw_len : env.end.val ≤ (spec data.val).length := by simp [spec]; exact hend
  simp only [hraw40, hver, hhop255, hsz_eq', hraw_len, htake_rt, hchain, hicmp_eq,
    hsrc, hdst, hlen24, hcode0, hcsum, hopts, htgt, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]

/-- A tentative own address on an Ethernet port with `s.now.val = v.ms` and a fresh
DAD timer (`dad.sent ≠ 0 → s.now.val < deadline.val`) is `v.underTest` whenever it
is not yet in `v.failed`. -/
theorem tentative_underTest_of_not_failed {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {at_ : Usize} {own : nd.Own}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : s.now.val = v.ms)
    (hat : at_.val < s.nd.own_len.val) (hget : s.nd.own.val[at_.val]? = some own)
    (hst : own.state = .Tentative)
    (hfresh_dl : own.dad.sent ≠ 0#u32 → s.now.val < own.deadline.val)
    (hnf : (p, (core.num.U128.to_be_bytes own.address).val) ∉ v.failed) :
    v.underTest p (core.num.U128.to_be_bytes own.address).val = true := by
  unfold View.underTest
  have hnf_b : (!v.failed.contains (p, (core.num.U128.to_be_bytes own.address).val)) = true := by
    simp [hnf]
  rw [hnf_b, Bool.true_and]
  have hu := h.untested_inv heth
  by_cases h0 : own.dad.sent = 0#u32
  · have hnt : (v.tested.any fun t => t.1 == p && t.2.1 == (core.num.U128.to_be_bytes own.address).val) = false := by
      apply List.any_eq_false.mpr; intro t ht; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
      intro h1 h2
      exact absurd h0 (hu.tested_nonce_eq at_.val hat own hget hst t.2.2.1 t.2.2.2
        (by rcases t with ⟨a, b, c, d⟩; dsimp only at h1 h2 ⊢; rw [h1, h2] at ht; exact ht)).1
    simp only [hnt, Bool.false_eq_true, ↓reduceIte]
    have hmem := hu.tentative_untested at_.val hat own hget hst h0
    simp [hmem]
  · have hmem := hu.tentative_tested at_.val hat own hget hst h0
    have hdl_lt : v.ms < own.deadline.val := hnow ▸ hfresh_dl h0
    have hdad := h.extra.own_dad_inv at_.val hat own hget hst
    have hpos : 0 < own.dad.sent.val := by
      have : own.dad.sent.val ≠ 0 := fun hz => h0 (UScalar.eq_of_val_eq hz); omega
    have hdl_eq := hdad.2.2 hpos
    rw [(h.own_inv heth).retrans_ms_eq] at hdl_eq
    have hlt1000 : v.ms < own.last.val + 1000 := by
      have h1000 : (1000#u64).val = 1000 := rfl
      rw [h1000] at hdl_eq; omega
    have hyt : (v.tested.any fun t => t.1 == p && t.2.1 == (core.num.U128.to_be_bytes own.address).val) = true :=
      List.any_eq_true.mpr ⟨(_, _, own.last.val, nonceOpt own.nonce), hmem, by simp⟩
    simp only [hyt, ↓reduceIte]
    exact List.any_eq_true.mpr ⟨(p, (core.num.U128.to_be_bytes own.address).val, own.last.val, nonceOpt own.nonce),
      hmem, by simp [hlt1000]⟩

/-- Membership in `v.failed ++ readFailed v p set f` whenever a tentative own address
encounters a DAD conflict (`v.conflicts p f a = true`). -/
theorem mem_failed_append_readFailed {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {f : Octets} {at_ : Usize} {own : nd.Own}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : s.now.val = v.ms)
    (hat : at_.val < s.nd.own_len.val) (hget : s.nd.own.val[at_.val]? = some own)
    (hst : own.state = .Tentative)
    (hfresh_dl : own.dad.sent ≠ 0#u32 → s.now.val < own.deadline.val)
    (hconf : v.conflicts p f (core.num.U128.to_be_bytes own.address).val = true) :
    (p, (core.num.U128.to_be_bytes own.address).val) ∈ v.failed ++ readFailed v p set f := by
  by_cases hf : (p, (core.num.U128.to_be_bytes own.address).val) ∈ v.failed
  · exact List.mem_append_left _ hf
  · apply List.mem_append_right
    have hset_eth : set.device.medium = .Ethernet := by
      rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, _⟩
      · rw [heth] at hip; cases hip
      · exact hdev
    unfold readFailed; rw [hset_eth]
    have hown_in : (core.num.U128.to_be_bytes own.address).val ∈ v.own p :=
      (h.own_inv heth).v6_own at_.val hat own hget ((h.own_inv heth).tentative_non_anycast at_.val hat own hget hst)
    have hut := tentative_underTest_of_not_failed h heth hnow hat hget hst hfresh_dl hf
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hown_in, by simp [hut, hconf]⟩, rfl⟩

/-- `interface::Used::known6` records every non-failed, non-`Incomplete` IPv6 cache row's address. -/
theorem used_known6_mem {D : Type} {used : interface.Used D} {k6 : Std.Array U128 8#usize}
    (hrun : interface.Used.known6 used = ok k6) :
    ∀ n ∈ used.link.nd.cache.val, n.failed = false → n.entry.reach ≠ .Incomplete →
      n.address ∈ k6.val := by
  have hloop : ∀ (m : Nat) (out out' : Std.Array U128 8#usize) (i : Usize),
      8 - i.val = m → i.val ≤ 8 →
      (∀ j < i.val, ∀ n, used.link.nd.cache.val[j]? = some n →
        n.failed = false → n.entry.reach ≠ .Incomplete → out.val[j]? = some n.address) →
      interface.Used.known6_loop out used.link.nd.cache.to_slice i = ok out' →
      ∀ j < 8, ∀ n, used.link.nd.cache.val[j]? = some n →
        n.failed = false → n.entry.reach ≠ .Incomplete → out'.val[j]? = some n.address := by
    intro m; induction m with
    | zero =>
      intro out out' i hm hle hpre hr
      have hge : ¬ ((i < Slice.len used.link.nd.cache.to_slice) && (i < 8#usize)) := by
        have : (Slice.len used.link.nd.cache.to_slice).val = 8 := by
          rw [Slice.len_val, Slice.length, Array.val_to_slice, used.link.nd.cache.property]; simp
        scalar_tac
      rw [interface.Used.known6_loop.eq_1, ite_eq_right hge] at hr
      obtain rfl := Library.ok_inj hr
      intro j hj; exact hpre j (by omega)
    | succ m ih =>
      intro out out' i hm hle hpre hr
      have hlt8 : i.val < 8 := by omega
      have hlen8 : (Slice.len used.link.nd.cache.to_slice).val = 8 := by
        rw [Slice.len_val, Slice.length, Array.val_to_slice, used.link.nd.cache.property]; simp
      have hcond : ((i < Slice.len used.link.nd.cache.to_slice) && (i < 8#usize)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> scalar_tac
      rw [interface.Used.known6_loop.eq_1, ite_eq_left hcond] at hr
      obtain ⟨row, hrow, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨row', hrow', hrow_val⟩ := Library.ok_of_spec
        (Slice.index_usize_spec used.link.nd.cache.to_slice i (by
          rw [Slice.length, Array.val_to_slice, used.link.nd.cache.property]; simpa using hlt8))
      obtain rfl := Library.ok_inj (hrow.symm.trans hrow')
      have hrow_get : used.link.nd.cache.val[i.val]? = some row := by
        rw [List.getElem?_eq_getElem (by rw [used.link.nd.cache.property]; simpa using hlt8)]
        exact congrArg some (by simpa [Array.val_to_slice] using hrow_val.symm)
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      have hb_false : row.entry.reach ≠ .Incomplete → b = false := by
        cases hrc : row.entry.reach <;> rw [hrc] at hb
        · intro h; exact (h rfl).elim
        all_goals intro _; exact (Library.ok_inj hb).symm
      obtain ⟨out1, hout1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨i2, hi2, hr⟩ := Library.bind_ok_inv hr
      have hi2v : i2.val = i.val + 1 := by rw [Library.add_val hi2]; rfl
      refine ih out1 out' i2 (by omega) (by omega) (fun j hj n hget hnf hni => ?_) hr
      by_cases hji : j = i.val
      · subst hji
        rw [hrow_get] at hget; obtain rfl := Option.some.inj hget
        have hnb : (¬ row.failed) && (¬ b) = true := by
          rw [hb_false hni, hnf]; rfl
        rw [ite_eq_left (by simpa using hnb)] at hout1
        obtain ⟨u1, hu1, hu1v⟩ := Library.ok_of_spec (Std.Array.update_spec out i row.address (by scalar_tac))
        obtain rfl := Library.ok_inj (hout1.symm.trans hu1)
        have hout1_val : out1.val = out.val.set i.val row.address := by simp [hu1v]
        rw [hout1_val, List.getElem?_set_self (by rw [out.property]; simpa using hlt8)]
      · have hpre_j := hpre j (by omega) n hget hnf hni
        split at hout1
        · obtain ⟨u1, hu1, hu1v⟩ := Library.ok_of_spec (Std.Array.update_spec out i row.address (by scalar_tac))
          obtain rfl := Library.ok_inj (hout1.symm.trans hu1)
          have hout1_val : out1.val = out.val.set i.val row.address := by simp [hu1v]
          rw [hout1_val, List.getElem?_set_ne (Ne.symm hji)]; exact hpre_j
        · obtain rfl := Library.ok_inj hout1; exact hpre_j
  unfold interface.Used.known6 at hrun
  have hasref : Array.Insts.CoreConvertAsRefSlice.as_ref used.link.nd.cache = ok used.link.nd.cache.to_slice := rfl
  simp only [hasref, Std.bind_ok] at hrun
  have hres := hloop 8 (Std.Array.repeat 8#usize 0#u128) k6 0#usize (by scalar_tac) (by scalar_tac)
    (fun j hj => by have : (0#usize : Usize).val = 0 := rfl; omega) hrun
  intro n hn hnf hni
  obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn
  have hj8 : j < 8 := by rw [used.link.nd.cache.property] at hj; simpa using hj
  have hget : used.link.nd.cache.val[j]? = some n := by rw [List.getElem?_eq_getElem hj, hnj]
  exact List.mem_of_getElem? (hres j hj8 n hget hnf hni)

/-- If `router::has6 known (.V6 a)` returns `false` and `from_be_bytes a ≠ 0`,
then `from_be_bytes a` is not in `known.val`. -/
theorem router_has6_false_not_mem {known : Std.Array U128 8#usize} {a : Std.Array U8 16#usize}
    (hrun : router.has6 known (.V6 a) = ok false)
    (hnz : core.num.U128.from_be_bytes a ≠ 0#u128) :
    core.num.U128.from_be_bytes a ∉ known.val := by
  have hloop : ∀ (m : Nat) (i : Usize), 8 - i.val = m → i.val ≤ 8 →
      router.has6_loop known (core.num.U128.from_be_bytes a) i = ok false →
      ∀ j, i.val ≤ j → j < 8 → known.val[j]? ≠ some (core.num.U128.from_be_bytes a) := by
    intro m; induction m with
    | zero => intro i hm hle _ j hj1 hj2; omega
    | succ m ih =>
      intro i hm hle hr j hj1 hj2
      have hlt : i < 8#usize := by scalar_tac
      rw [router.has6_loop.eq_1, ite_eq_left hlt] at hr
      obtain ⟨v, hv, hvv⟩ := Library.ok_of_spec (Std.Array.index_usize_spec known i (by scalar_tac))
      rw [hv, Std.bind_ok] at hr
      by_cases heq : v = core.num.U128.from_be_bytes a
      · rw [ite_eq_left heq] at hr; cases Library.ok_inj hr
      · rw [ite_eq_right heq] at hr
        obtain ⟨i2, hi2, hr⟩ := Library.bind_ok_inv hr
        have hi2v : i2.val = i.val + 1 := by rw [Library.add_val hi2]; rfl
        by_cases hji : j = i.val
        · subst hji
          rw [List.getElem?_eq_getElem (by rw [known.property]; simpa using hj2)]
          intro hsome; exact heq (hvv.trans (Option.some.inj hsome))
        · exact ih i2 (by omega) (by omega) hr j (by omega) hj2
  unfold router.has6 at hrun
  simp only [lift, Std.bind_ok, ite_eq_right hnz] at hrun
  intro hmem
  obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hmem
  have hj8 : j < 8 := by rw [known.property] at hj; simpa using hj
  exact hloop 8 0#usize (by scalar_tac) (by scalar_tac) hrun j (Nat.zero_le _) hj8
    (by rw [List.getElem?_eq_getElem hj, hnj])

theorem places_assigned_source_zero_inv {l : PLink}
    (hinv : PlacesLinkInv l)
    (hnonzero : ∀ j < l.nd.own_len.val, ∀ o, l.nd.own.val[j]? = some o → o.address ≠ 0#u128)
    (hrun : nd.Nd.assigned_source Effect.Places.placesMem l.nd = ok 0#u128) :
    ∀ j < l.nd.own_len.val, ∀ o, l.nd.own.val[j]? = some o →
      o.state = .Assigned → o.anycast = false → False := by
  unfold nd.Nd.assigned_source at hrun
  obtain ⟨owned, howned, hloop_run⟩ := Library.bind_ok_inv hrun
  obtain ⟨owned0, howned0, _⟩ := Top.places_nd_owned_ok l.nd hinv.own_len_le
  obtain rfl := Library.ok_inj (howned.symm.trans howned0)
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hinv.own_len_le howned
  have hloop : ∀ (k : Nat) (at_ : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
      nd.Nd.assigned_source_loop owned at_ = ok 0#u128 →
      ∀ j, at_.val ≤ j → j < owned.length → ∀ o, l.nd.own.val[j]? = some o →
        o.state = .Assigned → o.anycast = false → False := by
    intro k; induction k with
    | zero => intro at_ _ _ _ j hj1 hj2; omega
    | succ k ih =>
      intro at_ hk hle hr j hj1 hj2 o hget hst hany
      have hlt : at_ < Slice.len owned := by scalar_tac
      rw [nd.Nd.assigned_source_loop.eq_1, ite_eq_left hlt] at hr
      obtain ⟨o0, ho0, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨o0', ho0', ho0'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
      obtain rfl := Library.ok_inj (ho0.symm.trans ho0')
      have hget0 : l.nd.own.val[at_.val]? = some o0 := by
        rw [← hoget at_.val (by omega), List.getElem?_eq_getElem (by show at_.val < owned.length; omega), ho0'v]
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      by_cases hcond : (b && decide (¬ o0.anycast = true)) = true
      · rw [ite_eq_left hcond] at hr
        exact hnonzero at_.val (by omega) o0 hget0 (Library.ok_inj hr)
      · rw [ite_eq_right hcond] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
        by_cases hja : j = at_.val
        · subst hja; rw [hget0] at hget; obtain rfl := Option.some.inj hget
          rw [hst] at hb; obtain rfl := Library.ok_inj hb; simp [hany] at hcond
        · exact ih at1 (by omega) (by omega) hr j (by omega) hj2 o hget hst hany
  intro j hj o hget hst hany
  exact hloop owned.length 0#usize (by scalar_tac) (Nat.zero_le _) hloop_run j (Nat.zero_le _) (by omega) o hget hst hany

theorem places_has_tentative_false {l : PLink}
    (hinv : PlacesLinkInv l)
    (hrun : nd.Nd.has_tentative Effect.Places.placesMem l.nd = ok false) :
    ∀ j < l.nd.own_len.val, ∀ o, l.nd.own.val[j]? = some o → o.state ≠ .Tentative := by
  unfold nd.Nd.has_tentative at hrun
  obtain ⟨owned, howned, hloop_run⟩ := Library.bind_ok_inv hrun
  obtain ⟨owned0, howned0, _⟩ := Top.places_nd_owned_ok l.nd hinv.own_len_le
  obtain rfl := Library.ok_inj (howned.symm.trans howned0)
  obtain ⟨holen, hoget⟩ := Top.places_nd_owned_spec hinv.own_len_le howned
  have hloop : ∀ (k : Nat) (at_ : Usize), owned.length - at_.val = k → at_.val ≤ owned.length →
      nd.Nd.has_tentative_loop owned at_ = ok false →
      ∀ j, at_.val ≤ j → j < owned.length → ∀ o, l.nd.own.val[j]? = some o → o.state ≠ .Tentative := by
    intro k; induction k with
    | zero => intro at_ _ _ _ j hj1 hj2; omega
    | succ k ih =>
      intro at_ hk hle hr j hj1 hj2 o hget hst
      have hlt : at_ < Slice.len owned := by scalar_tac
      rw [nd.Nd.has_tentative_loop.eq_1, ite_eq_left hlt] at hr
      obtain ⟨o0, ho0, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨o0', ho0', ho0'v⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owned at_ (by omega))
      obtain rfl := Library.ok_inj (ho0.symm.trans ho0')
      have hget0 : l.nd.own.val[at_.val]? = some o0 := by
        rw [← hoget at_.val (by omega), List.getElem?_eq_getElem (by show at_.val < owned.length; omega), ho0'v]
      obtain ⟨b, hb, hr⟩ := Library.bind_ok_inv hr
      cases b with
      | true => simp only [↓reduceIte] at hr; cases Library.ok_inj hr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
        have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
        by_cases hja : j = at_.val
        · subst hja; rw [hget0] at hget; obtain rfl := Option.some.inj hget
          rw [hst] at hb; cases Library.ok_inj hb
        · exact ih at1 (by omega) (by omega) hr j (by omega) hj2 o hget hst
  intro j hj o hget
  exact hloop owned.length 0#usize (by scalar_tac) (Nat.zero_le _) hloop_run j (Nat.zero_le _) (by omega) o hget

end RouterProofs.Contained.Link
