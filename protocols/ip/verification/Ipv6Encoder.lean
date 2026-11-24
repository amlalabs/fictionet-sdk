import Ipv6EncodeRun
import Ipv6EncodeValid
import Ipv6EncodeFixed
import Ipv6EncodeSpans
import Ipv6EncodeComplete

/-! # `ipv6::encode` meets RFC 8200's encoder contract, for every node

`ipv6_encoder_contract`, for every node `cfg` (`rfc/ip`'s `Ipv6Config`) and
every translated `ipv6::Recognizes` that answers as `cfg` does:

* every packet `ipv6::encode` writes is an encoding (`Ipv6Encodes`, the
  Router Alert RSVP rule `Ipv6RouterAlertRequired` included) of the packet
  with the fixed-header fields, as many extension headers and the octets
  after them that it was given;
* every encoding that fits in memory is a packet `ipv6::encode` writes, for
  some fixed header, headers, data and buffer;
* so the encoder that answers each packet with one of those writes meets
  `Ipv6EncoderContract`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Encoder

open Ipv6EncodeDefs Ipv6EncodeWalk Ipv6EncodeSend Ipv6EncodeRun Ipv6EncodeSound Ipv6EncodeComplete
  Ipv6EncodeSpans

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

theorem entries_length (cfg : Ipv6Config) (base : Nat) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos : Nat), (entries cfg base pos hs).length = hs.length := by
  intro hs
  induction hs with
  | nil => intro pos; rfl
  | cons x rest ih => intro pos; obtain ⟨h, d⟩ := x; simp [entries, ih]

theorem meaning_header (cfg : Ipv6Config) (b : Bytes) (q : Ipv6Packet) (h : ipv6Meaning cfg b = some q) :
    q.header =
      { trafficClass := BitVec.ofNat 8 (v6TrafficClass b)
        flowLabel := BitVec.ofNat 20 (v6FlowLabel b)
        payloadLength := BitVec.ofNat 16 (v6PayloadLength b)
        nextHeader := BitVec.ofNat 8 (v6NextHeader b)
        hopLimit := BitVec.ofNat 8 (v6HopLimit b)
        src := BitVec.ofNat 128 (v6Src b)
        dst := BitVec.ofNat 128 (v6Dst b) } := by
  unfold ipv6Meaning at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; rw [← h]
    · cases h
  · cases h

theorem length_le_chain : ∀ (hs : List (ip.Extension × Bytes)), (∀ x ∈ hs, Shaped x.1 x.2) →
    hs.length ≤ (chainOctets hs).length := by
  intro hs
  induction hs with
  | nil => intro _; simp [chainOctets]
  | cons x rest ih =>
    intro hshape
    obtain ⟨h, d⟩ := x
    have h1 := Ipv6EncodeSound.chainOctets_pos [(h, d)] (fun y hy => hshape y (by
      simp only [List.mem_singleton] at hy; simp [hy])) (by simp)
    have h2 := ih (fun y hy => hshape y (by simp [hy]))
    simp only [chainOctets, List.append_nil] at h1
    simp only [chainOctets, List.length_append, List.length_cons]
    omega

theorem fieldOf_lt (p : Nat) (h : p ≤ 4294967295) : fieldOf p < 65536 := by
  unfold fieldOf; split <;> omega

theorem findJumbo_lt : ∀ (l : Bytes) (pos : Nat) (x : Nat × Nat),
    findJumboPayload pos l = some x → x.2 < 2 ^ 32 := by
  intro l
  refine Ipv6Fragment.bytes_strong_rec (P := fun l => ∀ (pos : Nat) (x : Nat × Nat),
    findJumboPayload pos l = some x → x.2 < 2 ^ 32) (fun l ih => ?_) l
  intro pos x h
  cases l with
  | nil => simp [findJumboPayload.eq_def] at h
  | cons t rest =>
    by_cases h0 : t.toNat = 0
    · rw [Ipv6EncodeFacts.fj_pad1 pos t rest h0] at h
      exact ih rest (by simp) _ _ h
    · cases rest with
      | nil => rw [findJumboPayload.eq_def] at h; simp [h0] at h
      | cons len data =>
        rw [Ipv6EncodeFacts.fj_tlv pos t len data h0] at h
        split_ifs at h
        all_goals first
          | (cases h; done)
          | (simp only [Option.some.injEq] at h; subst h; exact FictionetSpec.Ip.Witness.be32_lt data 0)
          | exact ih (data.drop len.toNat) (by simp only [List.length_drop, List.length_cons]; omega) _ _ h

theorem payload_le (b : Bytes) : v6PacketPayloadLength b ≤ 4294967295 := by
  unfold v6PacketPayloadLength
  split
  · cases hv : v6ValidJumboField b with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      unfold v6ValidJumboField at hv
      obtain ⟨hj, -⟩ := Option.filter_eq_some_iff.mp hv
      unfold v6JumboField at hj
      split at hj
      · have := findJumbo_lt _ _ _ hj; omega
      · cases hj
  · have := FictionetSpec.Ip.Witness.be16_lt b 4; unfold v6PayloadLength; omega

/-- **`ipv6::encode` meets RFC 8200's encoder contract, for every node.** -/
theorem ipv6_encoder_contract {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hopt : ∀ t : U8, inst.option t = ok (cfg.recognizesOption t.val))
    (hup : ∀ n : U8, inst.upper n = ok (cfg.recognizesUpper n.val))
    (hlen : ∀ n : U8, ∃ v : U64, inst.upper_length n = ok v ∧
      v.val = min (cfg.upperHeaderLen n.val) (2 ^ 64 - 1)) :
    (∀ (out : Slice U8) (header : ipv6.Outgoing) (headers : Slice ip.Extension) (backing body : Slice U8),
      ipv6.encode inst out header headers backing body ⦃ r => ∀ n, r.1 = some n →
        ∃ q, Ipv6Encodes cfg q (wire (r.2.val.take n.val)) ∧
          q.header.trafficClass.toNat = header.traffic_class.val ∧
          q.header.flowLabel.toNat = header.flow_label.val ∧
          q.header.nextHeader.toNat = header.next_header.val ∧
          q.header.hopLimit.toNat = header.hop_limit.val ∧
          q.header.src.toNat = header.source.val ∧
          q.header.dst.toNat = header.destination.val ∧
          q.exts.length = headers.length ∧ q.body = (wire body.val) ⦄) ∧
    (∀ (p : Ipv6Packet) (b : Bytes), Ipv6Encodes cfg p b → b.length ≤ Usize.max →
      ∃ (out : Slice U8) (header : ipv6.Outgoing) (headers : Slice ip.Extension) (backing body : Slice U8),
        ipv6.encode inst out header headers backing body ⦃ r => ∃ n, r.1 = some n ∧
          (wire (r.2.val.take n.val)) = b ⦄) ∧
    (∃ enc : Ipv6Packet → Option Bytes, Ipv6EncoderContract cfg enc ∧
      ∀ p b, enc p = some b → b.length ≤ Usize.max →
        ∃ (out : Slice U8) (header : ipv6.Outgoing) (headers : Slice ip.Extension) (backing body : Slice U8),
          ipv6.encode inst out header headers backing body ⦃ r => ∃ n, r.1 = some n ∧
            (wire (r.2.val.take n.val)) = b ⦄) := by
  have hrep : Represents inst cfg := ⟨hopt, hup, hlen⟩
  -- what `ipv6::valid` decides, as `encode_spec` asks it
  have hval : ∀ (out : Slice U8) (header : ipv6.Outgoing) (headers : Slice ip.Extension)
      (backing body : Slice U8) (s2 : Slice U8) (c : Usize) (sz : ipv6.Sizes),
      (∀ h ∈ headers.val, HeaderFits h (wire backing.val)) →
      (wire s2.val) = (wire (fixedU8 header sz.field.val)) ++
        chainOctets (pairs headers.val (wire backing.val)) ++ (wire body.val) →
      c.val = (chainOctets (pairs headers.val (wire backing.val))).length →
      sz.payload.val = (chainOctets (pairs headers.val (wire backing.val))).length + body.length →
      sz.field.val = fieldOf sz.payload.val →
      ipv6.valid inst s2 header.next_header headers c sz ⦃ v => (v = true ↔
        Sendable cfg (fieldOf ((chainOctets (pairs headers.val (wire backing.val))).length + body.length))
          ((chainOctets (pairs headers.val (wire backing.val))).length + body.length)
          header.next_header.val (pairs headers.val (wire backing.val)) (wire body.val)) ⦄ := by
    intro out header headers backing body s2 c sz hfits hlay hc hpay hfield
    have hshape : ∀ x ∈ pairs headers.val (wire backing.val), Shaped x.1 x.2 := by
      intro x hx
      simp only [pairs, List.mem_map] at hx
      obtain ⟨h, hh, rfl⟩ := hx
      exact (hfits h hh).2.2
    have hwb : (wire body.val).length = body.length := by simp [Slice.length]
    apply WP.spec_mono (Ipv6EncodeValid.valid_spec inst cfg hrep s2 header.next_header headers
      (pairs headers.val (wire backing.val)) (wire (fixedU8 header sz.field.val)) (wire body.val) c sz
      (by simp only [pairs, List.map_map]; exact List.map_id'' (fun _ => rfl) _) hlay (by simp [fixedU8_length]) hc (by rw [hpay, hwb]) hshape)
    intro v hv
    rw [hfield, hpay] at hv
    exact hv
  have hmax : 4294967295 ≤ Usize.max := by scalar_tac
  have shape_of_fits : ∀ (headers : List ip.Extension) (bk : Bytes),
      (∀ h ∈ headers, HeaderFits h bk) → ∀ x ∈ pairs headers bk, Shaped x.1 x.2 := by
    intro headers bk hfits x hx
    simp only [pairs, List.mem_map] at hx
    obtain ⟨h, hh, rfl⟩ := hx
    exact (hfits h hh).2.2
  -- every packet the encoder writes is an encoding
  have hS : ∀ (out : Slice U8) (header : ipv6.Outgoing) (headers : Slice ip.Extension)
      (backing body : Slice U8),
      ipv6.encode inst out header headers backing body ⦃ r => ∀ n, r.1 = some n →
        ∃ q, Ipv6Encodes cfg q (wire (r.2.val.take n.val)) ∧
          q.header.trafficClass.toNat = header.traffic_class.val ∧
          q.header.flowLabel.toNat = header.flow_label.val ∧
          q.header.nextHeader.toNat = header.next_header.val ∧
          q.header.hopLimit.toNat = header.hop_limit.val ∧
          q.header.src.toNat = header.source.val ∧
          q.header.dst.toNat = header.destination.val ∧
          q.exts.length = headers.length ∧ q.body = (wire body.val) ⦄ := by
    intro out header headers backing body
    apply WP.spec_mono (encode_spec inst out header headers backing body _ (hval out header headers backing body))
    intro r ⟨hpre_of, hcond⟩ n hn
    have hsome : r.1.isSome = true := by rw [hn]; rfl
    have hpre := hpre_of hsome
    obtain ⟨v, hPv, hiff, hnval, hbytes⟩ := hcond hpre
    have hsend := hPv.mp (hiff.mp hsome)
    obtain ⟨-, hfl, hlink, hfits, hsmall, -⟩ := hpre
    have hshape := shape_of_fits headers.val (wire backing.val) hfits
    have hwb : (wire body.val).length = body.length := by simp [Slice.length]
    rw [← hnval n hn] at hbytes
    obtain ⟨fv, ftc, ffl, fpl, fnh, fhl, fsrc, fdst⟩ := Ipv6EncodeFixed.fixed_fields header
      (fieldOf ((chainOctets (pairs headers.val (wire backing.val))).length + body.length))
      (chainOctets (pairs headers.val (wire backing.val)) ++ (wire body.val)) hfl (fieldOf_lt _ hsmall)
    rw [← List.append_assoc, ← hbytes] at fv ftc ffl fpl fnh fhl fsrc fdst
    have hblen : (wire (r.2.val.take n.val)).length =
        40 + ((chainOctets (pairs headers.val (wire backing.val))).length + (wire body.val).length) := by
      rw [hbytes]; simp [fixedU8_length, Slice.length]
    have hbdrop : (wire (r.2.val.take n.val)).drop 40 =
        chainOctets (pairs headers.val (wire backing.val)) ++ (wire body.val) := by
      rw [hbytes, List.append_assoc]
      exact List.drop_left' (by simp [fixedU8_length])
    obtain ⟨q, hq, hexts, hbody, henc⟩ := encodes_of_sendable cfg (wire (r.2.val.take n.val))
      _ header.next_header.val (pairs headers.val (wire backing.val)) (wire body.val) rfl hblen hbdrop
      fv (by rw [fpl, hwb]; rfl) fnh hlink hshape (by rw [hwb]; exact hsend)
    have hh := meaning_header cfg _ q hq
    have htc := header.traffic_class.hBounds
    have hhl := header.hop_limit.hBounds
    have hnh8 := header.next_header.hBounds
    have hsrcb := header.source.hBounds
    have hdstb := header.destination.hBounds
    refine ⟨q, henc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbody⟩
    · rw [hh]; simp only [BitVec.toNat_ofNat]; rw [ftc]; exact Nat.mod_eq_of_lt (by scalar_tac)
    · rw [hh]; simp only [BitVec.toNat_ofNat]; rw [ffl]; exact Nat.mod_eq_of_lt hfl
    · rw [hh]; simp only [BitVec.toNat_ofNat]; rw [fnh]; exact Nat.mod_eq_of_lt (by scalar_tac)
    · rw [hh]; simp only [BitVec.toNat_ofNat]; rw [fhl]; exact Nat.mod_eq_of_lt (by scalar_tac)
    · rw [hh]; simp only [BitVec.toNat_ofNat]; rw [fsrc]; exact Nat.mod_eq_of_lt (by scalar_tac)
    · rw [hh]; simp only [BitVec.toNat_ofNat]; rw [fdst]; exact Nat.mod_eq_of_lt (by scalar_tac)
    · rw [hexts, entries_length]; simp [pairs, Slice.length]
  -- every encoding is a packet the encoder writes
  have hC : ∀ (p : Ipv6Packet) (b : Bytes), Ipv6Encodes cfg p b → b.length ≤ Usize.max →
      ∃ (out : Slice U8) (header : ipv6.Outgoing) (headers : Slice ip.Extension) (backing body : Slice U8),
        ipv6.encode inst out header headers backing body ⦃ r => ∃ n, r.1 = some n ∧
          (wire (r.2.val.take n.val)) = b ⦄ := by
    intro p b henc hbs
    have hlenb := henc.2.1
    obtain ⟨hs, body, hlen, hdrop, hver, hfield, hlink, hshape, hsend⟩ := sendable_of_encodes cfg p b henc
    have hpl := payload_le b
    obtain ⟨header, hfl, hnh, hfix⟩ := Ipv6EncodeFixed.fixed_of_bytes b (by omega) hver
    obtain ⟨headers, backing, herase, hfits, hbl⟩ := headers_of_chain hs hshape (by omega)
    have hhl : headers.length = hs.length := by
      have := congrArg List.length herase
      simpa [eraseAll, pairs] using this
    have hhsl : hs.length ≤ (chainOctets hs).length := length_le_chain hs hshape
    refine ⟨Slice.from (List.replicate b.length 0#u8) (by simp; omega), header,
      Slice.from headers (by omega), Slice.from backing (by omega),
      Slice.from (toWire body) (by simp [toWire]; omega), ?_⟩
    have hwbody : (wire (Slice.from (toWire body) (by simp [toWire]; omega) : Slice U8).val) = body := by
      simp [Slice.from_val, toWire, Function.comp_def]
    have hpairs : eraseAll (pairs (Slice.from headers (by omega) : Slice ip.Extension).val
        (wire (Slice.from backing (by omega) : Slice U8).val)) = eraseAll hs := by
      simpa using herase
    have hch : chainOctets (pairs (Slice.from headers (by omega) : Slice ip.Extension).val
        (wire (Slice.from backing (by omega) : Slice U8).val)) = chainOctets hs := by
      rw [← chainOctets_erase, hpairs, chainOctets_erase]
    have hbodyl : (Slice.from (toWire body) (by simp [toWire]; omega) : Slice U8).length = body.length := by
      simp [Slice.length, toWire]
    apply WP.spec_mono (encode_spec inst (Slice.from (List.replicate b.length 0#u8) (by simp; omega)) header
      (Slice.from headers (by omega)) (Slice.from backing (by omega))
      (Slice.from (toWire body) (by simp [toWire]; omega)) _
      (hval (Slice.from (List.replicate b.length 0#u8) (by simp; omega)) header
        (Slice.from headers (by omega)) (Slice.from backing (by omega))
        (Slice.from (toWire body) (by simp [toWire]; omega))))
    intro r hr
    obtain ⟨-, hcond⟩ := hr
    have hpre : EncodePre (Slice.from (List.replicate b.length 0#u8) (by simp; omega)) header
        (Slice.from headers (by omega)) (Slice.from backing (by omega))
        (Slice.from (toWire body) (by simp [toWire]; omega)) := by
      refine ⟨by simp [Slice.length]; omega, hfl, ?_, ?_, ?_, ?_⟩
      · rw [hnh, ← linked_erase, hpairs, linked_erase]; exact hlink
      · simpa using hfits
      · rw [hch, hbodyl]; omega
      · rw [hch, hbodyl]; simp [Slice.length]; omega
    obtain ⟨v, hPv, hiff, hnval, hbytes⟩ := hcond hpre
    have hv := hPv.mpr (by
      rw [hch, hbodyl, hwbody, ← sendable_erase, hpairs, sendable_erase]
      show Sendable cfg (if 65535 < (chainOctets hs).length + body.length then 0
        else (chainOctets hs).length + body.length) _ header.next_header.val hs body
      rw [hnh]; exact hsend)
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hiff.mpr hv)
    refine ⟨n, hn, ?_⟩
    rw [hnval n hn, hbytes, hch, hwbody, hbodyl]
    have hf : fieldOf ((chainOctets hs).length + body.length) = v6PayloadLength b := by
      rw [hfield]; rfl
    rw [hf, hfix, List.append_assoc, ← hdrop]
    exact List.take_append_drop 40 b
  refine ⟨hS, hC, ?_⟩
  classical
  refine ⟨fun p => if h : ∃ b, Ipv6Encodes cfg p b then some (Classical.choose h) else none,
    ⟨fun p b hb => ?_, fun p hp => ?_⟩, fun p b hb hsmall => ?_⟩
  · simp only at hb
    split at hb
    · rename_i h
      simp only [Option.some.injEq] at hb
      subst hb
      exact Classical.choose_spec h
    · cases hb
  · simp only
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact ⟨_, rfl⟩
  · simp only at hb
    split at hb
    · rename_i h
      simp only [Option.some.injEq] at hb
      subst hb
      exact hC p _ (Classical.choose_spec h) hsmall
    · cases hb

#print axioms ipv6_encoder_contract

end Ipv6Encoder
