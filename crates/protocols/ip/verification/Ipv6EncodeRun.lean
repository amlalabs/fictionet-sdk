import Ipv6EncodeWrite
import Ipv6EncodeWalk
import Ipv6Walk.Constants

/-! # What `ipv6::encode` writes before it decides

`encode_spec`: `ipv6::encode` writes the fixed header, the chain
`chainOctets` of its headers and their data, and the octets after them; it
answers with the packet's length exactly when its own checks pass
(`EncodePre`: room, a Flow Label of twenty bits, headers named in turn, each
with a layout, a payload a Jumbo Payload Length can say) and `ipv6::valid`
says yes for the packet written. What `ipv6::valid` decides is a hypothesis
here, `hvalid`, so that this file stays about the writes. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs Ipv6EncodeBytes
open Ipv6EncodeWalk (if_t if_f)

set_option autoImplicit false

namespace Ipv6EncodeRun

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The fixed header `ipv6::put_fixed` writes for `header` with Payload
Length `field`. -/
def fixedU8 (header : ipv6.Outgoing) (field : Nat) : List U8 :=
  Wire.beBytes 4 (1610612736 + header.traffic_class.val * 2 ^ 20 + header.flow_label.val) ++
    Wire.beBytes 2 field ++ [header.next_header, header.hop_limit] ++
    Wire.beBytes 16 header.source.val ++ Wire.beBytes 16 header.destination.val

/-- The Payload Length field of a packet whose payload is `payload` octets. -/
def fieldOf (payload : Nat) : Nat := if 65535 < payload then 0 else payload

/-- `ipv6::encode`'s own checks, before the packet is written. -/
def EncodePre (out : Slice U8) (header : ipv6.Outgoing) (headers : Slice ip.Extension)
    (backing body : Slice U8) : Prop :=
  40 ≤ out.length ∧ header.flow_label.val < 2 ^ 20 ∧
  Linked header.next_header.val (pairs headers.val (wire backing.val)) ∧
  (∀ h ∈ headers.val, HeaderFits h (wire backing.val)) ∧
  (chainOctets (pairs headers.val (wire backing.val))).length + body.length ≤ 4294967295 ∧
  40 + (chainOctets (pairs headers.val (wire backing.val))).length + body.length ≤ out.length

theorem fixedU8_length (header : ipv6.Outgoing) (field : Nat) : (fixedU8 header field).length = 40 := by
  simp [fixedU8, Wire.length_beBytes]

theorem encode_spec {R : Type} (inst : ipv6.Recognizes R) (out : Slice U8) (header : ipv6.Outgoing)
    (headers : Slice ip.Extension) (backing body : Slice U8) (P : Bool → Prop)
    (hvalid : ∀ (s2 : Slice U8) (c : Usize) (sz : ipv6.Sizes),
      (∀ h ∈ headers.val, HeaderFits h (wire backing.val)) →
      (wire s2.val) = (wire (fixedU8 header sz.field.val)) ++
        chainOctets (pairs headers.val (wire backing.val)) ++ (wire body.val) →
      c.val = (chainOctets (pairs headers.val (wire backing.val))).length →
      sz.payload.val = (chainOctets (pairs headers.val (wire backing.val))).length + body.length →
      sz.field.val = fieldOf sz.payload.val →
      ipv6.valid inst s2 header.next_header headers c sz ⦃ P ⦄) :
    ipv6.encode inst out header headers backing body ⦃ r =>
      (r.1.isSome = true → EncodePre out header headers backing body) ∧
      (EncodePre out header headers backing body → ∃ v, P v ∧ (r.1.isSome = true ↔ v = true) ∧
        (∀ n, r.1 = some n →
          n.val = 40 + (chainOctets (pairs headers.val (wire backing.val))).length + body.length) ∧
        (wire (r.2.val.take
          (40 + (chainOctets (pairs headers.val (wire backing.val))).length + body.length))) =
          (wire (fixedU8 header (fieldOf
            ((chainOctets (pairs headers.val (wire backing.val))).length + body.length)))) ++
          chainOctets (pairs headers.val (wire backing.val)) ++ (wire body.val)) ⦄ := by
  have hH : ipv6.HEADER = 40#usize := ProtoIp.ipv6_HEADER_eq
  have hP : ipv6.PACKET_PAYLOAD_MAX = 4294967295#usize := ProtoIp.ipv6_PACKET_PAYLOAD_MAX_eq
  have hM : ipv6.PAYLOAD_MAX = 65535#usize := ProtoIp.ipv6_PAYLOAD_MAX_eq
  have hbl : body.length = body.val.length := rfl
  unfold ipv6.encode
  rw [hH]
  -- room for the fixed header
  by_cases h40 : Slice.len out < 40#usize
  · rw [if_t h40, WP.spec_ok]
    refine ⟨fun h => by simp at h, fun hpre => absurd hpre.1 (by scalar_tac)⟩
  rw [if_f h40]
  by_cases hfl : header.flow_label > 1048575#u32
  · rw [if_t hfl, WP.spec_ok]
    refine ⟨fun h => by simp at h, fun hpre => absurd hpre.2.1 (by scalar_tac)⟩
  rw [if_f hfl]
  apply WP.spec_bind (Ipv6EncodeWrite.linked_spec header.next_header headers (wire backing.val))
  intro lk hlk
  by_cases hl : lk = true
  · rw [if_t hl]
    have hlinked := hlk.mp hl
    apply WP.spec_bind (Ipv6EncodeWrite.chain_size_spec headers backing)
    intro o ⟨hsome, hnone⟩
    cases o with
    | none =>
      simp only [WP.spec_ok]
      refine ⟨fun h => by simp at h, fun hpre => ?_⟩
      rcases hnone rfl with h | h
      · exact absurd hpre.2.2.2.1 h
      · have := hpre.2.2.2.2.1; omega
    | some chain =>
      obtain ⟨hfits, hcv, hcmax⟩ := hsome chain rfl
      simp only
      step as ⟨i3, hi3⟩
      by_cases hbig : Slice.len body > i3
      · rw [if_t hbig, WP.spec_ok]
        refine ⟨fun h => by simp at h, fun hpre => ?_⟩
        have := hpre.2.2.2.2.1
        have : (Slice.len body).val > i3.val := hbig
        simp only [Slice.len_val] at this
        rw [hi3, hP] at this
        simp at this
        omega
      rw [if_f hbig]
      have hbv : body.length ≤ 4294967295 - chain.val := by
        have : ¬ (Slice.len body).val > i3.val := hbig
        simp only [Slice.len_val] at this
        rw [hi3, hP] at this
        simp at this
        omega
      step as ⟨payload, hpay⟩
      step as ⟨i6, hi6⟩
      by_cases hroom : payload > i6
      · rw [if_t hroom, WP.spec_ok]
        refine ⟨fun h => by simp at h, fun hpre => ?_⟩
        have := hpre.2.2.2.2.2
        have : payload.val > i6.val := hroom
        scalar_tac
      rw [if_f hroom]
      have hroom' : 40 + chain.val + body.length ≤ out.length := by
        have : ¬ payload.val > i6.val := hroom
        scalar_tac
      have hpre : EncodePre out header headers backing body :=
        ⟨by scalar_tac, by scalar_tac, hlinked, hfits, by rw [← hcv]; omega, by rw [← hcv]; omega⟩
      step as ⟨fin, hfin⟩
      -- the Payload Length field
      have hfield : ∃ field : U16, (if payload > 65535#usize then ok 0#u16 else
            ok (UScalar.cast .U16 payload) : Result U16) = ok field ∧
          field.val = fieldOf payload.val := by
        by_cases hbig2 : payload > 65535#usize
        · refine ⟨0#u16, by rw [if_t hbig2], ?_⟩
          have : 65535 < payload.val := hbig2
          simp [fieldOf, this]
        · refine ⟨UScalar.cast .U16 payload, by rw [if_f hbig2], ?_⟩
          have : ¬ 65535 < payload.val := hbig2
          rw [UScalar.cast_val_eq]
          simp only [fieldOf, this, ↓reduceIte]
          simp; omega
      obtain ⟨field, hfe, hfv⟩ := hfield
      rw [hM, hfe, bind_ok]
      have hfl' : header.flow_label.val < 2 ^ 20 := by scalar_tac
      apply WP.spec_bind (Ipv6Write.put_fixed_spec out header field (by scalar_tac) hfl')
      intro out1 ⟨hl1, hv1⟩
      apply WP.spec_bind (Ipv6EncodeWrite.put_chain_spec out1 headers backing hfits
        (by rw [hl1, ← hcv]; omega))
      intro out2 ⟨hl2, hv2⟩
      step as ⟨i7, hi7⟩
      have hIM := core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        ({ start := i7, «end» := fin } : core.ops.range.Range Usize) out2
        (by scalar_tac) (by scalar_tac)
      apply WP.spec_bind hIM
      rintro ⟨s, back⟩ ⟨hs1, hsl1, hback⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s body
        (by simp only [hsl1]; scalar_tac) as ⟨s1, hs1v⟩
      have hIdx := core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := fin } : core.ops.range.RangeTo Usize) (back s1) (by
          show fin.val ≤ (back s1).val.length
          rw [hback, hs1v, Slice.setSlice!_val]
          simp [List.length_setSlice!]
          scalar_tac)
      apply WP.spec_bind hIdx
      intro s2 hs2
      -- the octets written
      have hpv : payload.val = chain.val + body.length := by scalar_tac
      have hfinv : fin.val = 40 + chain.val + body.length := by scalar_tac
      have hi7v : i7.val = 40 + chain.val := by scalar_tac
      have hlen2 : out2.val.length = out.length := by rw [← slen, hl2, hl1]
      have hb1 : (back s1).val = Ipv4Write.wr out2.val i7.val body.val := by
        rw [hback, hs1v, Slice.setSlice!_val, Ipv4Write.setSlice_wr _ _ _ (by
          rw [hlen2, hi7v]; rw [← hbl]; omega)]
      have hv1' : out1.val = fixedU8 header field.val ++ out.val.drop 40 := by
        rw [hv1]; simp [fixedU8, List.append_assoc]
      have hfixw : (wire out1.val).take 40 = (wire (fixedU8 header field.val)) := by
        rw [hv1', List.map_append, List.take_append_of_le_length (by simp [fixedU8_length])]
        rw [List.take_of_length_le (by simp [fixedU8_length])]
      have hwb : (wire body.val).length = body.length := by simp
      have hwo2 : (wire out2.val) = (wire (fixedU8 header field.val)) ++
          chainOctets (pairs headers.val (wire backing.val)) ++
          (wire out1.val).drop (40 + (chainOctets (pairs headers.val (wire backing.val))).length) := by
        rw [hv2, hfixw]
      have htake2 : (wire out2.val).take i7.val = (wire (fixedU8 header field.val)) ++
          chainOctets (pairs headers.val (wire backing.val)) := by
        rw [hwo2]
        exact List.take_left' (by
          simp only [List.length_append, List.length_map, fixedU8_length]; rw [hi7v, hcv])
      have hout3 : (wire (back s1).val).take fin.val =
          (wire (fixedU8 header field.val)) ++ chainOctets (pairs headers.val (wire backing.val)) ++
            (wire body.val) := by
        rw [hb1, wire_wr, show fin.val = i7.val + (wire body.val).length by rw [hwb]; omega]
        unfold ovw
        rw [htake2]
        exact List.take_left' (by
          simp only [List.length_append, List.length_map, fixedU8_length]; rw [hi7v, hcv])
      have hs2w : (wire s2.val) = (wire (fixedU8 header field.val)) ++
          chainOctets (pairs headers.val (wire backing.val)) ++ (wire body.val) := by
        rw [hs2.1, ← hout3]
        simp [List.slice, List.map_take]
      have hsz : ({ field, payload } : ipv6.Sizes).payload.val =
          (chainOctets (pairs headers.val (wire backing.val))).length + body.length := by
        simp only; rw [hpv, hcv]
      apply WP.spec_bind (hvalid s2 chain { field, payload } hfits hs2w hcv hsz (by simp only; rw [hfv]))
      intro v hPv
      have hconc : ∀ x : Option Usize, (x.isSome = true ↔ v = true) → (∀ n, x = some n → n = fin) →
          (x.isSome = true → EncodePre out header headers backing body) ∧
          (EncodePre out header headers backing body → ∃ v, P v ∧ (x.isSome = true ↔ v = true) ∧
            (∀ n, x = some n →
              n.val = 40 + (chainOctets (pairs headers.val (wire backing.val))).length + body.length) ∧
            (wire ((back s1).val.take
              (40 + (chainOctets (pairs headers.val (wire backing.val))).length + body.length))) =
              (wire (fixedU8 header (fieldOf
                ((chainOctets (pairs headers.val (wire backing.val))).length + body.length)))) ++
              chainOctets (pairs headers.val (wire backing.val)) ++ (wire body.val)) := by
        intro x hx hn
        refine ⟨fun _ => hpre, fun _ => ⟨v, hPv, hx, fun n e => by rw [hn n e, hfinv, hcv], ?_⟩⟩
        rw [List.map_take, show 40 + (chainOctets (pairs headers.val (wire backing.val))).length +
          body.length = fin.val by rw [hfinv, hcv], hout3, hfv, hpv, hcv]
      cases v with
      | true =>
        rw [if_t rfl, WP.spec_ok]
        exact hconc (some fin) (by simp) (fun n e => by simpa using e.symm)
      | false =>
        rw [if_f (by simp), WP.spec_ok]
        exact hconc none (by simp) (fun n e => by simp at e)
  · rw [if_f hl, WP.spec_ok]
    refine ⟨fun h => by simp at h, fun hpre => absurd (hlk.mpr hpre.2.2.1) (by simp [hl])⟩

end Ipv6EncodeRun
