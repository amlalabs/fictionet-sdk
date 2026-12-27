import LinkEthRead
import Library
import LinkWire
import LinkEthFacts

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link Wire LinkPz

namespace LinkEthDecode

def mac (a : Array U8 6#usize) : Link.Eth.Mac :=
  Vector.ofFn fun i => Link.ofWire (a.val.getD i.val 0#u8)

def tci (v : U16) : Link.Eth.Tci :=
  Link.Eth.tciOf (v.val / 256) (v.val % 256)

def err : ethernet.Error → Link.Eth.Error
  | .TooShort => .tooShort
  | .TooLong => .tooLong
  | .UndefinedLengthType => .undefinedLengthType
  | .LengthMismatch => .lengthMismatch
  | .ReservedVid => .reservedVid

def span (b : Bytes) (s : parse.Span) : Link.Bytes :=
  ((b.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire

def payloadOf (b : Bytes) : ethernet.Payload → Link.Eth.Payload
  | .Typed n s => .typed n.val (span b s)
  | .Llc s => .llc (span b s)

def resultPayload (b : Bytes) : core.result.Result ethernet.Payload ethernet.Error →
    Except Link.Eth.Error Link.Eth.Payload
  | .Ok p => .ok (payloadOf b p)
  | .Err e => .error (err e)

def frameOf (b : Bytes) (f : ethernet.Frame) : Link.Eth.Frame :=
  ⟨mac f.destination, mac f.source, f.tag.map tci, payloadOf b f.payload⟩

def resultOf (b : Bytes) : core.result.Result ethernet.Frame ethernet.Error →
    Except Link.Eth.Error Link.Eth.Frame
  | .Ok f => .ok (frameOf b f)
  | .Err e => .error (err e)

theorem tci_vid (v : U16) : (tci v).vid.val = v.val % 4096 := by
  simp [tci, Link.Eth.tciOf]
  omega

theorem reserved_vid (v : U16) : v &&& 4095#u16 = 4095#u16 ↔
    (tci v).vid.val = Link.Eth.reservedVid := by
  rw [tci_vid, UScalar.eq_equiv, UScalar.val_and]
  change v.val &&& (2^12 - 1) = 4095 ↔ v.val % 4096 = 4095
  rw [Nat.and_two_pow_sub_one_eq_mod]

/-- Whether a frame with the tag `tag` belongs to a VLAN: number 0 says that
the tag holds only a priority (IEEE 802.1Q table 9-2). -/
def onVlan : Option U16 → Bool
  | none => false
  | some control => control &&& 4095#u16 != 0#u16

theorem noVlan_iff {dst src : Link.Eth.Mac} {tag : Option U16} {payload : Link.Eth.Payload} :
    Link.Eth.Frame.NoVlan ⟨dst, src, tag.map tci, payload⟩ ↔ onVlan tag = false := by
  cases tag with
  | none => simp [Link.Eth.Frame.NoVlan, onVlan]
  | some control =>
    have number : (tci control).vid = 0 ↔ control &&& 4095#u16 = 0#u16 := by
      rw [Fin.ext_iff, tci_vid, UScalar.eq_equiv, UScalar.val_and]
      change control.val % 4096 = 0 ↔ control.val &&& (2^12 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
    simpa [Link.Eth.Frame.NoVlan, onVlan] using number

theorem header_meaning (l : Bytes) :
    mac (LinkEthRead.headerValue l).destination = Link.Eth.macAt (l.map Link.ofWire) 0 ∧
    mac (LinkEthRead.headerValue l).source = Link.Eth.macAt (l.map Link.ofWire) 6 ∧
    (num16 (LinkEthRead.headerValue l).length_type).val = Link.be16At (l.map Link.ofWire) 12 := by
  refine ⟨?_, ?_, be16_at l 12⟩
  · apply Vector.ext
    intro i hi
    simp only [mac, LinkEthRead.headerValue, Link.Eth.macAt, Vector.getElem_ofFn, Std.Array.make]
    interval_cases i <;> simp [ofWire_getD]
  · apply Vector.ext
    intro i hi
    simp only [mac, LinkEthRead.headerValue, Link.Eth.macAt, Vector.getElem_ofFn, Std.Array.make]
    interval_cases i <;> simp [ofWire_getD]

theorem payload_spec (b : Bytes) (lt : U16) (tagged : Bool) (n : Usize) (hn : n.val = b.length) :
    ∃ out, ethernet.payload lt tagged n = ok out ∧ resultPayload b out =
      if b.length < 60 then .error .tooShort else
      let h := if tagged then 18 else 14
      let d := (b.drop h).map Link.ofWire
      if lt.val ≤ 1500 then
        if lt.val > d.length then .error .lengthMismatch
        else if lt.val < d.length ∧ ¬ Link.Eth.padAllowed h lt.val b.length then .error .lengthMismatch
        else .ok (.llc (d.take lt.val))
      else if lt.val < 1536 then .error .undefinedLengthType
      else .ok (.typed lt.val d) := by
  by_cases hs : b.length < 60
  · refine ⟨.Err .TooShort, ?_, ?_⟩
    · simp [ethernet.payload, show n < 60#usize from by scalar_tac]
    · simp [resultPayload, err, hs]
  · let first : Usize := if tagged then 18#usize else 14#usize
    have hfirst : (if tagged then ok 18#usize else ok 14#usize) = ok first := by
      cases tagged <;> rfl
    have hf : (if tagged then 18 else 14) = first.val := by cases tagged <;> rfl
    have hbound : first.val ≤ 18 := by cases tagged <;> simp [first]
    have htag : tagged = true ↔ first.val = 18 := by cases tagged <;> simp [first]
    have hns : ¬ n < 60#usize := by scalar_tac
    rw [hf]
    simp only [ethernet.payload, hns, ↓reduceIte, hfirst, bind_ok]
    by_cases hl : lt.val ≤ 1500
    · have hl' : lt ≤ 1500#u16 := hl
      have hc : (UScalar.cast .Usize lt).val = lt.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .Usize lt (by have := lt.hmax; scalar_tac)
      obtain ⟨fin, hfin, hfinv⟩ := Library.ok_of_spec
        (Usize.add_spec (x := first) (y := UScalar.cast .Usize lt) (by rw [hc]; scalar_tac))
      rw [hc] at hfinv
      simp only [hl', ↓reduceIte, lift, bind_ok, hfin]
      by_cases hb : n < fin
      · refine ⟨.Err .LengthMismatch, by simp [hb], ?_⟩
        have hb' : b.length < first.val + lt.val := by scalar_tac
        simp only [resultPayload, err, hs, hl, ↓reduceIte, List.length_map, List.length_drop]
        rw [ite_eq_left (by omega)]
      · simp only [hb, ↓reduceIte]
        by_cases he : fin < n
        · simp only [he, ↓reduceIte]
          split <;> rename_i hp
          · refine ⟨.Ok (.Llc ⟨first, fin⟩), rfl, ?_⟩
            have he' : first.val + lt.val < b.length := by scalar_tac
            have hpad : Link.Eth.padAllowed first.val lt.val b.length := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, htag] at hp
              unfold Link.Eth.padAllowed Link.Eth.minFrameNoFcs
              scalar_tac
            simp [resultPayload, payloadOf, span, hfinv,
              show ¬lt.val > b.length - first.val by omega, hpad, List.map_take]
          · refine ⟨.Err .LengthMismatch, rfl, ?_⟩
            have he' : first.val + lt.val < b.length := by scalar_tac
            have hpad : ¬ Link.Eth.padAllowed first.val lt.val b.length := by
              simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, htag] at hp
              unfold Link.Eth.padAllowed Link.Eth.minFrameNoFcs
              scalar_tac
            simp [resultPayload, err, show ¬lt.val > b.length - first.val by omega,
              show lt.val < b.length - first.val by omega, hpad]
        · refine ⟨.Ok (.Llc ⟨first, fin⟩), by simp [he], ?_⟩
          have he' : first.val + lt.val = b.length := by scalar_tac
          simp [resultPayload, payloadOf, span, hs, hl, hfinv,
            show b.length - first.val = lt.val by omega, List.map_take]
    · have hl' : ¬ lt ≤ 1500#u16 := hl
      by_cases ht : lt.val < 1536
      · exact ⟨.Err .UndefinedLengthType, by simp [hl', show lt < 1536#u16 from ht],
          by simp [resultPayload, err, hs, hl, ht]⟩
      · refine ⟨.Ok (.Typed lt ⟨first, n⟩), by simp [hl', show ¬ lt < 1536#u16 from ht], ?_⟩
        simp only [resultPayload, payloadOf, span, hs, hl, ht, ↓reduceIte, hn]
        rw [← List.length_drop (i := first.val) (l := b), List.take_length]

theorem tag_meaning (l : Bytes) :
    tci (num16 (LinkEthTag.tagValue (l.drop 14)).control) =
      Link.Eth.tciOf (Link.byteAt (l.map Link.ofWire) 14) (Link.byteAt (l.map Link.ofWire) 15) ∧
    (num16 (LinkEthTag.tagValue (l.drop 14)).length_type).val = Link.be16At (l.map Link.ofWire) 16 := by
  have hv : (num16 (LinkEthTag.tagValue (l.drop 14)).control).val =
      Link.be16At (l.map Link.ofWire) 14 := by
    simpa only [LinkEthTag.tagValue, drop_getElem!] using be16_at l 14
  constructor
  · simp only [tci, hv, Link.be16At, Nat.reduceAdd]
    have hb : Link.byteAt (l.map Link.ofWire) 15 < 256 := by
      rw [LinkWire.byteAt_map]
      exact val_lt _
    congr 1 <;> omega
  · simpa only [LinkEthTag.tagValue, drop_getElem!] using be16_at l 16

/-- `decode_up_to sl longest`, on every input slice: a frame of at least
60 octets and more than `longest` is refused as too long; every other
frame gets what the spec's decoder at the envelope capacity gives with the
maximum-size check off (IEEE 802.3 clause 4.2.4.2.1), including every
malformed input. -/
theorem decode_up_to_refines (sl : Slice U8) (longest : Usize) :
    ∃ out, ethernet.decode_up_to sl longest = ok out ∧ resultOf sl.val out =
      if 60 ≤ sl.val.length ∧ longest.val < sl.val.length then .error .tooLong
      else Link.Eth.decodeFor .envelope false (sl.val.map Link.ofWire) := by
  by_cases hs : sl.val.length < 60
  · refine ⟨.Err .TooShort, ?_, ?_⟩
    · simp [ethernet.decode_up_to, show Slice.len sl < 60#usize from hs]
    · rw [ite_eq_right (by omega)]
      simp [resultOf, err, Link.Eth.decodeFor, Link.Eth.decodeLeast, Link.Eth.minFrameNoFcs, hs]
  · by_cases hl : longest.val < sl.val.length
    · refine ⟨.Err .TooLong, ?_, ?_⟩
      · simp [ethernet.decode_up_to, show ¬Slice.len sl < 60#usize from hs,
          show Slice.len sl > longest from hl]
      · rw [ite_eq_left ⟨by omega, hl⟩]
        rfl
    · rw [ite_eq_right (by omega)]
      have hh := LinkEthRead.header_spec sl (by omega)
      obtain ⟨hd, hsrc, hlt⟩ := header_meaning sl.val
      simp only [ethernet.decode_up_to, show ¬Slice.len sl < 60#usize from hs,
        show ¬Slice.len sl > longest from hl, ↓reduceIte, hh, bind_ok, Pz.u16_get,
        core.result.Result.Insts.CoreOpsTry.branch]
      by_cases ht : num16 (LinkEthRead.headerValue sl.val).length_type = 33024#u16
      · simp only [ht, ↓reduceIte]
        let rest := sl.drop 14#usize
        have hrest : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            sl ⟨14#usize⟩ = ok rest := by
          simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
            show 14 ≤ sl.val.length by omega, rest]
        rw [hrest, bind_ok, LinkEthRead.tag_spec rest (by simp [rest]; omega), bind_ok]
        simp only [lift, bind_ok]
        obtain ⟨htc, htt⟩ := tag_meaning sl.val
        have htags : Link.be16At (sl.val.map Link.ofWire) 12 = 0x8100 := by
          rw [←hlt, ht]; rfl
        rw [LinkEthFacts.taggedOpen _ (by simp; omega) htags]
        have htc' : tci (num16 (LinkEthTag.tagValue rest.val).control) =
            Link.Eth.tciOf (Link.byteAt (sl.val.map Link.ofWire) 14) (Link.byteAt (sl.val.map Link.ofWire) 15) := by
          simpa [rest, Slice.drop] using htc
        have htt' : (num16 (LinkEthTag.tagValue rest.val).length_type).val = Link.be16At (sl.val.map Link.ofWire) 16 := by
          simpa [rest, Slice.drop] using htt
        rw [← htc']
        by_cases hr : num16 (LinkEthTag.tagValue rest.val).control &&& 4095#u16 = 4095#u16
        · refine ⟨.Err .ReservedVid, by simp [hr], ?_⟩
          simp [resultOf, err, (reserved_vid _).mp hr]
        · simp only [hr, ↓reduceIte, (reserved_vid _).not.mp hr]
          obtain ⟨p, hp, hv⟩ := payload_spec sl.val (num16 (LinkEthTag.tagValue rest.val).length_type) true
            (Slice.len sl) rfl
          rw [hp, bind_ok]
          have hv' : resultPayload sl.val p = LinkEthFacts.client (sl.val.map Link.ofWire) 18
              (Link.be16At (sl.val.map Link.ofWire) 16) := by
            simpa only [hs, ↓reduceIte, htt', LinkEthFacts.client, List.map_drop, List.length_map] using hv
          rw [← hv']
          cases p with
          | Ok p => exact ⟨.Ok ⟨(LinkEthRead.headerValue sl.val).destination,
              (LinkEthRead.headerValue sl.val).source, some (num16 (LinkEthTag.tagValue rest.val).control), p⟩,
              by simp [bind_ok], by simp [resultOf, frameOf, hd, hsrc, resultPayload, Except.map]⟩
          | Err e => exact ⟨.Err e, by simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from], rfl⟩
      · simp only [ht, ↓reduceIte]
        have htags : Link.be16At (sl.val.map Link.ofWire) 12 ≠ 0x8100 := by
          intro h
          apply ht
          apply UScalar.eq_of_val_eq
          rw [hlt, h]; rfl
        rw [LinkEthFacts.untaggedOpen _ (by simp; omega) htags]
        obtain ⟨p, hp, hv⟩ := payload_spec sl.val (num16 (LinkEthRead.headerValue sl.val).length_type) false
          (Slice.len sl) rfl
        rw [hp, bind_ok]
        have hv' : resultPayload sl.val p = LinkEthFacts.client (sl.val.map Link.ofWire) 14
            (Link.be16At (sl.val.map Link.ofWire) 12) := by
          simpa only [hs, Bool.false_eq_true, ↓reduceIte, hlt, LinkEthFacts.client, List.map_drop, List.length_map] using hv
        rw [← hv']
        cases p with
        | Ok p => exact ⟨.Ok ⟨(LinkEthRead.headerValue sl.val).destination,
            (LinkEthRead.headerValue sl.val).source, none, p⟩,
            by simp [bind_ok], by simp [resultOf, frameOf, hd, hsrc, resultPayload, Except.map]⟩
        | Err e => exact ⟨.Err e, by simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from], rfl⟩

/-- Every Rust input slice returns the envelope-capacity result allowed
by the whole-frame wire specification, including every malformed input. -/
theorem decode_refines (sl : Slice U8) :
    ∃ out, ethernet.decode sl = ok out ∧ resultOf sl.val out = Link.Eth.decode (sl.val.map Link.ofWire) := by
  obtain ⟨out, h, hv⟩ := decode_up_to_refines sl 1996#usize
  refine ⟨out, h, hv.trans ?_⟩
  have h1996 : (1996#usize : Usize).val = 1996 := by simp
  by_cases hl : sl.val.length ≤ 1996
  · rw [ite_eq_right (by omega)]
    exact (LinkEthFacts.decodeLeast_unlimited _ _ _
      (by simp only [List.length_map, Link.Eth.FrameLimit.withoutFcs]; omega)).symm
  · rw [ite_eq_left ⟨by omega, by omega⟩]
    simp [Link.Eth.decode, Link.Eth.decodeFor, Link.Eth.decodeLeast, Link.Eth.minFrameNoFcs,
      Link.Eth.FrameLimit.withoutFcs, show ¬ sl.val.length < 60 by omega,
      show sl.val.length > 1996 by omega]

theorem ethDecode (sl : Slice U8) :
    ∃ out, ethernet.decode sl = ok out ∧ Link.Eth.Receives (sl.val.map Link.ofWire) (resultOf sl.val out) := by
  obtain ⟨out, he, hv⟩ := decode_refines sl
  exact ⟨out, he, .envelope, true, Or.inl hv.symm⟩

/-- `decode_up_to sl longest`, for a `longest` of at least the envelope
capacity (1996 octets), answers a result IEEE 802.3 permits a receiver: up
to 1996 octets the envelope decoder, between 1996 and `longest` octets the
envelope decoder with the maximum-size check off (clause 4.2.4.2.1), and
above `longest` octets too long, as the envelope decoder says. -/
theorem ethDecodeUpTo (sl : Slice U8) (longest : Usize) (h : 1996 ≤ longest.val) :
    ∃ out, ethernet.decode_up_to sl longest = ok out ∧
      Link.Eth.Receives (sl.val.map Link.ofWire) (resultOf sl.val out) := by
  obtain ⟨out, he, hv⟩ := decode_up_to_refines sl longest
  refine ⟨out, he, ?_⟩
  rw [hv]
  split
  · rename_i hc
    refine ⟨.envelope, true, Or.inl ?_⟩
    simp [Link.Eth.decodeFor, Link.Eth.decodeLeast, Link.Eth.minFrameNoFcs,
      Link.Eth.FrameLimit.withoutFcs, show ¬ sl.val.length < 60 by omega,
      show sl.val.length > 1996 by omega]
  · exact ⟨.envelope, false, Or.inl rfl⟩

end LinkEthDecode
