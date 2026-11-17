import LinkEthRead
import LinkWire
import LinkEthFacts

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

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

theorem word_val (l : Bytes) :
    (uintOf .U16 (beNat (l.take 2))).val = beNat (l.take 2) := by
  rw [uintOf_val]
  apply Nat.mod_eq_of_lt
  have := Nat.lt_of_lt_of_le (beNat_lt (l.take 2))
    (Nat.pow_le_pow_right (show 1 ≤ 256 by omega) (show (l.take 2).length ≤ 2 by simp))
  simpa [UScalarTy.numBits] using this

theorem header_meaning (l : Bytes) (hl : 14 ≤ l.length) :
    mac (Ethernet.headerValue l hl).destination = Link.Eth.macAt (l.map Link.ofWire) 0 ∧
    mac (Ethernet.headerValue l hl).source = Link.Eth.macAt (l.map Link.ofWire) 6 ∧
    (Ethernet.headerValue l hl).length_type.val = Link.be16At (l.map Link.ofWire) 12 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Vector.ext
    intro i hi
    simp [mac, Ethernet.headerValue, Link.Eth.macAt, List.getD_eq_getElem?_getD]
    cases l[i]? <;> rfl
  · apply Vector.ext
    intro i hi
    simp [mac, Ethernet.headerValue, Link.Eth.macAt, List.getD_eq_getElem?_getD]
    cases l[6 + i]? <;> rfl
  · simp only [Ethernet.headerValue, word_val]
    exact LinkWire.be16_slice l 12 (by omega)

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


#print axioms payload_spec

theorem tag_meaning (l : Bytes) (hl : 18 ≤ l.length) :
    tci (LinkEthTag.tagValue (l.drop 14)).control =
      Link.Eth.tciOf (Link.byteAt (l.map Link.ofWire) 14) (Link.byteAt (l.map Link.ofWire) 15) ∧
    (LinkEthTag.tagValue (l.drop 14)).length_type.val = Link.be16At (l.map Link.ofWire) 16 := by
  have hv : (LinkEthTag.tagValue (l.drop 14)).control.val = Link.be16At (l.map Link.ofWire) 14 := by
    simp only [LinkEthTag.tagValue, word_val]
    exact LinkWire.be16_slice l 14 (by omega)
  constructor
  · simp only [tci, hv, Link.be16At, Nat.reduceAdd]
    have hb : Link.byteAt (l.map Link.ofWire) 15 < 256 := by
      rw [LinkWire.byteAt_map]
      exact val_lt _
    congr 1 <;> omega
  · simp only [LinkEthTag.tagValue, word_val, List.drop_drop]
    exact LinkWire.be16_slice l 16 (by omega)

/-- Every Rust input slice returns the envelope-capacity result allowed
by the whole-frame wire specification, including every malformed input. -/
theorem decode_refines (sl : Slice U8) :
    ∃ out, ethernet.decode sl = ok out ∧ resultOf sl.val out = Link.Eth.decode (sl.val.map Link.ofWire) := by
  by_cases hs : sl.val.length < 60
  · refine ⟨.Err .TooShort, ?_, ?_⟩
    · simp [ethernet.decode, show Slice.len sl < 60#usize from hs]
    · simp [resultOf, err, Link.Eth.decode, Link.Eth.decodeFor, Link.Eth.minFrameNoFcs, hs]
  · by_cases hl : 1996 < sl.val.length
    · refine ⟨.Err .TooLong, ?_, ?_⟩
      · simp [ethernet.decode, show ¬Slice.len sl < 60#usize from hs,
          show Slice.len sl > 1996#usize from hl]
      · simp [resultOf, err, Link.Eth.decode, Link.Eth.decodeFor, Link.Eth.minFrameNoFcs,
          Link.Eth.FrameLimit.withoutFcs, hs, hl]
    · have hh := LinkEthRead.header_spec sl (by omega)
      obtain ⟨hd, hsrc, hlt⟩ := header_meaning sl.val (by omega)
      simp only [ethernet.decode, show ¬Slice.len sl < 60#usize from hs,
        show ¬Slice.len sl > 1996#usize from hl, ↓reduceIte, hh, bind_ok,
        core.result.Result.Insts.CoreOpsTry.branch]
      by_cases ht : (Ethernet.headerValue sl.val (by omega)).length_type = 33024#u16
      · simp only [ht, ↓reduceIte]
        let rest := sl.drop 14#usize
        have hrest : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
            sl ⟨14#usize⟩ = ok rest := by
          simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
            show 14 ≤ sl.val.length by omega, rest]
        rw [hrest, bind_ok, LinkEthRead.tag_spec rest (by simp [rest]; omega), bind_ok]
        simp only [lift, bind_ok]
        obtain ⟨htc, htt⟩ := tag_meaning sl.val (by omega)
        have htags : Link.be16At (sl.val.map Link.ofWire) 12 = 0x8100 := by
          rw [←hlt, ht]; rfl
        rw [LinkEthFacts.tagged _ (by simp; omega) (by simp; omega) htags]
        have htc' : tci (LinkEthTag.tagValue rest.val).control =
            Link.Eth.tciOf (Link.byteAt (sl.val.map Link.ofWire) 14) (Link.byteAt (sl.val.map Link.ofWire) 15) := by
          simpa [rest, Slice.drop] using htc
        have htt' : (LinkEthTag.tagValue rest.val).length_type.val = Link.be16At (sl.val.map Link.ofWire) 16 := by
          simpa [rest, Slice.drop] using htt
        rw [← htc']
        by_cases hr : (LinkEthTag.tagValue rest.val).control &&& 4095#u16 = 4095#u16
        · refine ⟨.Err .ReservedVid, by simp [hr], ?_⟩
          simp [resultOf, err, (reserved_vid _).mp hr]
        · simp only [hr, ↓reduceIte, (reserved_vid _).not.mp hr]
          obtain ⟨p, hp, hv⟩ := payload_spec sl.val (LinkEthTag.tagValue rest.val).length_type true
            (Slice.len sl) rfl
          rw [hp, bind_ok]
          have hv' : resultPayload sl.val p = LinkEthFacts.client (sl.val.map Link.ofWire) 18
              (Link.be16At (sl.val.map Link.ofWire) 16) := by
            simpa only [hs, ↓reduceIte, htt', LinkEthFacts.client, List.map_drop, List.length_map] using hv
          rw [← hv']
          cases p with
          | Ok p => exact ⟨.Ok ⟨(Ethernet.headerValue sl.val (by omega)).destination,
              (Ethernet.headerValue sl.val (by omega)).source, some (LinkEthTag.tagValue rest.val).control, p⟩,
              by simp [bind_ok], by simp [resultOf, frameOf, hd, hsrc, resultPayload, Except.map]⟩
          | Err e => exact ⟨.Err e, by simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from], rfl⟩
      · simp only [ht, ↓reduceIte]
        have htags : Link.be16At (sl.val.map Link.ofWire) 12 ≠ 0x8100 := by
          intro h
          apply ht
          apply UScalar.eq_of_val_eq
          rw [hlt, h]; rfl
        rw [LinkEthFacts.untagged _ (by simp; omega) (by simp; omega) htags]
        obtain ⟨p, hp, hv⟩ := payload_spec sl.val (Ethernet.headerValue sl.val (by omega)).length_type false
          (Slice.len sl) rfl
        rw [hp, bind_ok]
        have hv' : resultPayload sl.val p = LinkEthFacts.client (sl.val.map Link.ofWire) 14
            (Link.be16At (sl.val.map Link.ofWire) 12) := by
          simpa only [hs, Bool.false_eq_true, ↓reduceIte, hlt, LinkEthFacts.client, List.map_drop, List.length_map] using hv
        rw [← hv']
        cases p with
        | Ok p => exact ⟨.Ok ⟨(Ethernet.headerValue sl.val (by omega)).destination,
            (Ethernet.headerValue sl.val (by omega)).source, none, p⟩,
            by simp [bind_ok], by simp [resultOf, frameOf, hd, hsrc, resultPayload, Except.map]⟩
        | Err e => exact ⟨.Err e, by simp [bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from], rfl⟩

theorem ethDecode (sl : Slice U8) :
    ∃ out, ethernet.decode sl = ok out ∧ Link.Eth.Receives (sl.val.map Link.ofWire) (resultOf sl.val out) := by
  obtain ⟨out, he, hv⟩ := decode_refines sl
  exact ⟨out, he, .intro .envelope ⟨true, hv.symm⟩⟩

#print axioms decode_refines
#print axioms ethDecode

end LinkEthDecode
