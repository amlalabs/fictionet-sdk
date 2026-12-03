import LinkEthDecode
import LinkEthFacts

/-! # Ethernet decoding at the link's receive limit

`Link::arrive` decodes with `ethernet::decode_with_limit(octets, self.receive_limit())`.
`Link::new` sets `receive_limit` to `usize::MAX` (`StateInv.receive_limit_eq`), so the
length check never refuses: the decoder is IEEE 802.3's receiver that does not enforce
the maximum frame size (clause 4.2.4.2.1), `Link.Eth.decodeFor .envelope false`, one of
the results `Link.Eth.Receives` allows. -/

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link Wire LinkPz LinkEthDecode

namespace LinkLayerEthDecodeMax

theorem untagged (b : Link.Bytes) (hs : 60 ≤ b.length) (ht : Link.be16At b 12 ≠ 0x8100) :
    Link.Eth.decodeFor .envelope false b = (LinkEthFacts.client b 14 (Link.be16At b 12)).map
      (fun p => ⟨Link.Eth.macAt b 0, Link.Eth.macAt b 6, none, p⟩) := by
  unfold Link.Eth.decodeFor Link.Eth.decodeLeast LinkEthFacts.client
  simp only [Link.Eth.minFrameNoFcs, Link.Eth.tpidCTag, ht, ↓reduceIte,
    show ¬b.length < 60 by omega, Bool.false_eq_true, false_and,
    Option.map_none, reduceCtorEq, Nat.reduceSub, Link.Eth.maxClientData, Link.Eth.minType]
  split_ifs <;> rfl

theorem tagged (b : Link.Bytes) (hs : 60 ≤ b.length) (ht : Link.be16At b 12 = 0x8100) :
    Link.Eth.decodeFor .envelope false b =
      let tag := Link.Eth.tciOf (Link.byteAt b 14) (Link.byteAt b 15)
      if tag.vid.val = Link.Eth.reservedVid then .error .reservedVid
      else (LinkEthFacts.client b 18 (Link.be16At b 16)).map
        (fun p => ⟨Link.Eth.macAt b 0, Link.Eth.macAt b 6, some tag, p⟩) := by
  unfold Link.Eth.decodeFor Link.Eth.decodeLeast LinkEthFacts.client
  simp only [Link.Eth.minFrameNoFcs, Link.Eth.tpidCTag, ht, ↓reduceIte,
    show ¬b.length < 60 by omega, Bool.false_eq_true, false_and,
    Option.map_some, Option.some.injEq, Nat.reduceSub, Link.Eth.maxClientData, Link.Eth.minType]
  split_ifs <;> rfl

/-- At limit `usize::MAX` the Rust decoder is the specification's decoder with the maximum
size not enforced, on every input. -/
theorem decode_max_refines (sl : Slice U8) :
    ∃ out, ethernet.decode_with_limit sl core.num.Usize.MAX = ok out ∧
      LinkEthDecode.resultOf sl.val out = Link.Eth.decodeFor .envelope false (sl.val.map Link.ofWire) := by
  by_cases hs : sl.val.length < 60
  · refine ⟨.Err .TooShort, ?_, ?_⟩
    · simp [ethernet.decode_with_limit, show Slice.len sl < 60#usize from hs]
    · simp [resultOf, err, Link.Eth.decodeFor, Link.Eth.decodeLeast, Link.Eth.minFrameNoFcs, hs]
  · have hl : ¬ Slice.len sl > core.num.Usize.MAX := by
      have := sl.property
      simp only [core.num.Usize.MAX, gt_iff_lt, UScalar.lt_equiv, not_lt]
      scalar_tac
    have hh := LinkEthRead.header_spec sl (by omega)
    obtain ⟨hd, hsrc, hlt⟩ := header_meaning sl.val
    simp only [ethernet.decode_with_limit,
      show ¬Slice.len sl < 60#usize from hs, hl, ↓reduceIte, hh, bind_ok, Pz.u16_get,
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
      rw [tagged _ (by simp; omega) htags]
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
      rw [untagged _ (by simp; omega) htags]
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

/-- What the decoder answers at limit `usize::MAX` is a result IEEE 802.3 permits a
receiver (`Link.Eth.Receives`), in the form `LinkRfc.eth_receives_rfc` states. -/
theorem eth_receives_max (sl : Slice U8) :
    ∃ out, ethernet.decode_with_limit sl core.num.Usize.MAX = ok out ∧
      Link.Eth.Receives (sl.val.map Link.ofWire)
        (match out with
        | .Ok f => .ok
            { dst := Vector.ofFn fun i => Link.ofWire (f.destination.val.getD i.val 0#u8)
              src := Vector.ofFn fun i => Link.ofWire (f.source.val.getD i.val 0#u8)
              tag := f.tag.map fun v => Link.Eth.tciOf (v.val / 256) (v.val % 256)
              payload := match f.payload with
                | .Typed n s => .typed n.val
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire)
                | .Llc s => .llc
                    (((sl.val.drop s.start.val).take (s.end.val - s.start.val)).map Link.ofWire) }
        | .Err e => .error (match e with
            | .TooShort => .tooShort
            | .TooLong => .tooLong
            | .UndefinedLengthType => .undefinedLengthType
            | .LengthMismatch => .lengthMismatch
            | .ReservedVid => .reservedVid)) := by
  obtain ⟨out, h, hv⟩ := decode_max_refines sl
  refine ⟨out, h, .envelope, false, Or.inl ?_⟩
  rw [← hv]
  cases out with
  | Ok f =>
    rcases f with ⟨d, s, t, pl⟩
    cases pl <;> rfl
  | Err e => cases e <;> rfl

end LinkLayerEthDecodeMax
