import Http3Proofs.Lemmas.FrameRun

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a frame header, then the frame (RFC 9114 sections 7.1, 7.2)

`HeadAt s p`: the frame reader holds the octets `p` of a frame header that
is not whole. `head_run`: after any octets, the reader's outcome is the one
`FrameClaim` states against `splitFrame` and `checkPayload`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Settings Http3Rfc.Kinds

namespace Http3Rfc.Frame

/-- What the frame reader's outcome is after the octets `input`. -/
def FrameClaim (input : List U8) (s : http3.ReadFrame) : Prop :=
  match Http3Spec.splitFrame (octs input) with
  | none => (∀ v, s.out ≠ some (.Ok v)) ∧ (input ≠ [] → s.out = none → s.at ≠ .Done ∧ s.used.val ≠ 0)
  | some (r, rest) =>
    (r.type ≠ 984832 → r.type ≠ 984833 →
      match s.out with
      | some (.Ok (.Last f)) => octs (input.drop s.used.val) = rest ∧ Accepted input r.type r.payload f
      | some (.Err _) => Refused r.type r.payload
      | _ => False) ∧
    (r.type = 984832 ∨ r.type = 984833 →
      (∃ e, s.out = some (.Err e)) ∨
      ∃ f, s.out = some (.Ok (.Last f)) ∧ octs (input.drop s.used.val) = rest ∧
        PriMeans input r.type r.payload f)

/-- Reading a frame header: `p` is its octets so far. -/
structure HeadAt (s : http3.ReadFrame) (p : List U8) : Prop where
  at_ : s.at = .Header
  out : s.out = none
  used : s.used.val = p.length
  head : PairFirst s.head p ∨ ∃ x a q, p = a ++ q ∧
    Http3Spec.isReservedH2FrameType x.value.val = false ∧ PairSecond s.head x a q
  int : IntOn s.integer []
  set : SetAt s.settings [] [] []

theorem clear_head (rp : http3.ReadPair http3.FrameHeader) (h : rp.out = none) :
    { rp with out := none } = rp := by
  cases rp; simp_all

/-- A header octet the header reader keeps. -/
theorem head_none (s : http3.ReadFrame) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (ha : s.at = .Header) (ho : s.out = none)
    (rp : http3.ReadPair http3.FrameHeader) (hrp : pairByte FPI s.head c = ok rp)
    (hout : rp.out = none) :
    frByte s c = ok { s with head := rp, used := u } := by
  simp only [pairByte] at hrp
  simp only [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte,
    full_open s (by simp [ha]) ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadFrame.advance_byte, lift, hu, core.option.Option.ok_or, Library.result_branch_ok,
    at_eq, ha, decide_true, hrp, Pair.next_eq, uncurry_apply_pair, hout, found_none,
    clear_head rp hout, settle_none]

/-- A header octet the header reader refuses. -/
theorem head_err (s : http3.ReadFrame) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (ha : s.at = .Header) (ho : s.out = none)
    (rp : http3.ReadPair http3.FrameHeader) (hrp : pairByte FPI s.head c = ok rp)
    (e : http3.Error) (hout : rp.out = some (.Err e)) :
    frByte s c = ok { s with head := { rp with out := none }, used := u, «at» := .Done, out := some (.Err e) } := by
  simp only [pairByte] at hrp
  simp only [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte,
    full_open s (by simp [ha]) ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadFrame.advance_byte, lift, hu, core.option.Option.ok_or, Library.result_branch_ok,
    at_eq, ha, decide_true, hrp, Pair.next_eq, uncurry_apply_pair, hout, found_err,
    Library.result_branch_err, Library.result_residual_same, settle_err]

/-- The last header octet: `begin`. -/
theorem head_hdr (s : http3.ReadFrame) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (ha : s.at = .Header) (ho : s.out = none)
    (rp : http3.ReadPair http3.FrameHeader) (hrp : pairByte FPI s.head c = ok rp)
    (H : http3.FrameHeader) (hout : rp.out = some (.Ok (.Last H))) :
    frByte s c = (do
      let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
      http3.ReadFrame.settle s2 o) := by
  simp only [pairByte] at hrp
  simp only [frByte, http3.ReadFrame.Insts.Fictionet_codecParseBytewise.byte,
    full_open s (by simp [ha]) ho, Bool.false_eq_true, ↓reduceIte, bind_ok,
    http3.ReadFrame.advance_byte, lift, hu, core.option.Option.ok_or, Library.result_branch_ok,
    at_eq, ha, decide_true, hrp, Pair.next_eq, uncurry_apply_pair, hout, found_last]


theorem accepted_append (x more : List U8) (t : Nat) (P : Http3Spec.Bytes) (f : http3.Frame)
    (hs : t ≠ 984832 → t ≠ 984833 → SpansWithin f x.length) (h : Accepted x t P f) :
    Accepted (x ++ more) t P f := by
  intro h1 h2
  obtain ⟨hm, hy, hk, hl, F, hF, hM⟩ := h h1 h2
  exact ⟨hm, hy, hk, hl, F, hF, means_append x more f F P (hs h1 h2) hM⟩

theorem octs_take (l : List U8) (n : Nat) : octs (l.take n) = (octs l).take n := List.map_take ..

/-- The frame type is read before anything else of the frame. -/
theorem split_type (p l : List U8) (t : Nat) (hp : Wire.Varint.decode (octs p) = some (t, []))
    (r : Http3Spec.RawFrame) (rest : Http3Spec.Bytes)
    (h : Http3Spec.splitFrame (octs (p ++ l)) = some (r, rest)) : r.type = t := by
  have hd := Wire.Varint.decode_append hp (octs l)
  rw [List.nil_append, ← octs_append] at hd
  unfold Http3Spec.splitFrame at h
  simp only [Http3Spec.decodeVarint, hd] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]

/-- After a frame header that is refused whatever follows. -/
theorem claim_refused (hdr l : List U8) (s : http3.ReadFrame)
    (he : ∃ e, s.out = some (.Err e))
    (hr : ∀ r rest, Http3Spec.splitFrame (octs (hdr ++ l)) = some (r, rest) → Refused r.type r.payload) :
    FrameClaim (hdr ++ l) s := by
  obtain ⟨e, he⟩ := he
  unfold FrameClaim
  split
  · exact ⟨fun v h => (by rw [he] at h; cases h), fun _ h => (by rw [he] at h; cases h)⟩
  · rename_i r rest hsplit
    refine ⟨fun _ _ => ?_, fun _ => Or.inl ⟨e, he⟩⟩
    simp only [he]
    exact hr r rest hsplit

/-- What follows a whole frame header that the header reader passes. -/
theorem after_header (s : http3.ReadFrame) (hint : IntOn s.integer []) (hset : SetAt s.settings [] [] [])
    (ho : s.out = none) (u : Usize) (rp : http3.ReadPair http3.FrameHeader) (hdr a b : List U8)
    (hu : u.val = hdr.length) (hab : hdr = a ++ b) (H : http3.FrameHeader)
    (ha : Wire.Varint.decode (octs a) = some (H.kind.value.val, []))
    (hb : Wire.Varint.decode (octs b) = some (H.length.value.val, []))
    (hnr : Http3Spec.isReservedH2FrameType H.kind.value.val = false)
    (hlen : OneInt H.kind.value.val → 1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)
    (l : List U8) (hroom : (hdr ++ l).length < Usize.max) :
    ∃ s1, (do
        let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
        http3.ReadFrame.settle s2 o) = ok s1 ∧
      ∃ s', l.foldlM frByte s1 = ok s' ∧ FrameClaim (hdr ++ l) s' := by
  have hsplit := split_header a b l H.kind.value.val H.length.value.val ha hb
  rw [← hab] at hsplit
  have hane : a ≠ [] := by
    intro e; subst e; simp [Wire.Varint.decode] at ha
  have hhdr : 0 < hdr.length := by
    rw [hab]; simp; have := List.length_pos_iff.mpr hane; omega
  obtain ⟨b1, b2, b3, b4⟩ := begin_eq { s with head := { rp with out := none }, used := u } H
  by_cases hov : OverLimit H.kind.value.val H.length.value.val
  · rw [b1 hov]
    simp only [bind_ok, uncurry_apply_pair, settle_err]
    refine ⟨_, rfl, _, foldlM_stays _ _ (byte_done _ rfl) l, claim_refused _ _ _ ⟨_, rfl⟩ ?_⟩
    intro r rest hs
    rw [hsplit] at hs
    split at hs
    · cases hs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs
      rw [← hs.1]
      rcases hov with ⟨h4, hgt⟩ | ⟨hp, -⟩
      · rw [h4]; apply refused_settings_long; simp; omega
      · exact refused_priority _ _ hp
  by_cases hz : H.length.value.val = 0
  · by_cases hid : IdType H.kind.value.val
    · rw [b3 hov hz hid]
      simp only [bind_ok, uncurry_apply_pair, settle_err]
      refine ⟨_, rfl, _, foldlM_stays _ _ (byte_done _ rfl) l, claim_refused _ _ _ ⟨_, rfl⟩ ?_⟩
      intro r rest hs
      rw [hsplit, hz] at hs
      simp only [Nat.not_lt_zero, ↓reduceIte, List.take_zero, Option.some.injEq,
        Prod.mk.injEq] at hs
      rw [← hs.1]
      rcases oneInt_cases _ hid with hone | h5 | hp
      · have := (hlen hone).1; omega
      · rw [h5]; exact refused_push _ rfl
      · exact refused_priority _ _ hp
    · rw [b4 hov hz hid]
      have hcls : H.kind.value.val = 4 ∨ H.kind.value.val = 0 ∨ H.kind.value.val = 1 ∨
          Unknown H.kind.value.val := by
        by_cases h4 : H.kind.value.val = 4
        · exact Or.inl h4
        · exact Or.inr (bytes_class _ hid h4 hnr)
      have hsp0 : http3.ReadFrame.settle = http3.ReadFrame.settle := rfl
      rcases hcls with h4 | hspan
      · have hk : (begun { s with head := { rp with out := none }, used := u } H).header.kind.value.val = 4 := by
          simp [begun, h4]
        have hov2 : (begun { s with head := { rp with out := none }, used := u } H).body.val +
            (begun { s with head := { rp with out := none }, used := u } H).settings.used.val ≤ Usize.max := by
          simp only [begun, hset.used]; simp at hroom; simp; omega
        obtain ⟨sp, hsp1, hsp2, S', hf, hS', hS'u⟩ :=
          finish_settings_whole _ hk [] [] (by simpa [begun] using hset) hov2
        rw [hf]
        simp only [bind_ok, uncurry_apply_pair, settle_some]
        refine ⟨_, rfl, _, foldlM_stays _ _ (byte_done _ rfl) l, ?_⟩
        unfold FrameClaim
        rw [hsplit, hz]
        simp only [Nat.not_lt_zero, ↓reduceIte, List.take_zero, List.drop_zero]
        refine ⟨fun _ _ => ⟨by simp [hS'u, begun, hu], fun _ _ => ?_⟩,
          fun hp => absurd hp (by omega)⟩
        have hset0 := set_end_whole _ [] [] hset
        rw [h4, check_settings _ [] (by simpa using hset0.2) (by simp) (by simp)]
        refine ⟨rfl, rfl, by simp [begun, h4], by simp [begun, hz], _, rfl, ?_, by simp [begun, hset.count]⟩
        simp only [seg, begun] at hsp1 hsp2 ⊢
        rw [hsp2, hsp1, hset.used]
        simp
      · have hk : (begun { s with head := { rp with out := none }, used := u } H).header.kind.value.val = 0 ∨
            (begun { s with head := { rp with out := none }, used := u } H).header.kind.value.val = 1 ∨
            Unknown (begun { s with head := { rp with out := none }, used := u } H).header.kind.value.val := by
          simpa [begun] using hspan
        rw [finish_spanned _ hk]
        simp only [bind_ok, uncurry_apply_pair, settle_some]
        refine ⟨_, rfl, _, foldlM_stays _ _ (byte_done _ rfl) l, ?_⟩
        unfold FrameClaim
        rw [hsplit, hz]
        simp only [Nat.not_lt_zero, ↓reduceIte, List.take_zero, List.drop_zero]
        have hnp : H.kind.value.val ≠ 984832 ∧ H.kind.value.val ≠ 984833 := by
          rcases hspan with h | h | ⟨-, -, h1, h2⟩ <;> omega
        refine ⟨fun _ _ => ⟨by simp [begun, hu], fun _ _ => ?_⟩, fun hp => absurd hp (by omega)⟩
        have hseg : seg (hdr ++ l) ⟨u, u⟩ = [] := by simp [seg]
        rcases hspan with h0 | h1 | hun
        · rw [h0, check_data]
          refine ⟨rfl, rfl, by simp [begun, h0], by simp [begun, hz], _, rfl, ?_⟩
          simp only [Means, begun, spanned, h0, ↓reduceIte]
          exact hseg.symm
        · rw [h1, check_headers]
          refine ⟨rfl, rfl, by simp [begun, h1], by simp [begun, hz], _, rfl, ?_⟩
          simp only [Means, begun, spanned, h1, ↓reduceIte]
          exact hseg.symm
        · rw [check_unknown _ _ hun]
          have h0 : H.kind.value.val ≠ 0 := by have := hun.1; omega
          have h1 : H.kind.value.val ≠ 1 := by have := hun.1; omega
          refine ⟨rfl, rfl, by simp [begun], by simp [begun, hz], _, rfl, ?_⟩
          simp only [Means, begun, spanned, h0, h1, ↓reduceIte]
          exact hseg.symm
  · rw [b2 hov hz]
    simp only [bind_ok, uncurry_apply_pair, settle_none]
    have hbody : Body (begun { s with head := { rp with out := none }, used := u } H) H hdr [] := by
      refine ⟨rfl, by simp [begun, hu], by simp [begun, hu], by simp [begun], by simp; omega, ho,
        hnr, hlen, fun h4 => ?_, ?_⟩
      · simp [OverLimit, h4] at hov; omega
      · by_cases hid : IdType H.kind.value.val
        · exact .id (by simp [begun, atOf, hid]) hid hint (by simp [begun, hu])
        · by_cases h4 : H.kind.value.val = 4
          · exact .settings (by simp [begun, atOf, h4]; decide) h4 [] [] [] rfl hset
          · exact .bytes (by simp [begun, atOf, hid, h4]) hid h4 (by simp [begun, hu])
    obtain ⟨s', hrun, hout⟩ := body_run H hdr l [] _ hbody (by simp at hroom ⊢; omega)
    refine ⟨_, rfl, s', hrun, ?_⟩
    unfold FrameClaim
    rw [hsplit]
    unfold BodyOut at hout
    simp only [List.length_nil, Nat.zero_add, List.nil_append, Nat.sub_zero] at hout
    by_cases hlt : l.length < H.length.value.val
    · simp only [hlt, ↓reduceIte] at hout ⊢
      rcases hout with ⟨hno, hnd, hus⟩ | ⟨hd, e, he⟩
      · exact ⟨fun v h => (by rw [hno] at h; cases h), fun _ _ => ⟨hnd, by omega⟩⟩
      · exact ⟨fun v h => (by rw [he] at h; cases h), fun _ h => (by rw [he] at h; cases h)⟩
    · simp only [hlt, ↓reduceIte] at hout ⊢
      obtain ⟨hd, ⟨e, he, href⟩ | ⟨f, hf, hus, hspan, hacc, hpo⟩⟩ := hout
      · exact ⟨fun _ _ => by simp only [he]; exact href, fun _ => Or.inl ⟨e, he⟩⟩
      refine ⟨fun h1 h2 => ?_, fun hp => Or.inr ⟨f, hf, ?_, ?_⟩⟩
      · simp only [hf]
        refine ⟨?_, ?_⟩
        · rw [hus, ← List.take_append_drop H.length.value.val l]
          rw [← List.append_assoc, List.drop_left' (by simp; omega)]
          simp [List.map_drop]
        · have := accepted_append (hdr ++ l.take H.length.value.val) (l.drop H.length.value.val) _ _ f
            (fun h1 h2 => by
              rw [show (hdr ++ l.take H.length.value.val).length = hdr.length + H.length.value.val by
                simp; omega]
              exact hspan h1 h2) hacc
          rw [List.append_assoc, List.take_append_drop] at this
          exact this
      · rw [hus, ← List.take_append_drop H.length.value.val l]
        rw [← List.append_assoc, List.drop_left' (by simp; omega)]
        simp [List.map_drop]
      · have := priMeans_append (hdr ++ l.take H.length.value.val) (l.drop H.length.value.val) _ _ f
          (hpo hp)
        rw [List.append_assoc, List.take_append_drop] at this
        exact this


theorem head_short (s : http3.ReadFrame) (p : List U8) (hs : HeadAt s p) :
    Http3Spec.splitFrame (octs p) = none ∧ p.length < 16 := by
  rcases hs.head with hA | ⟨x, a, q, hpq, -, hB⟩
  · exact ⟨split_cut_type p (intOn_short hA.int).1, by have := (intOn_short hA.int).2; omega⟩
  · refine ⟨by rw [hpq]; exact split_cut_length a q _ hB.dec (intOn_short hB.int).1, ?_⟩
    have := (intOn_short hB.int).2
    have := Pair.dec_length a _ hB.dec
    rw [hpq]; simp; omega

/-- The frame reader after any octets, from a header it has started. -/
theorem head_run (l : List U8) : ∀ (p : List U8) (s : http3.ReadFrame), HeadAt s p →
    (p ++ l).length < Usize.max →
    ∃ s', l.foldlM frByte s = ok s' ∧ FrameClaim (p ++ l) s' := by
  induction l with
  | nil =>
    intro p s hs _
    refine ⟨s, rfl, ?_⟩
    unfold FrameClaim
    rw [List.append_nil, (head_short s p hs).1]
    refine ⟨fun v h => (by rw [hs.out] at h; cases h), fun hne _ => ⟨by simp [hs.at_], ?_⟩⟩
    rw [hs.used]
    exact fun h => hne (List.eq_nil_of_length_eq_zero h)
  | cons c l ih =>
    intro p s hs hroom
    have hp16 := (head_short s p hs).2
    obtain ⟨u, hu, huv⟩ := usize_succ s.used (by rw [hs.used]; simp at hroom; omega)
    have hq : p ++ c :: l = p ++ [c] ++ l := by simp
    rcases hs.head with hA | ⟨x, a, q, hpq, hxr, hB⟩
    · obtain ⟨rp, hrp, hn⟩ := first_step FPI s.head p hA c first_total
      rcases hn with hA1 | ⟨x, hdec, hw, ⟨hfx, hB1⟩ | ⟨e, hfx, hd, hout⟩⟩
      · have h1 := head_none s c u hu hs.at_ hs.out rp hrp hA1.out
        rw [foldlM_step _ s _ c l h1, hq]
        exact ih (p ++ [c]) _ ⟨hs.at_, hs.out, by simp [huv, hs.used], Or.inl hA1, hs.int, hs.set⟩
          (by simpa using hroom)
      · have h1 := head_none s c u hu hs.at_ hs.out rp hrp hB1.out
        rw [foldlM_step _ s _ c l h1, hq]
        have hxr : Http3Spec.isReservedH2FrameType x.value.val = false := by
          rw [header_first] at hfx
          by_contra hn
          simp only [Bool.not_eq_false] at hn
          simp [hn] at hfx
        exact ih (p ++ [c]) _ ⟨hs.at_, hs.out, by simp [huv, hs.used],
          Or.inr ⟨x, p ++ [c], [], by simp, hxr, hB1⟩, hs.int, hs.set⟩ (by simpa using hroom)
      · have h1 := head_err s c u hu hs.at_ hs.out rp hrp e hout
        rw [foldlM_step _ s _ c l h1, foldlM_stays _ _ (byte_done _ rfl) l, hq]
        refine ⟨_, rfl, claim_refused _ _ _ ⟨_, rfl⟩ fun r rest hsplit => ?_⟩
        have hres : Http3Spec.isReservedH2FrameType x.value.val = true := by
          rw [header_first] at hfx
          by_contra hn
          simp [hn] at hfx
        rw [split_type _ _ _ hdec r rest hsplit]
        exact refused_reserved _ _ hres
    · obtain ⟨rp, hrp, hn⟩ := second_step FPI s.head x a q hB c second_total of_total
      rcases hn with hB1 | ⟨y, hdec, hw, hd, hused, ⟨hsy, t, ht, hout⟩ | ⟨e, hsy, hout⟩⟩
      · have h1 := head_none s c u hu hs.at_ hs.out rp hrp hB1.out
        rw [foldlM_step _ s _ c l h1, hq]
        exact ih (p ++ [c]) _ ⟨hs.at_, hs.out, by simp [huv, hs.used],
          Or.inr ⟨x, a, q ++ [c], by simp [hpq], hxr, hB1⟩, hs.int, hs.set⟩ (by simpa using hroom)
      · rw [header_of, ok.injEq] at ht
        subst ht
        have hlen : OneInt x.value.val → 1 ≤ y.value.val ∧ y.value.val ≤ 8 := by
          rw [header_second] at hsy
          intro ho
          by_contra hn
          simp [ho, hn] at hsy
        have h1 := head_hdr s c u hu hs.at_ hs.out rp hrp ⟨x, y⟩ hout
        obtain ⟨s1, hs1, s', hrun, hclaim⟩ := after_header s hs.int hs.set hs.out u rp (p ++ [c])
          a (q ++ [c]) (by simp [huv, hs.used]) (by simp [hpq]) ⟨x, y⟩ hB.dec hdec hxr hlen l
          (by simpa using hroom)
        rw [foldlM_step _ s _ c l (h1.trans hs1), hq]
        exact ⟨s', hrun, hclaim⟩
      · have h1 := head_err s c u hu hs.at_ hs.out rp hrp e hout
        rw [foldlM_step _ s _ c l h1, foldlM_stays _ _ (byte_done _ rfl) l, hq]
        refine ⟨_, rfl, claim_refused _ _ _ ⟨_, rfl⟩ fun r rest hsplit => ?_⟩
        have hbad : OneInt x.value.val ∧ ¬ (1 ≤ y.value.val ∧ y.value.val ≤ 8) := by
          rw [header_second] at hsy
          by_contra hn
          simp only [hn, ↓reduceIte, ok.injEq] at hsy
          cases hsy
        have hpc : p ++ [c] = a ++ (q ++ [c]) := by simp [hpq]
        rw [hpc, split_header a (q ++ [c]) l x.value.val y.value.val hB.dec hdec] at hsplit
        split at hsplit
        · cases hsplit
        · simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
          rw [← hsplit.1]
          apply refused_one _ _ hbad.1
          apply exactly_none_of_length
          rename_i hge
          simp only [List.length_take]
          omega

/-- The reader `Frame::parser()` gives is at the start of a header. -/
theorem parser_at : ∃ s, http3.Frame.parser = ok s ∧ HeadAt s [] := by
  obtain ⟨rp, hrp, hf⟩ := new_first FPI
  obtain ⟨rs, hrs, hset⟩ := Settings.parser_at
  refine ⟨{ head := rp, header := http3.FrameHeader.EMPTY, integer := quic.varint.Integer.EMPTY, id := quic.varint.VarInt.EMPTY, settings := rs, «at» := .Header, used := 0#usize, body := 0#usize, start := 0#usize, left := 0#u64, out := none },
    ?_, ⟨rfl, rfl, rfl, Or.inl hf, empty_on, hset⟩⟩
  simp only [http3.Frame.parser, http3.FrameHeader.parser, hrp, default_eq, hrs, bind_ok]

#print axioms Http3Rfc.Frame.head_run

end Http3Rfc.Frame
