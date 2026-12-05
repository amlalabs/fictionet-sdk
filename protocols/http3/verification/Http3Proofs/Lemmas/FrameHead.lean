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

/-- Second-varint phase of a frame header reader. -/
structure HeadSecond (rp : http3.ReadPair http3.FrameHeader) (p : List U8) where
  x : quic.varint.VarInt
  a : List U8
  q : List U8
  split : p = a ++ q
  not_reserved : Http3Spec.isReservedH2FrameType x.value.val = false
  second : PairSecond rp x a q

/-- Reading a frame header: `p` is its octets so far. -/
structure HeadAt (s : http3.ReadFrame) (p : List U8) : Prop where
  at_ : s.at = .Header
  out : s.out = none
  used : s.used.val = p.length
  head : PairFirst s.head p ∨ Nonempty (HeadSecond s.head p)
  int : IntOn s.integer []
  set : SetAt s.settings [] [] []

theorem accepted_append (x more : List U8) (t : Nat) (P : Http3Spec.Bytes) (f : http3.Frame)
    (hs : t ≠ 984832 → t ≠ 984833 → SpansWithin f x.length) (h : Accepted x t P f) :
    Accepted (x ++ more) t P f := by
  intro h1 h2
  obtain ⟨ad⟩ := h h1 h2
  exact ⟨{
    must_nil := ad.must_nil
    may_nil := ad.may_nil
    kind_eq := ad.kind_eq
    len_eq := ad.len_eq
    spec_frame := ad.spec_frame
    frame_eq := ad.frame_eq
    means := means_append x more f ad.spec_frame P (hs h1 h2) ad.means
  }⟩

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

/-- Outcome after a complete frame header has been settled and the remaining octets run. -/
structure AfterHeaderOut (s : http3.ReadFrame) (u : Usize) (rp : http3.ReadPair http3.FrameHeader)
    (H : http3.FrameHeader) (hdr l : List U8) where
  s1 : http3.ReadFrame
  begin_eq : (do
      let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
      http3.ReadFrame.settle s2 o) = ok s1
  s' : http3.ReadFrame
  run_eq : l.foldlM frByte s1 = ok s'
  claim : FrameClaim (hdr ++ l) s'

/-- What follows a whole frame header that the header reader passes. -/
theorem after_header (s : http3.ReadFrame) (hint : IntOn s.integer []) (hset : SetAt s.settings [] [] [])
    (ho : s.out = none) (u : Usize) (rp : http3.ReadPair http3.FrameHeader) (hdr a b : List U8)
    (hu : u.val = hdr.length) (hab : hdr = a ++ b) (H : http3.FrameHeader)
    (ha : Wire.Varint.decode (octs a) = some (H.kind.value.val, []))
    (hb : Wire.Varint.decode (octs b) = some (H.length.value.val, []))
    (hnr : Http3Spec.isReservedH2FrameType H.kind.value.val = false)
    (hlen : OneInt H.kind.value.val → 1 ≤ H.length.value.val ∧ H.length.value.val ≤ 8)
    (l : List U8) (hroom : (hdr ++ l).length < Usize.max) :
    Nonempty (AfterHeaderOut s u rp H hdr l) := by
  have hsplit := split_header a b l H.kind.value.val H.length.value.val ha hb
  rw [← hab] at hsplit
  have hane : a ≠ [] := by
    intro e; subst e; simp [Wire.Varint.decode] at ha
  have hhdr : 0 < hdr.length := by
    rw [hab]; simp; have := List.length_pos_iff.mpr hane; omega
  obtain ⟨b1, b2, b3, b4⟩ := begin_eq { s with head := { rp with out := none }, used := u } H
  by_cases hov : OverLimit H.kind.value.val H.length.value.val
  · have ⟨s1, hbeg, hdone, hout⟩ : ∃ s1, (do
        let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
        http3.ReadFrame.settle s2 o) = ok s1 ∧ s1.at = .Done ∧ s1.out = some (.Err .Limit) := by
      rw [b1 hov]
      simp only [bind_ok, uncurry_apply_pair, settle_err]
      exact ⟨_, rfl, rfl, rfl⟩
    refine ⟨{
      s1 := s1, begin_eq := hbeg, s' := s1, run_eq := foldlM_stays _ _ (byte_done _ hdone) l,
      claim := claim_refused _ _ _ ⟨_, hout⟩ ?_ }⟩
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
    · have ⟨s1, hbeg, hdone, hout⟩ : ∃ s1, (do
          let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
          http3.ReadFrame.settle s2 o) = ok s1 ∧ s1.at = .Done ∧ s1.out = some (.Err .Length) := by
        rw [b3 hov hz hid]
        simp only [bind_ok, uncurry_apply_pair, settle_err]
        exact ⟨_, rfl, rfl, rfl⟩
      refine ⟨{
        s1 := s1, begin_eq := hbeg, s' := s1, run_eq := foldlM_stays _ _ (byte_done _ hdone) l,
        claim := claim_refused _ _ _ ⟨_, hout⟩ ?_ }⟩
      intro r rest hs
      rw [hsplit, hz] at hs
      simp only [Nat.not_lt_zero, ↓reduceIte, List.take_zero, Option.some.injEq,
        Prod.mk.injEq] at hs
      rw [← hs.1]
      rcases oneInt_cases _ hid with hone | h5 | hp
      · have := (hlen hone).1; omega
      · rw [h5]; exact refused_push _ rfl
      · exact refused_priority _ _ hp
    · have hcls : H.kind.value.val = 4 ∨ H.kind.value.val = 0 ∨ H.kind.value.val = 1 ∨
          Unknown H.kind.value.val := by
        by_cases h4 : H.kind.value.val = 4
        · exact Or.inl h4
        · exact Or.inr (bytes_class _ hid h4 hnr)
      rcases hcls with h4 | hspan
      · have hk : (begun { s with head := { rp with out := none }, used := u } H).header.kind.value.val = 4 := by
          simp [begun, h4]
        have hov2 : (begun { s with head := { rp with out := none }, used := u } H).body.val +
            (begun { s with head := { rp with out := none }, used := u } H).settings.used.val ≤ Usize.max := by
          simp only [begun, hset.used]; simp at hroom; simp; omega
        obtain ⟨sf⟩ :=
          finish_settings_whole _ hk [] [] (by simpa [begun] using hset) hov2
        let s1 : http3.ReadFrame := { sf.S' with
          «at» := .Done
          out := some (.Ok (.Last { http3.Frame.EMPTY with
            header := (begun { s with head := { rp with out := none }, used := u } H).header
            payload := .Settings { http3.Settings.EMPTY with entries := { http3.SettingList.EMPTY with
              span := sf.sp
              count := (begun { s with head := { rp with out := none }, used := u } H).settings.count } } })) }
        have hbeg : (do
            let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
            http3.ReadFrame.settle s2 o) = ok s1 := by
          rw [b4 hov hz hid, sf.fin_eq]
          simp only [bind_ok, uncurry_apply_pair, settle_some]
          rfl
        refine ⟨{
          s1 := s1, begin_eq := hbeg, s' := s1, run_eq := foldlM_stays _ _ (byte_done _ rfl) l,
          claim := ?_ }⟩
        unfold FrameClaim
        rw [hsplit, hz]
        simp only [Nat.not_lt_zero, ↓reduceIte, List.take_zero, List.drop_zero, s1]
        refine ⟨fun _ _ => ⟨by simp [sf.used_eq, begun, hu], fun _ _ => ?_⟩,
          fun hp => absurd hp (by omega)⟩
        have hset0 := set_end_whole _ [] [] hset
        rw [h4]
        have hchk := check_settings _ [] (by simpa using hset0.2) (by simp) (by simp)
        exact ⟨{
          must_nil := by simp only [octs, List.map_nil]; rw [hchk]
          may_nil := by simp only [octs, List.map_nil]; rw [hchk]
          kind_eq := by simp [begun, h4]
          len_eq := by simp [begun, hz]
          spec_frame := .settings []
          frame_eq := by simp only [octs, List.map_nil]; rw [hchk]
          means := by
            simp only [Means]
            refine ⟨?_, by simp [begun, hset.count]⟩
            have h1 := sf.start_eq
            have h2 := sf.end_eq
            simp only [seg, begun] at h1 h2 ⊢
            rw [h2, h1, hset.used]
            simp
        }⟩
      · have hk : (begun { s with head := { rp with out := none }, used := u } H).header.kind.value.val = 0 ∨
            (begun { s with head := { rp with out := none }, used := u } H).header.kind.value.val = 1 ∨
            Unknown (begun { s with head := { rp with out := none }, used := u } H).header.kind.value.val := by
          simpa [begun] using hspan
        let sB := begun { s with head := { rp with out := none }, used := u } H
        let s1 : http3.ReadFrame := { sB with
          «at» := .Done
          out := some (.Ok (.Last { http3.Frame.EMPTY with
            header := sB.header
            payload := spanned sB.header.kind.value.val
              { fictionet_codec.parse.Span.EMPTY with start := sB.start, «end» := sB.used } })) }
        have hbeg : (do
            let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
            http3.ReadFrame.settle s2 o) = ok s1 := by
          rw [b4 hov hz hid, finish_spanned _ hk]
          simp only [bind_ok, uncurry_apply_pair, settle_some]
          rfl
        refine ⟨{
          s1 := s1, begin_eq := hbeg, s' := s1, run_eq := foldlM_stays _ _ (byte_done _ rfl) l,
          claim := ?_ }⟩
        unfold FrameClaim
        rw [hsplit, hz]
        simp only [Nat.not_lt_zero, ↓reduceIte, List.take_zero, List.drop_zero, s1, sB]
        have hnp : H.kind.value.val ≠ 984832 ∧ H.kind.value.val ≠ 984833 := by
          rcases hspan with h | h | ⟨-, -, h1, h2⟩ <;> omega
        refine ⟨fun _ _ => ⟨by simp [begun, hu], fun _ _ => ?_⟩, fun hp => absurd hp (by omega)⟩
        have hseg : seg (hdr ++ l) { fictionet_codec.parse.Span.EMPTY with start := u, «end» := u } = [] := by
          simp [seg]
        rcases hspan with h0 | h1 | hun
        · rw [h0]
          exact ⟨{
            must_nil := by simp only [octs, List.map_nil]; rw [check_data]
            may_nil := by simp only [octs, List.map_nil]; rw [check_data]
            kind_eq := by simp [begun, h0]
            len_eq := by simp [begun, hz]
            spec_frame := .data []
            frame_eq := by simp only [octs, List.map_nil]; rw [check_data]
            means := by simp only [Means, begun, spanned, h0, ↓reduceIte]; exact hseg.symm
          }⟩
        · rw [h1]
          exact ⟨{
            must_nil := by simp only [octs, List.map_nil]; rw [check_headers]
            may_nil := by simp only [octs, List.map_nil]; rw [check_headers]
            kind_eq := by simp [begun, h1]
            len_eq := by simp [begun, hz]
            spec_frame := .headers []
            frame_eq := by simp only [octs, List.map_nil]; rw [check_headers]
            means := by simp only [Means, begun, spanned, h1, ↓reduceIte]; exact hseg.symm
          }⟩
        · have hchk := check_unknown H.kind.value.val [] hun
          have h0 : H.kind.value.val ≠ 0 := by have := hun.1; omega
          have h1 : H.kind.value.val ≠ 1 := by have := hun.1; omega
          exact ⟨{
            must_nil := by simp only [octs, List.map_nil]; rw [hchk]
            may_nil := by simp only [octs, List.map_nil]; rw [hchk]
            kind_eq := by simp [begun]
            len_eq := by simp [begun, hz]
            spec_frame := .unknown H.kind.value.val []
            frame_eq := by simp only [octs, List.map_nil]; rw [hchk]
            means := by simp only [Means, begun, spanned, h0, h1, ↓reduceIte]; exact hseg.symm
          }⟩
  · have hbeg : (do
        let (o, s2) ← http3.ReadFrame.begin { s with head := { rp with out := none }, used := u } H
        http3.ReadFrame.settle s2 o) =
        ok (begun { s with head := { rp with out := none }, used := u } H) := by
      rw [b2 hov hz]
      simp only [bind_ok, uncurry_apply_pair, settle_none]
    have hbody : Body (begun { s with head := { rp with out := none }, used := u } H) H hdr [] := {
      header := rfl
      used := by simp [begun, hu]
      body := by simp [begun, hu]
      left := by simp [begun]
      short := by simp; omega
      out := ho
      notres := hnr
      lenok := hlen
      setlim := fun h4 => by simp [OverLimit, h4] at hov; omega
      phase := by
        by_cases hid : IdType H.kind.value.val
        · exact .id (by simp [begun, atOf, hid]) hid hint (by simp [begun, hu])
        · by_cases h4 : H.kind.value.val = 4
          · exact .settings (by simp [begun, atOf, h4]; decide) h4 [] [] [] rfl hset
          · exact .bytes (by simp [begun, atOf, hid, h4]) hid h4 (by simp [begun, hu])
    }
    obtain ⟨s', hrun, hout⟩ := body_run H hdr l [] _ hbody (by simp at hroom ⊢; omega)
    refine ⟨{ s1 := _, begin_eq := hbeg, s' := s', run_eq := hrun, claim := ?_ }⟩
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
      obtain ⟨hd, ⟨e, he, href⟩ | hbd⟩ := hout
      · exact ⟨fun _ _ => by simp only [he]; exact href, fun _ => Or.inl ⟨e, he⟩⟩
      cases hbd with
      | intro bd =>
      refine ⟨fun h1 h2 => ?_, fun hp => Or.inr ⟨bd.frame, bd.out_eq, ?_, ?_⟩⟩
      · simp only [bd.out_eq]
        refine ⟨?_, ?_⟩
        · rw [bd.used_eq, ← List.take_append_drop H.length.value.val l]
          rw [← List.append_assoc, List.drop_left' (by simp; omega)]
          simp [List.map_drop]
        · have := accepted_append (hdr ++ l.take H.length.value.val) (l.drop H.length.value.val) _ _ bd.frame
            (fun h1 h2 => by
              rw [show (hdr ++ l.take H.length.value.val).length = hdr.length + H.length.value.val by
                simp; omega]
              exact bd.spans_within h1 h2) (by simpa using bd.accepted)
          rw [List.append_assoc, List.take_append_drop] at this
          simpa [octs, List.map_take] using this
      · rw [bd.used_eq, ← List.take_append_drop H.length.value.val l]
        rw [← List.append_assoc, List.drop_left' (by simp; omega)]
        simp [List.map_drop]
      · have := priMeans_append (hdr ++ l.take H.length.value.val) (l.drop H.length.value.val) _ _ bd.frame
          (by simpa using bd.pri_ok hp)
        rw [List.append_assoc, List.take_append_drop] at this
        simpa [octs, List.map_take] using this

theorem head_short (s : http3.ReadFrame) (p : List U8) (hs : HeadAt s p) :
    Http3Spec.splitFrame (octs p) = none ∧ p.length < 16 := by
  rcases hs.head with hA | hsec
  · exact ⟨split_cut_type p (intOn_short hA.int).1, by have := (intOn_short hA.int).2; omega⟩
  · obtain ⟨hsec⟩ := hsec
    refine ⟨by rw [hsec.split]; exact split_cut_length hsec.a hsec.q _ hsec.second.dec (intOn_short hsec.second.int).1, ?_⟩
    have := (intOn_short hsec.second.int).2
    have := Pair.dec_length hsec.a _ hsec.second.dec
    rw [hsec.split]; simp; omega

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
    rcases hs.head with hA | hsec
    · obtain ⟨rp, hrp, hn⟩ := first_step FPI s.head p hA c first_total
      rcases hn with hA1 | fd
      · have h1 := head_none s c u hu hs.at_ hs.out rp hrp hA1.out
        rw [foldlM_step _ s _ c l h1, hq]
        exact ih (p ++ [c]) _ {
          at_ := hs.at_, out := hs.out, used := by simp [huv, hs.used],
          head := Or.inl hA1, int := hs.int, set := hs.set
        } (by simpa using hroom)
      · obtain ⟨fd⟩ := fd
        rcases fd.outcome with ⟨hfx, hB1⟩ | ⟨e, hfx, hd, hout⟩
        · have h1 := head_none s c u hu hs.at_ hs.out rp hrp hB1.out
          rw [foldlM_step _ s _ c l h1, hq]
          have hxr : Http3Spec.isReservedH2FrameType fd.x.value.val = false := by
            rw [header_first] at hfx
            by_contra hn
            simp only [Bool.not_eq_false] at hn
            simp [hn] at hfx
          exact ih (p ++ [c]) _ {
            at_ := hs.at_, out := hs.out, used := by simp [huv, hs.used],
            head := Or.inr ⟨{
              x := fd.x, a := p ++ [c], q := [], split := by simp,
              not_reserved := hxr, second := hB1 }⟩,
            int := hs.int, set := hs.set
          } (by simpa using hroom)
        · have h1 := head_err s c u hu hs.at_ hs.out rp hrp e hout
          rw [foldlM_step _ s _ c l h1, foldlM_stays _ _ (byte_done _ rfl) l, hq]
          refine ⟨_, rfl, claim_refused _ _ _ ⟨_, rfl⟩ fun r rest hsplit => ?_⟩
          have hres : Http3Spec.isReservedH2FrameType fd.x.value.val = true := by
            rw [header_first] at hfx
            by_contra hn
            simp [hn] at hfx
          rw [split_type _ _ _ fd.dec r rest hsplit]
          exact refused_reserved _ _ hres
    · obtain ⟨hsec⟩ := hsec
      obtain ⟨rp, hrp, hn⟩ := second_step FPI s.head hsec.x hsec.a hsec.q hsec.second c second_total of_total
      rcases hn with hB1 | sd
      · have h1 := head_none s c u hu hs.at_ hs.out rp hrp hB1.out
        rw [foldlM_step _ s _ c l h1, hq]
        exact ih (p ++ [c]) _ {
          at_ := hs.at_, out := hs.out, used := by simp [huv, hs.used],
          head := Or.inr ⟨{
            x := hsec.x, a := hsec.a, q := hsec.q ++ [c], split := by simp [hsec.split],
            not_reserved := hsec.not_reserved, second := hB1 }⟩,
          int := hs.int, set := hs.set
        } (by simpa using hroom)
      · obtain ⟨sd⟩ := sd
        rcases sd.outcome with ⟨hsy, t, ht, hout⟩ | ⟨e, hsy, hout⟩
        · rw [header_of, ok.injEq] at ht
          subst ht
          have hlen : OneInt hsec.x.value.val → 1 ≤ sd.y.value.val ∧ sd.y.value.val ≤ 8 := by
            rw [header_second] at hsy
            intro ho
            by_contra hn
            simp [ho, hn] at hsy
          let hdrVal : http3.FrameHeader := { http3.FrameHeader.EMPTY with kind := hsec.x, length := sd.y }
          have h1 := head_hdr s c u hu hs.at_ hs.out rp hrp hdrVal hout
          obtain ⟨ah⟩ := after_header s hs.int hs.set hs.out u rp (p ++ [c])
            hsec.a (hsec.q ++ [c]) (by simp [huv, hs.used]) (by simp [hsec.split]) hdrVal
            hsec.second.dec sd.dec hsec.not_reserved hlen l (by simpa using hroom)
          rw [foldlM_step _ s _ c l (h1.trans ah.begin_eq), hq]
          exact ⟨ah.s', ah.run_eq, ah.claim⟩
        · have h1 := head_err s c u hu hs.at_ hs.out rp hrp e hout
          rw [foldlM_step _ s _ c l h1, foldlM_stays _ _ (byte_done _ rfl) l, hq]
          refine ⟨_, rfl, claim_refused _ _ _ ⟨_, rfl⟩ fun r rest hsplit => ?_⟩
          have hbad : OneInt hsec.x.value.val ∧ ¬ (1 ≤ sd.y.value.val ∧ sd.y.value.val ≤ 8) := by
            rw [header_second] at hsy
            by_contra hn
            simp only [hn, ↓reduceIte, ok.injEq] at hsy
            cases hsy
          have hpc : p ++ [c] = hsec.a ++ (hsec.q ++ [c]) := by simp [hsec.split]
          rw [hpc, split_header hsec.a (hsec.q ++ [c]) l hsec.x.value.val sd.y.value.val
            hsec.second.dec sd.dec] at hsplit
          split at hsplit
          · cases hsplit
          · simp only [Option.some.injEq, Prod.mk.injEq] at hsplit
            rw [← hsplit.1]
            apply refused_one _ _ hbad.1
            apply exactly_none_of_length
            rename_i hge
            simp only [List.length_take]
            omega

theorem headAt_of_fresh {s : http3.ReadFrame} (hf : FrameFresh s) : HeadAt s [] :=
  {
    at_ := hf.at_header
    out := hf.out_none
    used := hf.used_zero
    head := Or.inl hf.head_first
    int := hf.int_fresh
    set := setAt_of_fresh hf.set_fresh
  }

/-- The reader `Frame::parser()` gives is at the start of a header. -/
theorem parser_at : ∃ s, http3.Frame.parser = ok s ∧ HeadAt s [] := by
  obtain ⟨s, hs, hf⟩ := frame_parser_eff
  exact ⟨s, hs, headAt_of_fresh hf⟩

/-- `ReadFrame::reset` gives a reader at the start of a frame header, from any state. -/
theorem reset_at (s : http3.ReadFrame) :
    ∃ s0, http3.ReadFrame.Insts.Fictionet_codecParseParseFrameError.reset s = ok s0 ∧
      HeadAt s0 [] := by
  obtain ⟨s0, hs0, hf⟩ := frame_reset_eff s
  exact ⟨s0, hs0, headAt_of_fresh hf⟩

#print axioms Http3Rfc.Frame.head_run

end Http3Rfc.Frame
