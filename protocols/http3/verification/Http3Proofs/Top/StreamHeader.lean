import Http3Proofs.Lemmas.Common
import Http3.Facts.ProtoSpec

set_option autoImplicit false

/-! # The unidirectional stream header (RFC 9114 section 6.2)

`ReadStreamHeader`, octet by octet, against the spec's reading of a stream
header: the stream type is one variable-length integer
(`Http3Spec.decodeVarint`), and a push stream (`StreamType.push`) then has
its push ID, another one (sections 6.2 and 6.2.2).

`stream_header_rfc`: after any octets, the reader gives the header the spec
reads from them, having taken exactly its octets, or nothing while the
octets end inside the header. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.StreamHeader

/-- One octet to the stream header reader. -/
noncomputable abbrev shByte := http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte

/-- Reading the stream type: `p` is its octets so far. -/
structure KindAt (s : http3.ReadStreamHeader) (p : List U8) : Prop where
  int : IntOn s.integer p
  kind : s.kind = none
  used : s.used.val = p.length
  done : s.done = false
  out : s.out = none

/-- Reading the push ID of a push stream, whose type took the octets `a`:
`q` is the push ID's octets so far. -/
structure PushAt (s : http3.ReadStreamHeader) (a q : List U8) : Prop where
  int : IntOn s.integer q
  kind : ∃ k : quic.varint.VarInt, s.kind = some k ∧ k.value.val = 1
  typ : Wire.Varint.decode (octs a) = some (1, [])
  used : s.used.val = a.length + q.length
  done : s.done = false
  out : s.out = none

theorem full_open (s : http3.ReadStreamHeader) (hd : s.done = false) (ho : s.out = none) :
    http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  simp [http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.full, hd, ho,
    core.option.Option.is_some]

theorem byte_given (s : http3.ReadStreamHeader) (hd : s.done = true) (b : U8) :
    shByte s b = ok s := by
  simp [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte,
    http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.full, hd]

/-- One octet of the stream type. -/
theorem kind_step (s : http3.ReadStreamHeader) (p : List U8) (hs : KindAt s p) (c : U8) :
    ∃ s', shByte s c = ok s' ∧
      (KindAt s' (p ++ [c]) ∨ PushAt s' (p ++ [c]) [] ∨
       ∃ v : quic.varint.VarInt, s'.done = true ∧ s'.out = some (.Ok (.Last ⟨v, none⟩)) ∧
         Wire.Varint.decode (octs (p ++ [c])) = some (v.value.val, []) ∧ v.value.val ≠ 1 ∧
         s'.used.val = (p ++ [c]).length) := by
  have hp := (intOn_short hs.int).2
  obtain ⟨m, hm, hmv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  obtain ⟨i, hi, hn⟩ := int_step s.integer p hs.int c
  have hfull := full_open s hs.done hs.out
  rcases hn with ⟨hon, hout⟩ | ⟨v, hout, hdec, hw⟩
  · refine ⟨{ s with integer := { i with out := none }, used := m }, ?_, Or.inl ⟨?_, hs.kind,
      by simp [hmv, hs.used], hs.done, hs.out⟩⟩
    · simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadStreamHeader.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_none,
        uncurry_apply_pair]
    · rw [clear_out i hout]; exact hon
  · by_cases h1 : v.value = 1#u64
    · refine ⟨{ s with integer := quic.varint.Integer.EMPTY, kind := some v, used := m }, ?_,
        Or.inr (Or.inl ⟨empty_on, ⟨v, rfl, by rw [h1]; rfl⟩, ?_, by simp [hmv, hs.used],
          hs.done, hs.out⟩)⟩
      · simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte, hfull,
          Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadStreamHeader.advance_byte, lift, hm,
          core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_last,
          uncurry_apply_pair, hs.kind, h1, reset_eq]
      · rw [hdec, h1]; rfl
    · refine ⟨{ s with integer := { i with out := none }, used := m, done := true, out := some (.Ok (.Last ⟨v, none⟩)) },
        ?_, Or.inr (Or.inr ⟨v, rfl, rfl, hdec, ?_, by simp [hmv, hs.used]⟩)⟩
      · simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte, hfull,
          Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadStreamHeader.advance_byte, lift, hm,
          core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_last,
          uncurry_apply_pair, hs.kind, h1, reset_eq]
      · intro e; exact h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))

/-- One octet of the push ID. -/
theorem push_step (s : http3.ReadStreamHeader) (a q : List U8) (hs : PushAt s a q) (c : U8) :
    ∃ s', shByte s c = ok s' ∧
      (PushAt s' a (q ++ [c]) ∨
       ∃ k v : quic.varint.VarInt, k.value.val = 1 ∧ s'.done = true ∧
         s'.out = some (.Ok (.Last ⟨k, some v⟩)) ∧
         Wire.Varint.decode (octs (q ++ [c])) = some (v.value.val, []) ∧
         s'.used.val = a.length + (q ++ [c]).length) := by
  have hp := (intOn_short hs.int).2
  have ha : a.length ≤ 8 := by
    obtain ⟨b, t, rest, hl, hw, -, hr⟩ := decode_cases a 1 [] hs.typ
    have := widthOf_le b
    cases rest with
    | nil => rw [hl]; simp; omega
    | cons _ _ => simp at hr
  obtain ⟨m, hm, hmv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  obtain ⟨i, hi, hn⟩ := int_step s.integer q hs.int c
  have hfull := full_open s hs.done hs.out
  obtain ⟨k, hk, hk1⟩ := hs.kind
  rcases hn with ⟨hon, hout⟩ | ⟨v, hout, hdec, hw⟩
  · refine ⟨{ s with integer := { i with out := none }, used := m }, ?_, Or.inl ⟨?_, ⟨k, hk, hk1⟩,
      hs.typ, by simp [hmv, hs.used]; omega, hs.done, hs.out⟩⟩
    · simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte, hfull,
        Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadStreamHeader.advance_byte, lift, hm,
        core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_none,
        uncurry_apply_pair]
    · rw [clear_out i hout]; exact hon
  · refine ⟨{ s with integer := { i with out := none }, used := m, done := true, out := some (.Ok (.Last ⟨k, some v⟩)) },
      ?_, Or.inr ⟨k, v, hk1, rfl, rfl, hdec, by simp [hmv, hs.used]; omega⟩⟩
    simp only [shByte, http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte, hfull,
      Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadStreamHeader.advance_byte, lift, hm,
      core.option.Option.ok_or, Library.result_branch_ok, hi, int_next_eq, hout, found_last,
      uncurry_apply_pair, hk]

/-- The push ID read from the octets after the push type `a`. -/
def PushOutcome (a : List U8) (s : http3.ReadStreamHeader) (q : List U8) : Prop :=
  match Wire.Varint.decode (octs q) with
  | none => s.out = none
  | some (id, r2) => ∃ h p, s.out = some (.Ok (.Last h)) ∧ h.kind.value.val = 1 ∧
      h.push_id = some p ∧ p.value.val = id ∧ octs ((a ++ q).drop s.used.val) = r2

theorem run_push (a : List U8) (l : List U8) : ∀ (q : List U8) (s : http3.ReadStreamHeader),
    PushAt s a q → ∃ s', l.foldlM shByte s = ok s' ∧ PushOutcome a s' (q ++ l) := by
  induction l with
  | nil =>
    intro q s hs
    refine ⟨s, rfl, ?_⟩
    simp only [PushOutcome, List.append_nil, (intOn_short hs.int).1]
    exact hs.out
  | cons c l ih =>
    intro q s hs
    obtain ⟨s1, h1, hn⟩ := push_step s a q hs c
    rw [foldlM_step _ s s1 c l h1]
    rcases hn with hat | ⟨k, v, hk1, hd, hout, hdec, hused⟩
    · obtain ⟨s', h', ho⟩ := ih (q ++ [c]) s1 hat
      exact ⟨s', h', by simpa using ho⟩
    · refine ⟨s1, foldlM_stays _ s1 (byte_given s1 hd) l, ?_⟩
      have hd2 := Wire.Varint.decode_append hdec (octs l)
      rw [← octs_append] at hd2
      have hq : q ++ c :: l = q ++ [c] ++ l := by simp
      simp only [PushOutcome, hq, hd2, List.nil_append]
      refine ⟨⟨k, some v⟩, v, hout, hk1, rfl, rfl, ?_⟩
      rw [hused, show a ++ (q ++ [c] ++ l) = (a ++ (q ++ [c])) ++ l by simp,
        show a.length + (q ++ [c]).length = (a ++ (q ++ [c])).length by simp, List.drop_left]

/-- The stream header read from the octets `p ++ l`. -/
def KindOutcome (s : http3.ReadStreamHeader) (input : List U8) : Prop :=
  match Wire.Varint.decode (octs input) with
  | none => s.out = none
  | some (t, r1) =>
    if t = 1 then
      match Wire.Varint.decode r1 with
      | none => s.out = none
      | some (id, r2) => ∃ h p, s.out = some (.Ok (.Last h)) ∧ h.kind.value.val = t ∧
          h.push_id = some p ∧ p.value.val = id ∧ octs (input.drop s.used.val) = r2
    else ∃ h, s.out = some (.Ok (.Last h)) ∧ h.kind.value.val = t ∧ h.push_id = none ∧
      octs (input.drop s.used.val) = r1

theorem run_kind (l : List U8) : ∀ (p : List U8) (s : http3.ReadStreamHeader),
    KindAt s p → ∃ s', l.foldlM shByte s = ok s' ∧ KindOutcome s' (p ++ l) := by
  induction l with
  | nil =>
    intro p s hs
    refine ⟨s, rfl, ?_⟩
    simp only [KindOutcome, List.append_nil, (intOn_short hs.int).1]
    exact hs.out
  | cons c l ih =>
    intro p s hs
    obtain ⟨s1, h1, hn⟩ := kind_step s p hs c
    rw [foldlM_step _ s s1 c l h1]
    have hq : p ++ c :: l = p ++ [c] ++ l := by simp
    rcases hn with hat | hpush | ⟨v, hd, hout, hdec, hv1, hused⟩
    · obtain ⟨s', h', ho⟩ := ih (p ++ [c]) s1 hat
      exact ⟨s', h', by rw [hq]; exact ho⟩
    · obtain ⟨s', h', ho⟩ := run_push (p ++ [c]) l [] s1 hpush
      refine ⟨s', h', ?_⟩
      have hd2 := Wire.Varint.decode_append hpush.typ (octs l)
      rw [← octs_append] at hd2
      simp only [KindOutcome, hq, hd2, List.nil_append, ↓reduceIte]
      simp only [PushOutcome, List.nil_append] at ho
      exact ho
    · refine ⟨s1, foldlM_stays _ s1 (byte_given s1 hd) l, ?_⟩
      have hd2 := Wire.Varint.decode_append hdec (octs l)
      rw [← octs_append] at hd2
      simp only [KindOutcome, hq, hd2, List.nil_append, hv1, ↓reduceIte]
      refine ⟨⟨v, none⟩, hout, rfl, rfl, ?_⟩
      rw [hused, drop_len_append]

theorem parser_at :
    ∃ s, http3.StreamHeader.parser = ok s ∧ KindAt s [] := by
  refine ⟨{ integer := quic.varint.Integer.EMPTY, kind := none, used := 0#usize, done := false, out := none },
    ?_, ⟨empty_on, rfl, rfl, rfl, rfl⟩⟩
  unfold http3.StreamHeader.parser http3.ReadStreamHeader.EMPTY
  rw [parser_eq, bind_ok]

end Http3Rfc.StreamHeader

namespace Http3Rfc

/-- An octet as the specs read it. -/
local notation "OCTS" l => List.map (fun b : U8 => UInt8.ofBitVec (UScalar.bv b)) l

/-- Sections 6.2 and 6.2.2. After any octets, the stream header reader gives
the stream type `Http3Spec.decodeVarint` reads from them and, for a push
stream (`StreamType.push`), the push ID read after it, and it leaves exactly
the octets after the header; while the octets end inside the header, it
gives nothing. It never refuses: every octet string starts a stream header
or is the start of one. -/
theorem stream_header_rfc (input : List U8) :
    ∃ s o s', (do
        let p ← http3.StreamHeader.parser
        input.foldlM http3.ReadStreamHeader.Insts.Fictionet_codecParseBytewise.byte p) = ok s ∧
      http3.ReadStreamHeader.Insts.Fictionet_codecMachineSourceResultFedStreamHeaderFlaw.next s =
        ok (o, s') ∧
      match Http3Spec.decodeVarint (OCTS input) with
      | none => o = none
      | some (t, r1) =>
        if t = Http3Spec.StreamType.push then
          match Http3Spec.decodeVarint r1 with
          | none => o = none
          | some (id, r2) => ∃ h p, o = some (.Ok (.Last h)) ∧ h.kind.value.val = t ∧
              h.push_id = some p ∧ p.value.val = id ∧ (OCTS (input.drop s.used.val)) = r2
        else ∃ h, o = some (.Ok (.Last h)) ∧ h.kind.value.val = t ∧ h.push_id = none ∧
          (OCTS (input.drop s.used.val)) = r1 := by
  obtain ⟨s0, hs0, hat⟩ := StreamHeader.parser_at
  obtain ⟨s, hrun, hout⟩ := StreamHeader.run_kind input [] s0 hat
  refine ⟨s, s.out, { s with out := none }, by rw [hs0, bind_ok]; exact hrun, rfl, ?_⟩
  rw [List.nil_append] at hout
  exact hout

end Http3Rfc
