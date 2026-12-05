import Http3Proofs.Effect.StreamHeader
import Http3.Facts.ProtoSpec

set_option autoImplicit false

/-! # The unidirectional stream header (RFC 9114 section 6.2)

`ReadStreamHeader`, octet by octet, against the spec's reading of a stream
header: the stream type is one variable-length integer
(`Http3Spec.decodeVarint`), and a push stream (`StreamType.push`) then has
its push ID, another one (sections 6.2 and 6.2.2). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire

namespace Http3Rfc.StreamHeader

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

/-- Outcome of completing a non-push stream header. -/
structure KindDone (s' : http3.ReadStreamHeader) (p : List U8) (c : U8) where
  v : quic.varint.VarInt
  done : s'.done = true
  out_eq : s'.out = some (.Ok (.Last { http3.StreamHeader.EMPTY with kind := v, push_id := none }))
  dec_eq : Wire.Varint.decode (octs (p ++ [c])) = some (v.value.val, [])
  ne_push : v.value.val ≠ 1
  used_eq : s'.used.val = (p ++ [c]).length

/-- Outcome after one octet of the stream type. -/
inductive KindStepOut (s' : http3.ReadStreamHeader) (p : List U8) (c : U8) : Prop where
  | kind (h : KindAt s' (p ++ [c]))
  | push (h : PushAt s' (p ++ [c]) [])
  | done (h : KindDone s' p c)

/-- One octet of the stream type. -/
theorem kind_step (s : http3.ReadStreamHeader) (p : List U8) (hs : KindAt s p) (c : U8) :
    ∃ s', shByte s c = ok s' ∧ KindStepOut s' p c := by
  have hp := (intOn_short hs.int).2
  obtain ⟨m, hm, hmv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  obtain ⟨i, hi, hn⟩ := int_step s.integer p hs.int c
  cases hn with
  | inl h =>
    refine ⟨{ s with integer := { i with out := none }, used := m },
      sh_advance_none s c m hm hs.done hs.out i hi h.2,
      .kind {
        int := by rw [clear_out i h.2]; exact h.1, kind := hs.kind,
        used := by simp [hmv, hs.used], done := hs.done, out := hs.out }⟩
  | inr h =>
    obtain ⟨idn⟩ := h
    let v := idn.varint
    by_cases h1 : v.value = 1#u64
    · refine ⟨{ s with integer := quic.varint.Integer.EMPTY, kind := some v, used := m },
        sh_advance_kind_push s c m hm hs.done hs.out hs.kind i hi v idn.out_eq h1,
        .push {
          int := empty_on
          kind := ⟨v, rfl, by rw [h1]; rfl⟩
          typ := by have hdec := idn.dec_eq; rw [hdec, h1]; rfl
          used := by simp [hmv, hs.used]
          done := hs.done
          out := hs.out
        }⟩
    · refine ⟨_, sh_advance_kind_other s c m hm hs.done hs.out hs.kind i hi v idn.out_eq h1,
        .done {
          v := v
          done := rfl
          out_eq := rfl
          dec_eq := idn.dec_eq
          ne_push := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          used_eq := by simp [hmv, hs.used]
        }⟩

/-- Outcome of completing a push stream header. -/
structure PushDone (s' : http3.ReadStreamHeader) (a q : List U8) (c : U8) where
  k : quic.varint.VarInt
  v : quic.varint.VarInt
  kind_eq : k.value.val = 1
  done : s'.done = true
  out_eq : s'.out = some (.Ok (.Last { http3.StreamHeader.EMPTY with kind := k, push_id := some v }))
  dec_eq : Wire.Varint.decode (octs (q ++ [c])) = some (v.value.val, [])
  used_eq : s'.used.val = a.length + (q ++ [c]).length

/-- One octet of the push ID. -/
theorem push_step (s : http3.ReadStreamHeader) (a q : List U8) (hs : PushAt s a q) (c : U8) :
    ∃ s', shByte s c = ok s' ∧ (PushAt s' a (q ++ [c]) ∨ Nonempty (PushDone s' a q c)) := by
  have hp := (intOn_short hs.int).2
  have ha : a.length ≤ 8 := by
    obtain ⟨d⟩ := decode_cases a 1 [] hs.typ
    have := widthOf_le d.head
    cases hr : d.rest with
    | nil => rw [d.list_eq, hr]; simp; have := d.width_eq; omega
    | cons _ _ => have hre := d.rest_eq; rw [hr] at hre; simp at hre
  obtain ⟨m, hm, hmv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  obtain ⟨i, hi, hn⟩ := int_step s.integer q hs.int c
  obtain ⟨k, hk, hk1⟩ := hs.kind
  rcases hn with ⟨hon, hout⟩ | ⟨idn⟩
  · refine ⟨{ s with integer := { i with out := none }, used := m },
      sh_advance_none s c m hm hs.done hs.out i hi hout,
      Or.inl {
        int := by rw [clear_out i hout]; exact hon, kind := ⟨k, hk, hk1⟩,
        typ := hs.typ, used := by simp [hmv, hs.used]; omega, done := hs.done, out := hs.out }⟩
  · obtain ⟨idn⟩ := idn
    refine ⟨_, sh_advance_push_done s c m hm hs.done hs.out k hk i hi idn.varint idn.out_eq,
      Or.inr ⟨{
        k := k, v := idn.varint, kind_eq := hk1, done := rfl, out_eq := rfl,
        dec_eq := idn.dec_eq, used_eq := by simp [hmv, hs.used]; omega
      }⟩⟩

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
    rcases hn with hat | ⟨pd⟩
    · obtain ⟨s', h', ho⟩ := ih (q ++ [c]) s1 hat
      exact ⟨s', h', by simpa using ho⟩
    · obtain ⟨pd⟩ := pd
      refine ⟨s1, foldlM_stays _ s1 (byte_given s1 pd.done) l, ?_⟩
      have hd2 := Wire.Varint.decode_append pd.dec_eq (octs l)
      rw [← octs_append] at hd2
      have hq : q ++ c :: l = q ++ [c] ++ l := by simp
      simp only [PushOutcome, hq, hd2, List.nil_append]
      exists { http3.StreamHeader.EMPTY with kind := pd.k, push_id := some pd.v }, pd.v
      refine ⟨pd.out_eq, pd.kind_eq, rfl, ?_⟩
      refine ⟨rfl, ?_⟩
      rw [pd.used_eq, show a ++ (q ++ [c] ++ l) = (a ++ (q ++ [c])) ++ l by simp,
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
    cases hn with
    | kind hat =>
      obtain ⟨s', h', ho⟩ := ih (p ++ [c]) s1 hat
      exact ⟨s', h', by rw [hq]; exact ho⟩
    | push hpush =>
      obtain ⟨s', h', ho⟩ := run_push (p ++ [c]) l [] s1 hpush
      refine ⟨s', h', ?_⟩
      have hd2 := Wire.Varint.decode_append hpush.typ (octs l)
      rw [← octs_append] at hd2
      simp only [KindOutcome, hq, hd2, List.nil_append, ↓reduceIte]
      simp only [PushOutcome, List.nil_append] at ho
      exact ho
    | done kd =>
      refine ⟨s1, foldlM_stays _ s1 (byte_given s1 kd.done) l, ?_⟩
      have hd2 := Wire.Varint.decode_append kd.dec_eq (octs l)
      rw [← octs_append] at hd2
      simp only [KindOutcome, hq, hd2, List.nil_append, kd.ne_push, ↓reduceIte]
      exists { http3.StreamHeader.EMPTY with kind := kd.v, push_id := none }
      refine ⟨kd.out_eq, rfl, rfl, ?_⟩
      rw [kd.used_eq, drop_len_append]

theorem parser_at : ∃ s, http3.StreamHeader.parser = ok s ∧ KindAt s [] := by
  obtain ⟨s, hs, hf⟩ := sh_parser_eff
  exact ⟨s, hs, {
    int := hf.int_fresh, kind := hf.kind_none, used := hf.used_zero,
    done := hf.done_false, out := hf.out_none }⟩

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
  exists s, s.out, { s with out := none }
  refine ⟨by rw [hs0, bind_ok]; exact hrun, StreamHeader.sh_next_eq s, ?_⟩
  rw [List.nil_append] at hout
  exact hout

end Http3Rfc
