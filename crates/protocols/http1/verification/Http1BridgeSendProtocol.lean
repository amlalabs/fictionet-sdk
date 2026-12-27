import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeUri
import Http1BridgeSendValue

/-! # Bridge: `send.rs`, `protocol_matches`

`send::protocol_matches` compares two protocol list members as RFC 9110 7.8
does: the names ignoring case, the rest of each member exactly. For two
members that are each a `protocol` this is `protocolMatchesB`; the list
scanners only hand it such members. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes if_t if_f)

namespace Http1Bridge

theorem take_run (p : Http1Spec.Byte → Bool) (s : Http1Spec.Bytes) :
    s.take (s.takeWhile p).length = s.takeWhile p := by
  have h := congrArg (List.take (s.takeWhile p).length)
    (List.takeWhile_append_dropWhile (p := p) (l := s))
  rw [List.take_left] at h
  exact h.symm

/-- The tchar run at the front of a slice and what follows it, as `class::part` cuts them. -/
theorem token_cut (a : Slice U8) :
    ∃ n : Usize, ascii.leading_short ascii.Token.Insts.Fictionet_codecAsciiClass a = ok n ∧
      specBytes (range a.val 0 n.val) = (specBytes a.val).takeWhile Http1Spec.isTchar ∧
      specBytes (range a.val n.val a.val.length) =
        (specBytes a.val).dropWhile Http1Spec.isTchar := by
  obtain ⟨n, hn, hnv⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass _
    Http1ChunkLine.token_spec a
  rw [cnt_specBytes] at hnv
  have hle : n.val ≤ a.val.length := by
    have : ((specBytes a.val).takeWhile Http1Spec.isTchar).length ≤ (specBytes a.val).length :=
      List.IsPrefix.length_le (List.takeWhile_prefix _)
    rw [Http1ChunkLine.specBytes_length] at this
    omega
  refine ⟨n, hn, ?_, ?_⟩
  · unfold range
    have hr : 0 ≤ n.val ∧ n.val ≤ a.val.length := ⟨Nat.zero_le _, hle⟩
    simp only [hr, and_self, ↓reduceIte, List.drop_zero]
    simp only [Http1ChunkLine.specBytes, List.map_take]
    rw [← Http1ChunkLine.specBytes, hnv]
    exact take_run _ _
  · rw [range_to_end, Http1ChunkLine.specBytes_drop, hnv]
    exact drop_run _ _

/-- `send::protocol_matches`: the names equal ignoring case, the rests equal. -/
theorem protocol_matches_spec (a b : Slice U8) :
    http1.send.protocol_matches a b =
      ok (Http1Spec.ciEq ((sb a).takeWhile Http1Spec.isTchar) ((sb b).takeWhile Http1Spec.isTchar) &&
        decide ((sb a).dropWhile Http1Spec.isTchar = (sb b).dropWhile Http1Spec.isTchar)) := by
  obtain ⟨an, han, hat, had⟩ := token_cut a
  obtain ⟨bn, hbn, hbt, hbd⟩ := token_cut b
  obtain ⟨sa, hsa, hsav⟩ := part_spec a 0#usize an
  obtain ⟨sb', hsb, hsbv⟩ := part_spec b 0#usize bn
  obtain ⟨ra, hra, hrav⟩ := part_spec a an (Slice.len a)
  obtain ⟨rb, hrb, hrbv⟩ := part_spec b bn (Slice.len b)
  have hla : (Slice.len a).val = a.val.length := by simp [Slice.len]
  have hlb : (Slice.len b).val = b.val.length := by simp [Slice.len]
  rw [hla] at hrav
  rw [hlb] at hrbv
  unfold http1.send.protocol_matches
  simp only [han, hbn, hsa, hsb, hra, hrb, bind_ok, send_same_spec, exact_spec]
  have e1 : sb sa = (sb a).takeWhile Http1Spec.isTchar := by
    simp only [sb, hsav]; exact hat
  have e2 : sb sb' = (sb b).takeWhile Http1Spec.isTchar := by
    simp only [sb, hsbv]; exact hbt
  have e3 : decide (ra.val = rb.val) =
      decide ((sb a).dropWhile Http1Spec.isTchar = (sb b).dropWhile Http1Spec.isTchar) := by
    simp only [sb, ← had, ← hbd, ← hrav, ← hrbv]
    exact decide_eq_decide.mpr ⟨fun h => by rw [h], fun h => Http1ChunkLine.specBytes_inj h⟩
  rw [e1, e2, e3]

#print axioms protocol_matches_spec

/-- A `protocol` (RFC 9110 7.8) cut where `send::protocol_matches` cuts it: the tchar run is
its name, and what follows is nothing or `/` and the version token. -/
theorem protocol_cut (raw : Http1Spec.Bytes) (h : Http1Spec.protocol raw) :
    ∃ n s, raw.takeWhile Http1Spec.isTchar = n ∧ raw.dropWhile Http1Spec.isTchar = s ∧
      n ≠ [] ∧ (s = [] ∨ ∃ v, Http1Spec.token v ∧ s = Http1Spec.bSlash :: v) := by
  obtain ⟨n, hn, hs⟩ := (Http1Spec.Ref.Fields.protocol_iff raw).mp h
  obtain ⟨hne, hall⟩ := (Http1Spec.Ref.Fields.token_iff n).mp hn
  have hall' : ∀ x ∈ n, Http1Spec.isTchar x = true := List.all_eq_true.mp hall
  have hsl : Http1Spec.isTchar Http1Spec.bSlash = false := by decide
  rcases hs with hs | ⟨v, hv, hs⟩
  · refine ⟨n, [], ?_, ?_, hne, .inl rfl⟩
    · rw [hs]
      simpa using List.takeWhile_append_of_pos (l₂ := []) hall'
    · rw [hs]
      simpa using List.dropWhile_append_of_pos (l₂ := []) hall'
  · refine ⟨n, Http1Spec.bSlash :: v, ?_, ?_, hne, .inr ⟨v, hv, rfl⟩⟩
    · rw [hs, List.takeWhile_append_of_pos hall', List.takeWhile_cons, hsl]
      simp
    · rw [hs, List.dropWhile_append_of_pos hall', List.dropWhile_cons, hsl]
      simp

theorem bytes_beq (x y : Http1Spec.Bytes) : (x == y) = decide (x = y) := by
  by_cases h : x = y <;> simp [h]

/-- `send::protocol_matches` equals the reference `protocolMatchesB` on two protocols, the only
members the list scanners hand it. -/
theorem protocol_matches_ref (a b : Slice U8) (ha : Http1Spec.protocol (sb a))
    (hb : Http1Spec.protocol (sb b)) :
    http1.send.protocol_matches a b = ok (Http1Spec.Ref.protocolMatchesB (sb a) (sb b)) := by
  rw [protocol_matches_spec]
  obtain ⟨n, s, hn, hs, hne, hsuf⟩ := protocol_cut _ ha
  obtain ⟨m, t, hm, ht, hme, -⟩ := protocol_cut _ hb
  unfold Http1Spec.Ref.protocolMatchesB
  simp only [hn, hs, hm, ht]
  have hn' : n.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  have hm' : m.isEmpty = false := List.isEmpty_eq_false_iff.mpr hme
  rcases hsuf with rfl | ⟨v, hv, rfl⟩
  · simp only [hn', hm', bytes_beq, Bool.not_false, Bool.true_and, Bool.and_true]
  · have hv' : Http1Spec.Ref.tokenB v = true := (Http1Spec.Ref.tokenB_iff v).mpr hv
    simp only [hn', hm', hv', bytes_beq, beq_self_eq_true, Bool.not_false, Bool.true_and,
      Bool.and_true]

#print axioms protocol_matches_ref

end Http1Bridge
