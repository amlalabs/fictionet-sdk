import Http3Proofs.Lemmas.FrameBody

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading a whole payload (RFC 9114 section 7.1)

`body_run`: the octets `l` after the payload read so far: while they end
inside the payload, the reader gives no frame; once the payload is whole,
it has refused a frame the spec refuses or given the one the spec reads. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair Http3Rfc.Settings Http3Rfc.Kinds

namespace Http3Rfc.Frame

/-- A whole payload accepted by `body_run`. -/
structure BodyDoneOk (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl l : List U8) where
  frame : http3.Frame
  out_eq : s.out = some (.Ok (.Last frame))
  used_eq : s.used.val = hdr.length + H.length.value.val
  spans_within : H.kind.value.val ≠ 984832 → H.kind.value.val ≠ 984833 →
    SpansWithin frame (hdr.length + H.length.value.val)
  accepted : Accepted (hdr ++ (pl ++ l.take (H.length.value.val - pl.length))) H.kind.value.val
    (octs (pl ++ l.take (H.length.value.val - pl.length))) frame
  pri_ok : PriOk (hdr ++ (pl ++ l.take (H.length.value.val - pl.length))) H.kind.value.val
    (octs (pl ++ l.take (H.length.value.val - pl.length))) frame

/-- What the reader has done after the octets `l` of a payload of which it
had read `pl`. -/
def BodyOut (s : http3.ReadFrame) (H : http3.FrameHeader) (hdr pl l : List U8) : Prop :=
  if pl.length + l.length < H.length.value.val then
    (s.out = none ∧ s.at ≠ .Done ∧ s.used.val = hdr.length + pl.length + l.length) ∨
    (s.at = .Done ∧ ∃ e, s.out = some (.Err e))
  else
    s.at = .Done ∧
    ((∃ e, s.out = some (.Err e) ∧
        Refused H.kind.value.val (octs (pl ++ l.take (H.length.value.val - pl.length)))) ∨
     Nonempty (BodyDoneOk s H hdr pl l))

theorem body_run (H : http3.FrameHeader) (hdr : List U8) (l : List U8) :
    ∀ (pl : List U8) (s : http3.ReadFrame), Body s H hdr pl →
      hdr.length + pl.length + l.length < Usize.max →
      ∃ s', l.foldlM frByte s = ok s' ∧ BodyOut s' H hdr pl l := by
  induction l with
  | nil =>
    intro pl s hb _
    refine ⟨s, rfl, ?_⟩
    have hshort := hb.short
    simp only [BodyOut, List.length_nil, Nat.add_zero, hshort, ↓reduceIte]
    left
    exact ⟨hb.out, (phase_at _ _ _ _ hb.phase).2, by rw [hb.used]⟩
  | cons c l ih =>
    intro pl s hb hroom
    have hshort := hb.short
    obtain ⟨s1, h1, hn⟩ := body_step s H hdr pl hb (by rw [hb.used]; simp at hroom; omega) c
    rw [foldlM_step _ s s1 c l h1]
    cases hn with
    | cont hlt hb1 =>
      obtain ⟨s', h', ho⟩ := ih (pl ++ [c]) s1 hb1 (by simp at hroom ⊢; omega)
      refine ⟨s', h', ?_⟩
      have hlen : (pl ++ [c]).length + l.length = pl.length + (c :: l).length := by simp; omega
      have htake : pl ++ [c] ++ l.take (H.length.value.val - (pl ++ [c]).length) =
          pl ++ (c :: l).take (H.length.value.val - pl.length) := by
        obtain ⟨k, hk⟩ : ∃ k, H.length.value.val - pl.length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
          (by omega)).symm⟩
        have hk' : H.length.value.val - (pl ++ [c]).length = k := by simp; omega
        rw [hk, hk', List.take_succ_cons]
        simp
      unfold BodyOut at ho ⊢
      rw [hlen] at ho
      by_cases hlt' : pl.length + (c :: l).length < H.length.value.val
      · simp only [hlt', ↓reduceIte] at ho ⊢
        rcases ho with ⟨ho1, ho2, ho3⟩ | ho2
        · left
          refine ⟨ho1, ho2, ?_⟩
          rw [ho3]; simp; omega
        · exact Or.inr ho2
      · simp only [hlt', ↓reduceIte] at ho ⊢
        obtain ⟨hd', hres⟩ := ho
        refine ⟨hd', ?_⟩
        rcases hres with ⟨e, he, href⟩ | bd
        · exact Or.inl ⟨e, he, by rwa [htake] at href⟩
        · obtain ⟨bd⟩ := bd
          refine Or.inr ⟨{
            frame := bd.frame
            out_eq := bd.out_eq
            used_eq := bd.used_eq
            spans_within := bd.spans_within
            accepted := by rw [← htake]; exact bd.accepted
            pri_ok := by rw [← htake]; exact bd.pri_ok
          }⟩
    | err hd herr href =>
      refine ⟨s1, foldlM_stays _ s1 (byte_done s1 hd) l, ?_⟩
      unfold BodyOut
      split
      · exact Or.inr ⟨hd, herr⟩
      · refine ⟨hd, Or.inl ?_⟩
        obtain ⟨e, he⟩ := herr
        refine ⟨e, he, ?_⟩
        obtain ⟨k, hk⟩ : ∃ k, H.length.value.val - pl.length = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
          (by omega)).symm⟩
        rw [hk, List.take_succ_cons]
        have := href (l.take k) (by
          simp only [List.length_append, List.length_singleton, List.length_take]
          rename_i hge
          simp at hge
          omega)
        simpa using this
    | done bf =>
      refine ⟨s1, foldlM_stays _ s1 (byte_done s1 bf.at_done) l, ?_⟩
      unfold BodyOut
      have hlast := bf.last_eq
      have hnlt : ¬ pl.length + (c :: l).length < H.length.value.val := by simp; omega
      simp only [hnlt, ↓reduceIte]
      have htk : (c :: l).take (H.length.value.val - pl.length) = [c] := by
        rw [show H.length.value.val - pl.length = 0 + 1 by omega, List.take_succ_cons]; simp
      refine ⟨bf.at_done, Or.inr ⟨{
        frame := bf.frame
        out_eq := bf.out_eq
        used_eq := bf.used_eq
        spans_within := bf.spans_within
        accepted := by rw [htk]; exact bf.accepted
        pri_ok := by rw [htk]; exact bf.pri_ok
      }⟩⟩

#print axioms Http3Rfc.Frame.body_run

end Http3Rfc.Frame
