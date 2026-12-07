import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::answered_type`, the one place proofs read it

`answered_type reply z at` chooses the TYPE `node` and `wildcard` select at the
name staged at `at` in zone `z`: the query's `qtype` unless `qtype` is `ANY` and
`reply.any` is `AnyAnswer.First`, in which case it returns the TYPE of the first
record the name owns in zone `z` (RFC 8482 section 4.1), or `qtype` when the
name owns no record in `z`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Resolve

variable {M Z R B O S X : Type}

namespace AnsweredType

/-- What a run of `answered_type` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ : Usize) : Std.U16 → Prop
  /-- Either `qtype` is not `ANY` or `reply.any` is `All`: keep `reply.qtype`. -/
  | keep (keep : reply.qtype ≠ responder.resolve.ANY ∨ reply.any = .All) :
      Run MI s reply z at_ reply.qtype
  /-- `qtype = ANY`, `reply.any = First`, and the name owns no record in `z`:
  keep `reply.qtype`. -/
  | empty (isAny : reply.qtype = responder.resolve.ANY) (isFirst : reply.any = .First)
      {st : Slice U8}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (scan : responder.store.Server.first_at MI s z st at_ none = ok none) :
      Run MI s reply z at_ reply.qtype
  /-- `qtype = ANY`, `reply.any = First`, and row `i` is the first record the
  name owns in `z`: answer with `row.kind`. -/
  | first (isAny : reply.qtype = responder.resolve.ANY) (isFirst : reply.any = .First)
      {st : Slice U8} {i : Usize} {row : responder.RecordRow}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (scan : responder.store.Server.first_at MI s z st at_ none = ok (some i))
      (read : responder.store.Server.record MI s i = ok row) :
      Run MI s reply z at_ row.kind

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {z at_ : Usize} {w : Std.U16} (run : Run MI s reply z at_ w) :
    responder.resolve.Server.answered_type MI s reply z at_ = ok w := by
  unfold responder.resolve.Server.answered_type
  match run with
  | .keep (keep := keep) =>
    rcases keep with hne | hall
    · cases hany : reply.any with
      | All => simp only [bind_ok, Bool.or_true, ↓reduceIte]
      | First =>
        have hbn : (reply.qtype != responder.resolve.ANY) = true := by simp [hne]
        simp only [bind_ok, hbn, Bool.true_or, ↓reduceIte]
    · simp only [hall, bind_ok, Bool.or_true, ↓reduceIte]
  | .empty (isAny := isAny) (isFirst := isFirst) (view := view) (scan := scan) =>
    simp only [isFirst, bind_ok, isAny, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, view, scan]
  | .first (isAny := isAny) (isFirst := isFirst) (view := view) (scan := scan) (read := read) =>
    simp only [isFirst, bind_ok, isAny, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, view, scan, read]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {z at_ : Usize} {w : Std.U16}
    (h : responder.resolve.Server.answered_type MI s reply z at_ = ok w) :
    Run MI s reply z at_ w := by
  unfold responder.resolve.Server.answered_type at h
  cases hany : reply.any with
  | All =>
    simp only [hany, bind_ok, Bool.or_true, ↓reduceIte, ok.injEq] at h
    subst h
    exact .keep (Or.inr hany)
  | First =>
    simp only [hany, bind_ok, Bool.or_false] at h
    by_cases hq : reply.qtype = responder.resolve.ANY
    · simp only [hq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨st, view, h⟩ := bind_inv h
      obtain ⟨o, scan, h⟩ := bind_inv h
      cases o with
      | none =>
        simp only [ok.injEq] at h
        subst h
        rw [← hq]
        exact .empty hq hany view scan
      | some i =>
        obtain ⟨row, read, h⟩ := bind_inv h
        simp only [ok.injEq] at h
        subst h
        exact .first hq hany view scan read
    · have hbn : (reply.qtype != responder.resolve.ANY) = true := by simp [hq]
      simp only [hbn, ↓reduceIte, ok.injEq] at h
      subst h
      exact .keep (Or.inl hq)

end AnsweredType

/-- The effect lemma of `answered_type`. -/
theorem answered_type_effect (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) (z at_ : Usize)
    (w : Std.U16) :
    responder.resolve.Server.answered_type MI s reply z at_ = ok w ↔
      AnsweredType.Run MI s reply z at_ w :=
  ⟨AnsweredType.to_run, AnsweredType.of_run⟩

end DnsEffect.Responder.Resolve
