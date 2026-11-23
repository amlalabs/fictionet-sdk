import Http1DecoderHead

/-! # A request head delivered: what the decoder holds, in the RFC spec's words -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref

set_option autoImplicit false

namespace Http1Rfc

theorem bind_ok_iff {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r  := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩
    simpa using h

theorem uncurry_eq {α β γ : Type} (f : α → β → γ) (p : α × β) : uncurry f p = f p.1 p.2 := by
  cases p; rfl

/-- Closes a goal whose hypothesis `h` says a run of binds, matches and `if`s
gave `ok` of a value it cannot give. -/
syntax "kill " ident : tactic
macro_rules
  | `(tactic| kill $h:ident) => `(tactic| repeat' (first
      | (simp only [Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at $h:ident)
      | (rw [bind_ok_iff] at $h:ident; obtain ⟨_, _, $h:ident⟩ := $h)
      | (split at $h:ident)
      | (simp only [uncurry_eq, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
          Bool.true_eq_false] at $h:ident)))

/-- `request_head` that delivers the head: what it wrote is `request_facts`
over the request-line's words, the body kind and the codings of `framing`. -/
theorem request_head_head (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (config : http1.head.Config) (extent : http1.head.Extent)
    (read : http1.head.RequestHead) (rows' : Slice http1.lines.Row)
    (read' : http1.head.RequestHead)
    (h : http1.head.request_head bytes lines rows config extent read = ok (.Head, rows', read')) :
    ∃ first line read1 sec framed kind,
      http1.class.part bytes (UScalar.cast .Usize lines.start.start)
        (UScalar.cast .Usize lines.start.end) = ok first ∧
      http1.start.request_line first (decide ¬ lines.start.bare_cr = true) = ok line ∧
      (if lines.started then http1.head.request_words http1.head.RequestHead.EMPTY line
        (UScalar.cast .Usize lines.start.start) else ok http1.head.RequestHead.EMPTY) = ok read1 ∧
      http1.head.field_section bytes rows lines.count = ok (sec, rows') ∧
      http1.head.framing bytes rows' sec true false config.max_content = ok framed ∧
      framed.kind = .Ok kind ∧
      http1.head.request_facts bytes rows' sec line (UScalar.cast .Usize lines.start.start)
        { read1 with kind := kind, codings := framed.codings } = ok read' := by
  unfold http1.head.request_head at h
  simp only [http1.lines.Scanner.impl.started, lift, Std.bind_ok] at h
  rw [bind_ok_iff] at h
  obtain ⟨first, hfirst, h⟩ := h
  rw [bind_ok_iff] at h
  obtain ⟨line, hline, h⟩ := h
  rw [bind_ok_iff] at h
  obtain ⟨read1, hread1, h⟩ := h
  refine ⟨first, line, read1, ?_⟩
  cases extent
  case Whole =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    rw [bind_ok_iff] at h
    obtain ⟨⟨sec, rows1⟩, hsec, h⟩ := h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    rw [bind_ok_iff] at h
    obtain ⟨o, -, h⟩ := h
    cases o with
    | some e => kill h
    | none =>
      simp only at h
      split at h
      · rw [bind_ok_iff] at h
        obtain ⟨framed, hfr, h⟩ := h
        rw [bind_ok_iff] at h
        obtain ⟨host, -, h⟩ := h
        cases hk : framed.kind with
        | Err e =>
          simp only [hk, Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
          rw [bind_ok_iff] at h
          obtain ⟨read3, -, h⟩ := h
          rw [bind_ok_iff] at h
          obtain ⟨o1, -, h⟩ := h
          cases o1 with
          | some e => kill h
          | none =>
            simp only at h
            rw [bind_ok_iff] at h
            obtain ⟨o2, ho2, h⟩ := h
            cases o2 with
            | some e => kill h
            | none => exact absurd ho2 (by simp [http1.head.other_error])
        | Ok kind =>
          simp only [hk, Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
          rw [bind_ok_iff] at h
          obtain ⟨read3, hrf, h⟩ := h
          have hh : rows1 = rows' ∧ read3 = read' := by
            rw [bind_ok_iff] at h
            obtain ⟨o1, -, h⟩ := h
            cases o1 with
            | some e => kill h
            | none =>
              simp only at h
              rw [bind_ok_iff] at h
              obtain ⟨o2, -, h⟩ := h
              cases o2 with
              | some e => kill h
              | none =>
                simp only [Result.ok.injEq, Prod.mk.injEq] at h
                exact ⟨h.2.1, h.2.2⟩
          obtain ⟨rfl, rfl⟩ := hh
          exact ⟨sec, framed, kind, hfirst, hline, hread1, hsec, hfr, hk, hrf⟩
      · kill h
  all_goals
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    kill h

end Http1Rfc
