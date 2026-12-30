import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::answered_type`, the one place proofs read it

`answered_type reply z at` chooses the TYPE that `node` and `wildcard` select at the name staged at `at` in zone `z`: the query's `qtype`, unless
`qtype` is `ANY` and one RRset answers it (RFC 8482 section 4.1). Then it is the TYPE of the name's first record in `z`, of the TYPE that
`reply.any` asks for when it asks for one, or `qtype` when the name owns no such record. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Resolve

variable {M Z R B O S X : Type}

namespace AnsweredType

/-- What a run of `answered_type` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ : Usize) : Std.U16 → Prop
  | keep (keep : reply.qtype ≠ responder.resolve.ANY ∨ reply.any = .All) : Run MI s reply z at_ reply.qtype
  /-- The name owns no record that may answer. -/
  | unheld {kind : Option Std.U16} {st : Slice U8} (isAny : reply.qtype = responder.resolve.ANY) (one : reply.any = .One kind)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (scan : responder.store.Server.first_at MI s z st at_ kind = ok none) : Run MI s reply z at_ reply.qtype
  /-- Row `i` is the first record that may answer. -/
  | held {kind : Option Std.U16} {st : Slice U8} {i : Usize} {row : responder.RecordRow} (isAny : reply.qtype = responder.resolve.ANY)
      (one : reply.any = .One kind) (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (scan : responder.store.Server.first_at MI s z st at_ kind = ok (some i)) (read : responder.store.Server.record MI s i = ok row) :
      Run MI s reply z at_ row.kind

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ : Usize} {w : Std.U16}
    (run : Run MI s reply z at_ w) : responder.resolve.Server.answered_type MI s reply z at_ = ok w := by
  rw [responder.resolve.Server.answered_type]
  cases run with
  | keep keep =>
    cases any : reply.any with
    | All => rfl
    | One kind => simp only [bne_iff_ne, ne_eq, keep.resolve_right (by simp [any]), not_false_eq_true, ↓reduceIte]
  | unheld isAny one view scan => simp only [one, isAny, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, view, scan, bind_ok]
  | held isAny one view scan read => simp only [one, isAny, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, view, scan, read, bind_ok]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ : Usize} {w : Std.U16}
    (run : responder.resolve.Server.answered_type MI s reply z at_ = ok w) : Run MI s reply z at_ w := by
  rw [responder.resolve.Server.answered_type] at run
  split at run
  · rename_i all
    exact DnsEffect.Lib.ok_inj run ▸ .keep (.inr all)
  · rename_i kind one
    split at run
    · rename_i notAny
      exact DnsEffect.Lib.ok_inj run ▸ .keep (.inl (bne_iff_ne.mp notAny))
    · rename_i isAny
      have isAny : reply.qtype = responder.resolve.ANY := not_not.mp (mt bne_iff_ne.mpr isAny)
      obtain ⟨st, view, run⟩ := bind_inv run
      obtain ⟨found, scan, run⟩ := bind_inv run
      cases found with
      | none => exact DnsEffect.Lib.ok_inj run ▸ .unheld isAny one view scan
      | some i =>
        obtain ⟨row, read, run⟩ := bind_inv run
        exact DnsEffect.Lib.ok_inj run ▸ .held isAny one view scan read

end AnsweredType

/-- The effect lemma of `answered_type`. -/
theorem answered_type_effect (MI : responder.Memory M Z R B O S X)
    (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) (z at_ : Usize)
    (w : Std.U16) :
    responder.resolve.Server.answered_type MI s reply z at_ = ok w ↔
      AnsweredType.Run MI s reply z at_ w :=
  ⟨AnsweredType.to_run, AnsweredType.of_run⟩

end DnsEffect.Responder.Resolve
