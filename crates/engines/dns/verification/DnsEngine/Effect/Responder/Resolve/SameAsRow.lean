import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::same_as_row`, the one place proofs read it

Whether the staged record `r` is zone row `row`'s record (`SameRR`): the
same TYPE and CLASS, the same owner (`zones::same_name` of the stage and the
zone octets) and the same RDATA (`store::same_data`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace SameAsRow

/-- What a run of `same_as_row` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (r : fictionet_proto_dns.dns_message.Record) (row : responder.RecordRow) : Bool → Prop
  | differs (differs : r.kind ≠ row.kind ∨ r.class ≠ row.class) : Run MI s r row false
  | otherOwner {st o : Slice U8} (kind : r.kind = row.kind) (class_ : r.class = row.class)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (octets : responder.store.Server.octets MI s = ok o)
      (owner : zones.same_name st r.name.wire.start o row.owner = ok false) :
      Run MI s r row false
  | data {st o : Slice U8} {l : Usize} {b : Bool} (kind : r.kind = row.kind)
      (class_ : r.class = row.class)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (octets : responder.store.Server.octets MI s = ok o)
      (owner : zones.same_name st r.name.wire.start o row.owner = ok true)
      (len : fictionet_codec.parse.Span.len r.data = ok l)
      (same : responder.store.same_data row.kind st r.data.start l o row.data row.data_len = ok b) :
      Run MI s r row b

private theorem differ_iff (a b : U16) (c d : U16) : ((a != b) || (c != d)) = true ↔ a ≠ b ∨ c ≠ d := by
  simp

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {r : fictionet_proto_dns.dns_message.Record}
    {row : responder.RecordRow} {b : Bool} (run : Run MI s r row b) :
    responder.resolve.Server.same_as_row MI s r row = ok b := by
  unfold responder.resolve.Server.same_as_row
  cases run with
  | differs differs => simp only [(differ_iff _ _ _ _).2 differs, ↓reduceIte]
  | otherOwner kind class_ view octets owner =>
    have hd : ((r.kind != row.kind) || (r.class != row.class)) = false := by simp [kind, class_]
    simp only [hd, Bool.false_eq_true, ↓reduceIte, view, octets, owner, bind_ok]
  | data kind class_ view octets owner len same =>
    have hd : ((r.kind != row.kind) || (r.class != row.class)) = false := by simp [kind, class_]
    simp only [hd, Bool.false_eq_true, ↓reduceIte, view, octets, owner, len, same, bind_ok]

theorem to_run {s : responder.Server M Z R B O S X} {r : fictionet_proto_dns.dns_message.Record}
    {row : responder.RecordRow} {b : Bool}
    (h : responder.resolve.Server.same_as_row MI s r row = ok b) : Run MI s r row b := by
  unfold responder.resolve.Server.same_as_row at h
  by_cases hd : ((r.kind != row.kind) || (r.class != row.class)) = true
  · simp only [hd, ↓reduceIte] at h
    rw [← DnsEffect.Lib.ok_inj h]; exact .differs ((differ_iff _ _ _ _).1 hd)
  · have hk : r.kind = row.kind ∧ r.class = row.class := by
      rw [differ_iff] at hd; constructor <;> by_contra hne <;> exact hd (by simp [hne])
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨st, view, h⟩ := bind_inv h
    obtain ⟨o, octets, h⟩ := bind_inv h
    obtain ⟨same, owner, h⟩ := bind_inv h
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [← DnsEffect.Lib.ok_inj h]; exact .otherOwner hk.1 hk.2 view octets owner
    · simp only [↓reduceIte] at h
      obtain ⟨l, len, h⟩ := bind_inv h
      exact .data hk.1 hk.2 view octets owner len h

end SameAsRow

/-- The effect lemma of `same_as_row`. -/
theorem same_as_row_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (r : fictionet_proto_dns.dns_message.Record) (row : responder.RecordRow) (b : Bool) :
    responder.resolve.Server.same_as_row MI s r row = ok b ↔ SameAsRow.Run MI s r row b :=
  ⟨SameAsRow.to_run, SameAsRow.of_run⟩

end DnsEffect.Responder.Resolve
