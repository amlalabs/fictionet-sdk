import FictionetEngineDns
import DnsEngine.Record.Responder

/-! # `responder::write::Server::put`, the one place proofs read it

`put n record` writes `record` to row `n` of the sections arena and answers
`true`, or answers `false` and writes nothing when the arena has no row `n`.
`PutRun` names the two outcomes; `put_keeps` is its frame: only the sections
arena changes. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder.Write

private theorem bind_eq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  constructor
  · intro h
    cases hm : m with
    | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
    | vis e k =>
      rw [hm, bind_vis] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
    | div =>
      rw [hm, bind_div] at h
      have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨x, hm, hf⟩
    rw [hm, bind_ok, hf]

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem update_iff {α : Type} (v : Slice α) (i : Std.Usize) (x : α) (v' : Slice α) :
    Slice.update v i x = ok v' ↔ i.val < v.length ∧ v' = v.set i x := by
  constructor
  · intro h
    by_cases hi : i.val < v.length
    · obtain ⟨w, hw, hwv⟩ := ok_of_spec (Slice.update_spec v i x hi)
      rw [hw, ok.injEq] at h
      exact ⟨hi, h ▸ hwv⟩
    · exfalso
      unfold Slice.update at h
      have hn : v.val[i.val]? = none := List.getElem?_eq_none (by simp [Slice.length] at hi ⊢; omega)
      rw [hn] at h
      have h1 : (ok v' : Result (Slice α)) ⦃ fun _ => True ⦄ := by simp
      rw [← h] at h1; simp at h1
  · rintro ⟨hi, rfl⟩
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (Slice.update_spec v i x hi)
    rw [hw, hwv]

open DnsResponderRecord

variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- A run of `Server::put`. -/
inductive PutRun (s : responder.Server M Z R B O S X) (n : Std.Usize)
    (record : fictionet_proto_dns.dns_message.Record) :
    Bool → responder.Server M Z R B O S X → Prop
  /-- No row `n`: nothing written. -/
  | outside {rows : Slice fictionet_proto_dns.dns_message.Record}
      {back : Slice fictionet_proto_dns.dns_message.Record → X}
      (view : mem.coreconvertAsMutSelf_SectionsSliceRecordInst.as_mut s.arenas.sections =
        ok (rows, back))
      (out : rows.length ≤ n.val) :
      PutRun s n record false { s with arenas := { s.arenas with sections := back rows } }
  /-- Row `n` is `record` now. -/
  | stored {rows : Slice fictionet_proto_dns.dns_message.Record}
      {back : Slice fictionet_proto_dns.dns_message.Record → X}
      (view : mem.coreconvertAsMutSelf_SectionsSliceRecordInst.as_mut s.arenas.sections =
        ok (rows, back))
      (inside : n.val < rows.length) :
      PutRun s n record true
        { s with arenas := { s.arenas with sections := back (rows.set n record) } }

/-- The effect lemma of `Server::put`. -/
theorem put_effect (s : responder.Server M Z R B O S X) (n : Std.Usize)
    (record : fictionet_proto_dns.dns_message.Record) (b : Bool)
    (s' : responder.Server M Z R B O S X) :
    responder.write.Server.put mem s n record = ok (b, s') ↔ PutRun mem s n record b s' := by
  unfold responder.write.Server.put
  constructor
  · intro h
    obtain ⟨⟨rows, back⟩, hv, h⟩ := bind_eq_ok.mp h
    try simp only [uncurry_apply_pair] at h
    by_cases hn : n ≥ Slice.len rows
    · simp only [hn, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .outside hv (by scalar_tac)
    · simp only [hn, ↓reduceIte] at h
      obtain ⟨rows1, hu, h⟩ := bind_eq_ok.mp h
      obtain ⟨hin, rfl⟩ := (update_iff _ _ _ _).mp hu
      rw [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .stored hv hin
  · intro h
    cases h with
    | @outside rows back view out =>
      rw [bind_eq_ok]
      refine ⟨(rows, back), view, ?_⟩
      try simp only [uncurry_apply_pair]
      have hn : n ≥ Slice.len rows := by scalar_tac
      simp only [hn, ↓reduceIte]
    | @stored rows back view inside =>
      rw [bind_eq_ok]
      refine ⟨(rows, back), view, ?_⟩
      try simp only [uncurry_apply_pair]
      have hn : ¬ n ≥ Slice.len rows := by scalar_tac
      simp only [hn, ↓reduceIte]
      rw [bind_eq_ok]
      exact ⟨rows.set n record, (update_iff _ _ _ _).mpr ⟨inside, rfl⟩, rfl⟩

/-- The frame of `Server::put`: only the sections arena changes. -/
theorem put_keeps {s s' : responder.Server M Z R B O S X} {n : Std.Usize}
    {record : fictionet_proto_dns.dns_message.Record} {b : Bool}
    (h : responder.write.Server.put mem s n record = ok (b, s')) :
    ∀ p, p ∉ [ServerPart.sections] → p.Same s s' := by
  cases (put_effect mem s n record b s').mp h <;> server_same

end DnsEffect.Responder.Write
