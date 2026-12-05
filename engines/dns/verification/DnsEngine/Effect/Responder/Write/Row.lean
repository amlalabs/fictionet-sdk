import FictionetEngineDns

/-! # `responder::write::Server::row`, the one place proofs read it

`row n` reads row `n` of the sections arena, or the empty record past its
end. -/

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

private theorem index_iff {α : Type} (x : Slice α) (i : Std.Usize) (t : α) :
    Slice.index_usize x i = ok t ↔ x.val[i.val]? = some t := by
  unfold Slice.index_usize
  simp only [Slice.getElem?_Usize_eq]
  cases x.val[i.val]? with
  | none =>
    simp only [reduceCtorEq, iff_false]
    intro h
    have h1 : (ok t : Result α) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | some v => simp only [ok.injEq, Option.some.injEq]


variable {M Z R B O S X : Type} (mem : responder.Memory M Z R B O S X)

/-- The effect lemma of `Server::row`: the sections arena's row `n`, or
`EMPTY` past its end. -/
theorem row_effect (s : responder.Server M Z R B O S X) (n : Std.Usize)
    (r : fictionet_proto_dns.dns_message.Record) :
    responder.write.Server.row mem s n = ok r ↔
      ∃ rows, mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows ∧
        r = rows.val[n.val]?.getD responder.write.EMPTY := by
  unfold responder.write.Server.row
  constructor
  · intro h
    obtain ⟨rows, hrows, h⟩ := bind_eq_ok.mp h
    refine ⟨rows, hrows, ?_⟩
    by_cases hn : n < Slice.len rows
    · simp only [hn, ↓reduceIte] at h
      rw [(index_iff rows n r).mp h]; rfl
    · simp only [hn, ↓reduceIte, ok.injEq] at h
      have hl : rows.val.length ≤ n.val := by scalar_tac
      rw [List.getElem?_eq_none hl, ← h]; rfl
  · rintro ⟨rows, hrows, rfl⟩
    rw [hrows, bind_ok]
    by_cases hn : n < Slice.len rows
    · have hl : n.val < rows.val.length := by scalar_tac
      simp only [hn, ↓reduceIte]
      rw [index_iff, List.getElem?_eq_getElem hl]; rfl
    · have hl : rows.val.length ≤ n.val := by scalar_tac
      simp only [hn, ↓reduceIte, List.getElem?_eq_none hl]; rfl

/-- A row inside the arena. -/
theorem row_of_lt {s : responder.Server M Z R B O S X} {rows : Slice fictionet_proto_dns.dns_message.Record}
    (hrows : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    {n : Std.Usize} (hn : n.val < rows.length) :
    responder.write.Server.row mem s n = ok (rows.val[n.val]'hn) := by
  rw [row_effect]
  exact ⟨rows, hrows, by rw [List.getElem?_eq_getElem hn]; rfl⟩

/-- `EMPTY` past the end. -/
theorem row_of_ge {s : responder.Server M Z R B O S X} {rows : Slice fictionet_proto_dns.dns_message.Record}
    (hrows : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    {n : Std.Usize} (hn : rows.length ≤ n.val) :
    responder.write.Server.row mem s n = ok responder.write.EMPTY := by
  rw [row_effect]
  exact ⟨rows, hrows, by rw [List.getElem?_eq_none hn]; rfl⟩

end DnsEffect.Responder.Write
