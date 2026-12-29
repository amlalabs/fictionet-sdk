import Http1Engine.Effect.Http1.RetryWritten

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Rfc.SendHead Http1Spec Http1Spec.Ref
open http1.encoder http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

variable {h : Headers} {src : Slice http1.lines.Row} {fs : List Http1Spec.Field}

open Http1Rfc.Cl

private theorem finish {bytes rows next most lines members valid equal whole kept}
    (run : http1.field.content_length_loop0 bytes rows next 0#usize 0#usize true true false
      (http1.field.Digits.mk 0#usize 0#usize) true = ok (lines, members, valid, equal, whole, kept))
    (digits : valid = true → members ≠ 0#usize →
      ∃ n, Http1Bridge.Field.DigitsMean bytes kept n) :
    ∃ length, http1.field.content_length bytes rows next most = ok length := by
  unfold http1.field.content_length
  split
  · exact ⟨_, rfl⟩
  simp only [run, bind_ok]
  simp only [uncurry_apply_pair]
  split
  · exact ⟨_, rfl⟩
  · rename_i okLength
    simp at okLength
    obtain ⟨n, good⟩ := digits okLength.1 (by simpa using okLength.2.1)
    split
    · obtain ⟨o, read, _⟩ := value_spec bytes kept n most good
      rw [read, bind_ok]
      cases o <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

private theorem trimmed (c : Chained h src fs) (k : Nat) :
    NoEndWs ((fs[k]?.map (·.value)).getD []) ∧
    startsWs ((fs[k]?.map (·.value)).getD []) = false := by
  cases lookup : fs[k]? with
  | none => exact ⟨(fun _ eq => by cases eq), rfl⟩
  | some f => exact trimmed_of_fv _ (c.values f (List.mem_of_getElem? lookup))

private theorem size (c : Chained h src fs) (ks : List Nat)
    (vals : valuesOf fs (str "Content-Length") =
      ks.map (fun k => (fs[k]?.map (·.value)).getD [])) :
    ks.length + (ks.map (fun k => ((fs[k]?.map (·.value)).getD []).length)).sum ≤ Usize.max := by
  have bound : ((valuesOf fs (str "Content-Length")).map (fun v => v.length + 1)).sum ≤ Usize.max := by
    unfold valuesOf
    rw [List.map_map]
    exact (sum_sublist (List.filter_sublist.map _)).trans c.size
  rw [sum_len_succ, vals, List.length_map, List.map_map] at bound
  exact bound

theorem content_length (c : Chained h src fs) (most : U64) :
    ∃ first length, http1.head.first_of h.section http1.field.CONTENT_LENGTH = ok first ∧
      http1.field.content_length h.bytes h.rows first most = ok length := by
  have spec := section_known h.bytes src h.rows fieldShape (rowsOf src) h.section fs c.index c.rows
    c.lines 2 (str "Content-Length") (by decide) (by decide) knownRef_cl
  refine spec.elim fun _ more => more.elim fun _ rest => rest.elim fun _ last =>
    last.elim fun _ chainSpec => chainSpec.elim fun ks detail => ?_
  obtain ⟨first, vals, chain⟩ := detail
  obtain ⟨i, atFirst, idx⟩ := first_cast h.section http1.field.CONTENT_LENGTH
  rw [CONTENT_LENGTH_val, first] at idx
  let val := fun k : Nat => (fs[k]?.map (·.value)).getD []
  let zero := http1.field.Digits.mk 0#usize 0#usize
  have initial : Holds h.bytes 0#usize true zero [] :=
    { count := rfl, first := (fun _ eq => by cases eq), none := fun _ => rfl }
  have bound := size c ks vals
  obtain ⟨res, ran, reads⟩ := outer_spec h.bytes h.rows val ks i 0#usize 0#usize true false zero
    true [] idx chain (fun k _ => trimmed c k) initial (by simpa [val] using bound)
  apply Exists.intro i
  simp only [atFirst, true_and]
  apply finish ran
  intro yes positive
  split at reads
  · exact False.elim (by rw [yes] at reads; cases reads)
  · rename_i ns read
    have holds := reads.2.2.1
    have ne : [] ++ ns ≠ [] := by
      intro nil
      exact positive (UScalar.eq_of_val_eq (by rw [holds.count, nil]; rfl))
    cases eq : ([] ++ ns).head? with
    | none => exact False.elim (ne (List.head?_eq_none_iff.mp eq))
    | some x => exact ⟨x, (holds.first x eq).1⟩

end Http1EnginePorts.Sender
