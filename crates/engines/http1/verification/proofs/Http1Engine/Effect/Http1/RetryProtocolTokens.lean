import Http1Engine.Effect.Http1.RetryRanges

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_codec
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Protocol

private theorem token (bytes : Slice U8) (c : http1.field.Cursor) :
    ∃ i, http1.field.Cursor.token c bytes = ok ((c.at, i), { c with «at» := i }) ∧
      c.at.val ≤ i.val := by
  obtain ⟨v, view, data⟩ := part_spec bytes c.at c.end
  obtain ⟨n, scan, len⟩ := CodecInputProofs.leading_short_spec
    ascii.Token.Insts.Fictionet_codecAsciiClass _ Http1ChunkLine.token_spec v
  have bound : n.val ≤ v.val.length := len.trans_le (CodecInputProofs.cnt_le _ _)
  have fit : c.at.val + n.val ≤ Usize.max := by
    rw [data, Http1Bridge.range] at bound
    split at bound
    · rw [List.length_drop, List.length_take] at bound
      scalar_tac
    · simp at bound
      scalar_tac
  simp only [http1.field.Cursor.token, view, scan, lift, bind_ok]
  exact ⟨_, rfl, by rw [wadd_val _ _ fit]; omega⟩

private theorem reads (bytes : Slice U8) :
    SingleRow.Reads TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember
      (fun m => Ranges.cost m.ranges.val) bytes := by
  intro m rows c last fit room
  dsimp only at room
  obtain ⟨i, read, le⟩ := token bytes c
  simp only [TokenMembers.Insts.Fictionet_proto_http1Http1FieldMember.member, read,
    bind_ok, uncurry_apply_pair]
  split
  · exact ⟨_, rfl, by simp⟩
  rename_i nonempty
  have lt : c.at.val < i.val := by
    have ne : i.val ≠ c.at.val := fun eq => nonempty (UScalar.eq_of_val_eq eq)
    omega
  obtain ⟨b, byte, _⟩ := at_spec bytes i
  simp only [http1.field.Cursor.peek, last, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    byte, lift]
  generalize check : (if i < c.end then ok b else ok http1.field.END) = peek
  have finish : ∃ x, peek = ok x ∧ (x = UScalar.cast .U16 47#u8 → i < c.end) := by
    rw [← check]
    split
    · exact ⟨_, rfl, fun _ => ‹_›⟩
    · exact ⟨_, rfl, by rw [Field.end_eq]; intro; contradiction⟩
  obtain ⟨_, peekRead, inside⟩ := finish
  rw [peekRead, bind_ok, bind_ok]
  split
  · rename_i slash
    have before := inside (by simpa using (Bool.and_eq_true _ _ |>.mp slash).2)
    let j := core.num.Usize.wrapping_add i 1#usize
    have step : j.val = i.val + 1 := wadd_val _ _ (by scalar_tac)
    obtain ⟨k, version, next⟩ := token bytes { c with «at» := j, next := 0#usize }
    dsimp only at next
    have longer : c.at.val < k.val := by omega
    obtain ⟨_, add, price⟩ := Ranges.record m.ranges c.at k room longer
    dsimp only [j] at version
    simp only [http1.field.Cursor.bump, before, ↓reduceIte, lift, bind_ok, version, add,
      uncurry_apply_pair]
    split
    · exact ⟨_, rfl, by simp⟩
    split
    · exact ⟨_, rfl, fun _ => ⟨longer, rfl, price⟩⟩
    · exact ⟨_, rfl, fun _ => ⟨longer, rfl, by dsimp only; omega⟩⟩
  · obtain ⟨_, add, price⟩ := Ranges.record m.ranges c.at i room lt
    split
    · rw [add, bind_ok]
      exact ⟨_, rfl, fun _ => ⟨lt, rfl, price⟩⟩
    · exact ⟨_, rfl, fun _ => ⟨lt, rfl, by dsimp only; omega⟩⟩

theorem tokens (bytes : Slice U8) :
    ∃ result, http1.send.tokens bytes true true = ok result ∧
      ∀ rs, result = some rs → Ranges.cost rs.val ≤ Usize.max + 1 := by
  obtain ⟨⟨valid, m⟩, run, bound⟩ := SingleRow.list _ _ (reads bytes)
    (TokenMembers.mk (protocol := true) (record := true)
      (ranges := alloc.vec.Vec.new http1.send.Range)) rfl false
  simp only [http1.send.tokens, SingleRow.make, lift, bind_ok, not_true_eq_false, decide_false,
    run, uncurry_apply_pair]
  split
  · refine ⟨_, rfl, ?_⟩
    intro rs eq
    cases Option.some.inj eq
    exact bound ‹_›
  · exact ⟨_, rfl, by simp⟩

end Http1EnginePorts.Sender.Protocol
