import Http1Engine.Effect.Http1.RetryRanges
import Http1Engine.Effect.Http1.RetryTeParameter

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send
open http1.send.CodingMembers.Insts.Fictionet_proto_http1Http1FieldMember

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Coding

private theorem parameters (bytes : Slice U8) (c : Cursor) (fit : c.at.val ≤ bytes.val.length) :
    ∃ next valid, member_loop bytes c true = ok (next, valid) ∧
      (valid = true → c.at.val ≤ next.at.val) := by
  obtain ⟨more, start, read, info⟩ := Te.semi bytes c fit
  rw [member_loop.eq_1, read, bind_ok]
  cases more with
  | false =>
    rw [info.2 rfl]
    exact ⟨_, _, rfl, fun _ => le_rfl⟩
  | true =>
    obtain ⟨progress, inside⟩ := info.1 rfl
    obtain ⟨valid, next, run, bounds⟩ := Te.parameter bytes start false inside
    simp only [Bool.and_self, ↓reduceIte, run, bind_ok, uncurry_apply_pair]
    cases valid with
    | false =>
      obtain ⟨_, _, stop⟩ := semi_ok next bytes
      rw [member_loop.eq_1, stop, bind_ok]
      exact ⟨_, _, rfl, by simp⟩
    | true =>
      obtain ⟨low, high⟩ := bounds rfl
      obtain ⟨_, _, again, le⟩ := parameters bytes next high
      exact ⟨_, _, again, fun yes => (progress.le.trans low).trans (le yes)⟩
termination_by bytes.val.length - c.at.val
decreasing_by omega

private theorem reads (bytes : Slice U8) :
    SingleRow.Reads CodingMembers.Insts.Fictionet_proto_http1Http1FieldMember
      (fun m => Ranges.cost m.ranges.val) bytes := by
  intro m rows c last fit room
  obtain ⟨i, token, pos⟩ := token_spec (Cursor.mk («at» := c.at)) bytes
  dsimp only at pos
  simp only [CodingMembers.Insts.Fictionet_proto_http1Http1FieldMember.member,
    token, bind_ok, uncurry_apply_pair]
  split
  · exact ⟨_, rfl, by simp⟩
  rename_i nonempty
  have lt : c.at.val < i.val := by
    have ne : c.at.val ≠ i.val := fun eq => nonempty (UScalar.eq_of_val_eq eq)
    omega
  obtain ⟨_, _, run, le⟩ := parameters bytes (Cursor.mk («at» := i))
    (by dsimp only; rw [pos]; exact run_le _ _ fit.le _)
  obtain ⟨_, add, size⟩ := Ranges.record m.ranges c.at i room lt
  simp only [run, add, bind_ok, uncurry_apply_pair]
  refine ⟨_, rfl, fun yes => ?_⟩
  have bound := le yes
  exact ⟨lt.trans_le bound, last, size.trans (Nat.add_le_add_right bound 1)⟩

theorem names (bytes : Slice U8) : ∃ ns, http1.send.coding_names bytes = ok ns := by
  obtain ⟨⟨_, _⟩, run, _⟩ := SingleRow.list _ _ (reads bytes)
    (CodingMembers.mk (ranges := alloc.vec.Vec.new http1.send.Range)) rfl true
  simp only [http1.send.coding_names, SingleRow.make, lift, run, bind_ok, uncurry_apply_pair]
  split <;> exact ⟨_, rfl⟩

end Http1EnginePorts.Sender.Coding
