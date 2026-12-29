import Http1Engine.Effect.Http1.RetryTeWeight

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send Http1Spec.Ref

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Te

variable (bytes : Slice U8)

private theorem spaces (c : Cursor) (recipient : Bool) (fit : c.at.val ≤ bytes.val.length) :
    ∃ next, (if recipient then Cursor.ws c bytes else ok c) = ok next ∧
      c.at.val ≤ next.at.val ∧ next.at.val ≤ bytes.val.length := by
  split
  · obtain ⟨j, run, pos⟩ := ws_spec c bytes
    exact ⟨_, run, by dsimp; omega, by dsimp; rw [pos]; exact run_le _ _ fit _⟩
  · exact ⟨_, rfl, le_rfl, fit⟩

private theorem value (c : Cursor) (fit : c.at.val ≤ bytes.val.length) :
    ∃ valid next, Cursor.value c bytes = ok (valid, next) ∧
      (valid = true → c.at.val ≤ next.at.val ∧ next.at.val ≤ bytes.val.length) := by
  refine (value_spec c bytes fit).elim fun _ result => ?_
  obtain ⟨_, run, good, left⟩ := result
  refine ⟨_, _, run, fun yes => ?_⟩
  obtain ⟨⟨v, rest⟩, scan⟩ := Option.isSome_iff_exists.mp (good.symm.trans yes)
  obtain ⟨bound, eq⟩ := left v rest scan
  obtain ⟨raw, parts, _⟩ := (scanTokenOrQuoted_iff _ _ _).mp scan
  rw [← eq] at parts
  have len := congrArg List.length parts
  simp only [sAt, Http1ChunkLine.specBytes_length, List.length_drop, List.length_append] at len
  exact ⟨by omega, bound⟩

theorem parameter (c : Cursor) (recipient : Bool) (fit : c.at.val ≤ bytes.val.length) :
    ∃ valid next, Cursor.parameter c bytes recipient = ok (valid, next) ∧
      (valid = true → c.at.val ≤ next.at.val ∧ next.at.val ≤ bytes.val.length) := by
  obtain ⟨i, token, pos⟩ := token_spec c bytes
  have bound : i.val ≤ bytes.val.length := by rw [pos]; exact run_le _ _ fit _
  obtain ⟨after, ws, low, _⟩ := spaces bytes { c with «at» := i } recipient bound
  obtain ⟨eq, read, _⟩ := at_spec bytes after.at
  simp only [Cursor.parameter, token, ws, read, lift, bind_ok, uncurry_apply_pair]
  split
  · exact ⟨_, _, rfl, by simp⟩
  split
  · exact ⟨_, _, rfl, by simp⟩
  obtain ⟨step, inside⟩ := advance bytes read (by intro e; subst eq; contradiction)
  let j := core.num.Usize.wrapping_add after.at 1#usize
  obtain ⟨start, skip, lower, upper⟩ := spaces bytes { c with «at» := j } recipient (by dsimp [j]; omega)
  rw [skip, bind_ok]
  obtain ⟨_, _, run, good⟩ := value bytes start upper
  refine ⟨_, _, run, fun yes => ?_⟩
  dsimp only [j] at low lower
  exact ⟨by have := (good yes).1; omega, (good yes).2⟩

theorem semi (c : Cursor) (fit : c.at.val ≤ bytes.val.length) :
    ∃ more next, Cursor.semi c bytes = ok (more, next) ∧
      (more = true → c.at.val < next.at.val ∧ next.at.val ≤ bytes.val.length) ∧
      (more = false → next = c) := by
  refine (semi_spec c bytes fit).elim fun more result => result.elim fun next spec => ?_
  obtain ⟨run, stop, found, rest⟩ := spec
  apply Exists.intro more
  refine ⟨next, run, fun yes => ?_, stop⟩
  obtain ⟨r, eq⟩ := found.mp yes
  obtain ⟨bound, suffix⟩ := rest r eq
  have before := Http1Bridge.Field.dropWhile_length_le Http1Spec.isWsp (sAt bytes c.at.val)
  rw [eq, List.length_cons] at before
  have after := Http1Bridge.Field.dropWhile_length_le Http1Spec.isWsp r
  rw [← suffix] at after
  simp only [sAt, Http1ChunkLine.specBytes_length, List.length_drop] at before after
  exact ⟨by omega, bound⟩

end Http1EnginePorts.Sender.Te
