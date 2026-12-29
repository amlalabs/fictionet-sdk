import Http1Engine.Effect.Http1.RetryTeParameter

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender.Te

variable (bytes : Slice U8)

private theorem parameters (c : Cursor) (recipient params : Bool) (w : Option U16)
    (fit : c.at.val ≤ bytes.val.length) :
    ∃ result, http1.send.te_member_loop bytes c recipient params w true true = ok result ∧
      (result.2.2.2 = true → c.at.val ≤ result.1.at.val) := by
  have done (next : Cursor) (p : Bool) (q : Option U16) (v : Bool) :
      http1.send.te_member_loop bytes next recipient p q v false = ok (next, p, q, v) := by
    rw [http1.send.te_member_loop.eq_1]
    simp
  obtain ⟨more, start, read, info⟩ := semi bytes c fit
  rw [http1.send.te_member_loop.eq_1, ite_eq_left rfl, read, bind_ok]
  cases more with
  | false =>
    rw [info.2 rfl]
    exact ⟨_, done _ _ _ _, fun _ => le_rfl⟩
  | true =>
    obtain ⟨progress, inside⟩ := info.1 rfl
    obtain ⟨i, token, pos⟩ := token_spec start bytes
    obtain ⟨_, partRead⟩ := part bytes start.at i
    simp only [↓reduceIte, token, partRead, lift, send_same_spec, bind_ok, uncurry_apply_pair]
    split
    · obtain ⟨eq, check, _⟩ := at_spec bytes i
      rw [check, bind_ok]
      split
      · obtain ⟨step, _⟩ := advance bytes check (by intro e; subst eq; contradiction)
        obtain ⟨_, _, run, le⟩ := weight bytes { c with «at» := core.num.Usize.wrapping_add i 1#usize }
        rw [run, bind_ok]
        dsimp only at le
        exact ⟨_, done _ _ _ _, fun _ => by dsimp only; omega⟩
      · exact ⟨_, done _ _ _ _, fun _ => by dsimp only; omega⟩
    · obtain ⟨valid, next, run, bounds⟩ := parameter bytes start recipient inside
      rw [run, bind_ok]
      cases valid with
      | false => exact ⟨_, done _ _ _ _, by simp⟩
      | true =>
        obtain ⟨low, high⟩ := bounds rfl
        obtain ⟨_, again, le⟩ := parameters next recipient true w high
        exact ⟨_, again, fun yes => (progress.le.trans low).trans (le yes)⟩
termination_by bytes.val.length - c.at.val
decreasing_by omega

private theorem member (c : Cursor) (recipient : Bool) (fit : c.at.val ≤ bytes.val.length) :
    ∃ m next, http1.send.te_member bytes c recipient = ok (m, next) ∧
      (m ≠ none → c.at.val < next.at.val) := by
  obtain ⟨i, token, pos⟩ := token_spec c bytes
  simp only [http1.send.te_member, token, bind_ok, uncurry_apply_pair]
  split
  · exact ⟨_, _, rfl, by simp⟩
  rename_i nonempty
  have lt : c.at.val < i.val := by
    have ne : i.val ≠ c.at.val := fun eq => nonempty (UScalar.eq_of_val_eq eq)
    omega
  refine (parameters bytes { c with «at» := i } recipient false none
    (by dsimp only; rw [pos]; exact run_le _ _ fit _)).elim fun result spec => ?_
  obtain ⟨run, le⟩ := spec
  obtain ⟨next, p, w, valid⟩ := result
  obtain ⟨_, partRead⟩ := part bytes c.at i
  simp only [run, partRead, lift, send_same_spec, bind_ok, uncurry_apply_pair]
  split
  · exact ⟨_, _, rfl, fun _ => lt.trans_le (le ‹_›)⟩
  · exact ⟨_, _, rfl, by simp⟩

abbrev inst := TeMembers.Insts.Fictionet_proto_http1Http1FieldMember

theorem read (m : TeMembers) (rows : Slice http1.lines.Row) (c : http1.field.Cursor)
    (fit : c.at.val ≤ bytes.val.length) :
    ∃ result, inst.member m bytes rows c = ok result ∧
      (result.1 = true → c.at.val < result.2.2.at.val ∧ result.2.2.next = c.next) := by
  obtain ⟨o, next, run, lt⟩ := member bytes (Cursor.mk («at» := c.at)) m.recipient fit
  simp only [TeMembers.Insts.Fictionet_proto_http1Http1FieldMember.member, run, bind_ok,
    uncurry_apply_pair]
  cases o with
  | none => exact ⟨_, rfl, by simp⟩
  | some t =>
    obtain ⟨_, partRead⟩ := part bytes t.name.start t.name.end
    simp only [partRead, lift, send_same_spec, bind_ok]
    repeat' first | exact ⟨_, rfl, fun _ => ⟨lt (by simp), rfl⟩⟩ | split

end Http1EnginePorts.Sender.Te
