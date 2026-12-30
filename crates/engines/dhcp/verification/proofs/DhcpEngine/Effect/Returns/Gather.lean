import DhcpIndex
import DhcpEngine.Effect.Result

/-! # A joined option never exceeds the available data or its storage

A gather can copy at most the bytes it traversed. The options start at
240, and the file and server name supply at most another 192 bytes.
The remaining 48 bytes cover the length arithmetic in value validation. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp DhcpEffect DhcpValues

set_option autoImplicit false

namespace DhcpReturns

private theorem keep_size {bytes out out' : Slice U8} {pos n : Usize}
    {f g : dhcp.Gathered} (run : dhcp.keep bytes pos n out f = ok (g, out'))
    : g.len.val ≤ f.len.val + n.val ∧ (g.fits = true → g.len.val ≤ out.val.length) := by
  simp only [dhcp.keep] at run
  split at run
  swap
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact ⟨Nat.le_add_right _ _, fun h => False.elim (by contradiction)⟩
  split at run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact ⟨Nat.le_add_right _ _, fun h => nomatch h⟩
  obtain ⟨left, sub, run⟩ := bind_eq_ok.mp run
  split at run
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
    exact ⟨Nat.le_add_right _ _, fun h => nomatch h⟩
  obtain ⟨new, add, run⟩ := bind_eq_ok.mp run
  obtain ⟨⟨_, _⟩, -, run⟩ := bind_eq_ok.mp run
  iterate 3 obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj run)
  have := sub_val sub
  have := add_val add
  exact ⟨by dsimp only; omega, fun _ => by dsimp only; scalar_tac⟩

structure Gathered (start limit : Usize) (out : Slice U8) (f : dhcp.Gathered)
    (run : Result (dhcp.Gathered × Slice U8)) where
  next : dhcp.Gathered
  bytes : Slice U8
  done : run = ok (next, bytes)
  room : bytes.val.length = out.val.length
  size : (next.fits = true → next.len.val ≤ bytes.val.length) ∧
    next.len.val ≤ f.len.val + (limit.val - start.val)

private theorem loop_bound (sl : Slice U8) (code : U8) (stop : Usize)
    (end_ok : stop.val ≤ sl.val.length) (pos : Usize) (out : Slice U8) (f : dhcp.Gathered)
    (fits : f.fits = true → f.len.val ≤ out.val.length) :
    Nonempty (Gathered pos stop out f (dhcp.gather_loop sl stop code out f pos true)) := by
  obtain ⟨r, read, info⟩ := next_spec sl pos stop end_ok
  rw [dhcp.gather_loop]
  simp only [↓reduceIte, read, bind_ok]
  cases r with
  | Stop =>
    simp only
    rw [dhcp.gather_loop]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨{ next := f, bytes := out, done := rfl, room := rfl,
             size := ⟨fits, by omega⟩ }⟩
  | Pad =>
    have lt := info.1
    obtain ⟨j, step, jv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    obtain ⟨b⟩ := loop_bound sl code stop end_ok j out f fits
    simp only [step, bind_ok]
    refine ⟨{ b with size := ?_ }⟩
    obtain ⟨room, size⟩ := b.size
    exact ⟨room, by scalar_tac⟩
  | Instance c v n =>
    obtain ⟨vv, vn, -⟩ := info
    obtain ⟨j, step, jv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := v) (y := n) (by scalar_tac))
    by_cases hit : c = code
    · obtain ⟨g, o, kept, len⟩ := keep_returns sl v n out f (by omega)
      have good : g.fits = true → g.len.val ≤ o.val.length := by
        intro h
        rw [len]
        exact (keep_size kept).2 h
      obtain ⟨b⟩ := loop_bound sl code stop end_ok j o g good
      refine ⟨{ next := b.next, bytes := b.bytes, done := ?_, room := b.room.trans len,
                size := ?_ }⟩
      · simpa [hit, kept, step] using b.done
      obtain ⟨room, size⟩ := b.size
      have grow := (keep_size kept).1
      exact ⟨room, by omega⟩
    · obtain ⟨b⟩ := loop_bound sl code stop end_ok j out f fits
      refine ⟨{ b with done := ?_, size := ?_ }⟩
      · simpa [hit, step] using b.done
      obtain ⟨room, size⟩ := b.size
      exact ⟨room, by omega⟩
termination_by stop.val - pos.val
decreasing_by all_goals scalar_tac

private theorem field_bound (sl : Slice U8) (code : U8) (used : Bool) (start stop : Usize)
    (end_ok : stop.val ≤ sl.val.length) (out : Slice U8) (f : dhcp.Gathered)
    (fits : f.fits = true → f.len.val ≤ out.val.length) :
    Nonempty (Gathered start stop out f (dhcp.gather_field sl used start stop code out f)) := by
  cases used <;> simp only [dhcp.gather_field, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨{ next := f, bytes := out, done := rfl, room := rfl,
             size := ⟨fits, by omega⟩ }⟩
  · exact loop_bound sl code stop end_ok start out f fits

open DhcpDecode

def ValueFits (v : dhcp.Value) (out : Slice U8) : Prop :=
  ∀ n, v = .Held n → n.val ≤ out.val.length ∧ n.val + 35 ≤ Usize.max

theorem option_bound (sl : Slice U8) (ov : dhcp.Overload) (code : U8) (out : Slice U8) :
    ∃ r, dhcp.option sl ov code out = ok r ∧ ValueFits r.1 r.2 := by
  simp only [dhcp.option]
  split
  · exact ⟨_, rfl, fun _ h => nomatch h⟩
  next long =>
    have len : 240 ≤ sl.val.length := by
      have h := DhcpRead.min_val
      scalar_tac
    obtain ⟨a⟩ := loop_bound sl code sl.len (by simp) dhcp.MIN_MESSAGE out dhcp.Gathered.NONE
      (by simp [dhcp.Gathered.NONE])
    obtain ⟨b⟩ := field_bound sl code (Dhcp.usesFile (ovOf ov)) dhcp.FILE_AT dhcp.OPTIONS_AT
      (by rw [options_val]; omega) a.bytes a.next a.size.1
    obtain ⟨c⟩ := field_bound sl code (Dhcp.usesSname (ovOf ov)) dhcp.SNAME_AT dhcp.FILE_AT
      (by rw [file_val]; omega) b.bytes b.next b.size.1
    have bound : c.next.len.val + 35 ≤ Usize.max := by
      have first := a.size.2
      have second := b.size.2
      have third := c.size.2
      have head : dhcp.Gathered.NONE.len.val = 0 := by simp [dhcp.Gathered.NONE]
      have start : dhcp.SNAME_AT.val = 44 := by simp [dhcp.SNAME_AT]
      rw [DhcpRead.min_val, head] at first
      rw [options_val, file_val] at second
      rw [file_val, start] at third
      have h := sl.length_ineq
      have size : sl.len.val = sl.val.length := by simp
      omega
    simp only [dhcp.gather, a.done, file_spec, b.done, sname_spec, c.done, bind_ok,
      uncurry_apply_pair]
    split
    · split
      next fits =>
        refine ⟨_, rfl, ?_⟩
        intro n eq
        cases dhcp.Value.Held.inj eq
        exact ⟨c.size.1 fits, bound⟩
      · exact ⟨_, rfl, fun _ h => nomatch h⟩
    · exact ⟨_, rfl, fun _ h => nomatch h⟩

end DhcpReturns
