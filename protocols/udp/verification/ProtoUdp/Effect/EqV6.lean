module

public import FictionetProtoUdp.Groups.datagram_eq_v6_loop
public import CoreProofs.Lemmas.Loop.For
import Library
import all FictionetProtoUdp.Groups.datagram_eq_v6_loop

/-! # `datagram::eq_v6`, the one place proofs read it

`eq_v6` compares two sixteen-byte IPv6 addresses byte by byte from index 0 to
15, returning `false` on the first differing byte and `true` if all sixteen
bytes match.

`eq_v6_effect` states its run as `EqV6Run` (built from `EqV6LoopRun` via
`Loop.LoopFirst`). This is the only file that unfolds `datagram.eq_v6` or names
`datagram.eq_v6_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- A mismatch at index `i` in `eq_v6`: the search stops with `false`. -/
inductive EqV6Hit (a b : Std.Array U8 16#usize) (i : Usize) : Bool → Prop
  | mk {x y : U8}
      (at_a : Std.Array.index_usize a i = ok x)
      (at_b : Std.Array.index_usize b i = ok y)
      (differ : (x != y) = true) :
      EqV6Hit a b i false

/-- Matching bytes at index `i` in `eq_v6`: the search continues to `i + 1`. -/
inductive EqV6Skip (a b : Std.Array U8 16#usize) (i : Usize) : Prop
  | mk {x y : U8}
      (at_a : Std.Array.index_usize a i = ok x)
      (at_b : Std.Array.index_usize b i = ok y)
      (same : (x != y) = false) :
      EqV6Skip a b i

/-- What a run of `eq_v6`'s loop answers. -/
abbrev EqV6LoopRun (a b : Std.Array U8 16#usize) : Usize → Bool → Prop :=
  Loop.LoopFirst 16#usize (EqV6Skip a b) (EqV6Hit a b) true

private theorem eq_v6_hit_skip_absurd {a b : Std.Array U8 16#usize} {i : Usize} {r : Bool} (hh : EqV6Hit a b i r) (hs : EqV6Skip a b i) : False := by
  match hh, hs with
  | .mk (at_a := ha1) (at_b := hb1) (differ := hd),
    .mk (at_a := ha2) (at_b := hb2) (same := heq) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hb1, Result.ok.injEq] at hb2; subst hb2
    rw [hd] at heq
    exact absurd heq (by decide)

private theorem eq_v6_loop_iff (a b : Std.Array U8 16#usize) (i : Usize) (out : Bool) :
    datagram.eq_v6_loop a b i = ok out ↔ EqV6LoopRun a b i out := by
  refine Loop.loopSearch_iff (datagram.eq_v6_loop a b) 16#usize
    (EqV6Skip a b) (EqV6Hit a b) true ?_ ?_ i out
  · intro j r past
    have hnot : ¬ j < 16#usize := fun h => past (by scalar_tac)
    conv_lhs => rw [datagram.eq_v6_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro j j1 r below inc
    have hlt : j < 16#usize := by scalar_tac
    conv_lhs => rw [datagram.eq_v6_loop]
    simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨x, hx, h1⟩ := Library.bind_ok_inv h
      obtain ⟨y, hy, h2⟩ := Library.bind_ok_inv h1
      cases hneq : (x != y) with
      | true =>
        simp only [hneq, ↓reduceIte, Result.ok.injEq] at h2
        subst h2
        exact Or.inl (.mk hx hy hneq)
      | false =>
        simp only [hneq, Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h2
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨.mk hx hy hneq, hrest⟩
    · rintro (hh | ⟨hs, hrest⟩)
      · match hh with
        | .mk (at_a := hx) (at_b := hy) (differ := hneq) =>
          rw [hx, bind_ok, hy, bind_ok]
          simp only [hneq, ↓reduceIte]
      · match hs with
        | .mk (at_a := hx) (at_b := hy) (same := hneq) =>
          rw [hx, bind_ok, hy, bind_ok]
          simp only [hneq, Bool.false_eq_true, ↓reduceIte]
          rw [inc, bind_ok]
          exact hrest

/-- What a run of `datagram::eq_v6` answers. -/
inductive EqV6Run (a b : Std.Array U8 16#usize) : Bool → Prop
  | mk {out : Bool}
      (loop : EqV6LoopRun a b 0#usize out) :
      EqV6Run a b out

theorem eq_v6_to_run {a b : Std.Array U8 16#usize} {out : Bool}
    (h : datagram.eq_v6 a b = ok out) :
    EqV6Run a b out := by
  unfold datagram.eq_v6 at h
  have hrl := (eq_v6_loop_iff a b 0#usize out).mp h
  exact .mk hrl

theorem eq_v6_of_run {a b : Std.Array U8 16#usize} {out : Bool}
    (run : EqV6Run a b out) : datagram.eq_v6 a b = ok out := by
  unfold datagram.eq_v6
  match run with
  | .mk (loop := hl) => exact (eq_v6_loop_iff a b 0#usize out).mpr hl

/-- `datagram::eq_v6` returns `out` if and only if an `EqV6Run` yields `out`. -/
theorem eq_v6_effect (a b : Std.Array U8 16#usize) (out : Bool) :
    datagram.eq_v6 a b = ok out ↔ EqV6Run a b out :=
  ⟨eq_v6_to_run, eq_v6_of_run⟩

end ProtoUdpEffect
