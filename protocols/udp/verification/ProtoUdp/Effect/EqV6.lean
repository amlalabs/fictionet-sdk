module

public import FictionetProtoUdp.Groups.datagram_eq_v6_loop
public import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `datagram::eq_v6`, the one place proofs read it

`eq_v6` compares two sixteen-byte IPv6 addresses byte by byte from index 0 to
15, returning `false` on the first differing byte and `true` if all sixteen
bytes match.

`eq_v6_effect` states its run as `EqV6Run` (built from `EqV6LoopRun` via
`Loop.LoopSearchSteps`), carrying the exact step count. This is the only file
that unfolds `datagram.eq_v6` or names `datagram.eq_v6_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- A mismatch at index `i` in `eq_v6`: the search stops with `false`. -/
inductive EqV6Hit (a b : Std.Array U8 16#usize) (i : Usize) : Bool → Nat → Prop
  | mk {x y : U8}
      (at_a : Std.Array.index_usize a i = ok x)
      (at_b : Std.Array.index_usize b i = ok y)
      (differ : (x != y) = true) :
      EqV6Hit a b i false 0

/-- Matching bytes at index `i` in `eq_v6`: the search continues to `i + 1`. -/
inductive EqV6Skip (a b : Std.Array U8 16#usize) (i : Usize) : Nat → Prop
  | mk {x y : U8}
      (at_a : Std.Array.index_usize a i = ok x)
      (at_b : Std.Array.index_usize b i = ok y)
      (same : (x != y) = false) :
      EqV6Skip a b i 0

/-- What a run of `eq_v6`'s loop answers and the steps it takes. -/
abbrev EqV6LoopRun (a b : Std.Array U8 16#usize) : Usize → Bool → Nat → Prop :=
  Loop.LoopSearchSteps 16#usize (EqV6Skip a b) (EqV6Hit a b) true

private theorem eq_v6_hit_skip_absurd {a b : Std.Array U8 16#usize} {i : Usize} {r : Bool}
    {w1 w2 : Nat} (hh : EqV6Hit a b i r w1) (hs : EqV6Skip a b i w2) : False := by
  match hh, hs with
  | .mk (at_a := ha1) (at_b := hb1) (differ := hd),
    .mk (at_a := ha2) (at_b := hb2) (same := heq) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hb1, Result.ok.injEq] at hb2; subst hb2
    rw [hd] at heq
    exact absurd heq (by decide)

/-- Every run of `eq_v6`'s loop produces the same result and step count. -/
theorem EqV6LoopRun.det {a b : Std.Array U8 16#usize} {i : Usize}
    {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : EqV6LoopRun a b i out1 s1) (r2 : EqV6LoopRun a b i out2 s2) :
    out1 = out2 ∧ s1 = s2 :=
  Loop.LoopSearchSteps.det r1 r2
    (fun _ _ _ h1 h2 => match h1, h2 with | .mk .., .mk .. => rfl)
    (fun _ _ _ _ _ h1 h2 => match h1, h2 with | .mk .., .mk .. => ⟨rfl, rfl⟩)
    (fun _ _ _ _ hs hh => eq_v6_hit_skip_absurd hh hs)

private theorem eq_v6_loop_iff (a b : Std.Array U8 16#usize) (i : Usize) (out : Bool) :
    datagram.eq_v6_loop a b i = ok out ↔ ∃ steps, EqV6LoopRun a b i out steps := by
  refine Loop.loopSearchSteps_iff (datagram.eq_v6_loop a b) 16#usize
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
        exact Or.inl ⟨0, .mk hx hy hneq⟩
      | false =>
        simp only [hneq, Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h2
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨⟨0, .mk hx hy hneq⟩, hrest⟩
    · rintro (⟨_, hh⟩ | ⟨⟨_, hs⟩, hrest⟩)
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

/-- What a run of `datagram::eq_v6` answers and the steps it takes. -/
inductive EqV6Run (a b : Std.Array U8 16#usize) : Bool → Nat → Prop
  | mk {out : Bool} {wl : Nat}
      (loop : EqV6LoopRun a b 0#usize out wl) :
      EqV6Run a b out (1 + wl)

/-- Every run of `datagram::eq_v6` produces the same result and step count. -/
theorem EqV6Run.det {a b : Std.Array U8 16#usize} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : EqV6Run a b out1 s1) (r2 : EqV6Run a b out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (loop := hl1), .mk (loop := hl2) =>
    obtain ⟨rfl, rfl⟩ := EqV6LoopRun.det hl1 hl2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::eq_v6` from its inputs. -/
noncomputable def eqV6Steps (a b : Std.Array U8 16#usize) : Nat :=
  open Classical in
  if h : ∃ out w, EqV6Run a b out w then
    h.choose_spec.choose
  else 0

theorem eq_v6_to_run {a b : Std.Array U8 16#usize} {out : Bool}
    (h : datagram.eq_v6 a b = ok out) :
    EqV6Run a b out (eqV6Steps a b) := by
  have hrun : ∃ w, EqV6Run a b out w := by
    unfold datagram.eq_v6 at h
    obtain ⟨wl, hrl⟩ := (eq_v6_loop_iff a b 0#usize out).mp h
    exact ⟨_, .mk hrl⟩
  obtain ⟨w, run⟩ := hrun
  have hst : eqV6Steps a b = w := by
    unfold eqV6Steps
    have hex : ∃ o s, EqV6Run a b o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (EqV6Run.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem eq_v6_of_run {a b : Std.Array U8 16#usize} {out : Bool} {steps : Nat}
    (run : EqV6Run a b out steps) : datagram.eq_v6 a b = ok out := by
  unfold datagram.eq_v6
  match run with
  | .mk (loop := hl) => exact (eq_v6_loop_iff a b 0#usize out).mpr ⟨_, hl⟩

/-- `datagram::eq_v6` returns `out` if and only if an `EqV6Run` yields `out`. -/
theorem eq_v6_effect (a b : Std.Array U8 16#usize) (out : Bool) :
    datagram.eq_v6 a b = ok out ↔ EqV6Run a b out (eqV6Steps a b) :=
  ⟨eq_v6_to_run, eq_v6_of_run⟩

end ProtoUdpEffect
