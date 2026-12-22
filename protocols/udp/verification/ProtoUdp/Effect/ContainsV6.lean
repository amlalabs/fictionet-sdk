module

public import FictionetProtoUdp.Groups.datagram_contains_v6_loop
public import ProtoUdp.Effect.IsV6Eq
public import CoreProofs.Lemmas.Loop.For
import Library
import all FictionetProtoUdp.Groups.datagram_contains_v6_loop

/-! # `datagram::contains_v6`, the one place proofs read it

`contains_v6` scans `addresses` for an IPv6 entry matching `target` via
`is_v6_eq`, returning `true` on the first match and `false` otherwise.

`contains_v6_effect` states its run as `ContainsV6Run` (built from
`ContainsV6LoopRun` via `Loop.LoopFirst`). This is the only file that unfolds
`datagram.contains_v6` or names `datagram.contains_v6_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Entry `i` matches IPv6 `target`: the search stops with `true`. -/
inductive ContainsV6Hit (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize)
    (i : Usize) : Bool → Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (matched : IsV6EqRun ia target true) :
      ContainsV6Hit addresses target i true

/-- Entry `i` does not match IPv6 `target`: the search continues to `i + 1`. -/
inductive ContainsV6Skip (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize)
    (i : Usize) : Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (missed : IsV6EqRun ia target false) :
      ContainsV6Skip addresses target i

/-- What a run of `contains_v6`'s loop answers. -/
abbrev ContainsV6LoopRun (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize) :
    Usize → Bool → Prop :=
  Loop.LoopFirst (Slice.len addresses)
    (ContainsV6Skip addresses target) (ContainsV6Hit addresses target) false

private theorem contains_v6_hit_skip_absurd {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 16#usize} {i : Usize} {r : Bool}
    (hh : ContainsV6Hit addresses target i r) (hs : ContainsV6Skip addresses target i) :
    False := by
  match hh, hs with
  | .mk (at_i := ha1) (matched := hm1), .mk (at_i := ha2) (missed := hm2) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    exact absurd (Library.ok_inj ((is_v6_eq_of_run hm1).symm.trans (is_v6_eq_of_run hm2))) (by decide)

private theorem contains_v6_loop_iff (addresses : Slice datagram.IpAddress)
    (target : Std.Array U8 16#usize) (i : Usize) (out : Bool) :
    datagram.contains_v6_loop addresses target i = ok out ↔
      ContainsV6LoopRun addresses target i out := by
  refine Loop.loopSearch_iff (datagram.contains_v6_loop addresses target) (Slice.len addresses)
    (ContainsV6Skip addresses target) (ContainsV6Hit addresses target) false ?_ ?_ i out
  · intro j r past
    have hnot : ¬ j < Slice.len addresses := fun h => past (by scalar_tac)
    conv_lhs => rw [datagram.contains_v6_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro j j1 r below inc
    have hlt : j < Slice.len addresses := by scalar_tac
    conv_lhs => rw [datagram.contains_v6_loop]
    simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨ia, hia, h1⟩ := Library.bind_ok_inv h
      obtain ⟨b, hb, h2⟩ := Library.bind_ok_inv h1
      have hrb := is_v6_eq_to_run hb
      cases b with
      | true =>
        simp only [↓reduceIte, Result.ok.injEq] at h2
        subst h2
        exact Or.inl (.mk hia hrb)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h2
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨.mk hia hrb, hrest⟩
    · rintro (hh | ⟨hs, hrest⟩)
      · match hh with
        | .mk (at_i := hia) (matched := hm) =>
          rw [hia, bind_ok, is_v6_eq_of_run hm, bind_ok]
          simp only [↓reduceIte]
      · match hs with
        | .mk (at_i := hia) (missed := hm) =>
          rw [hia, bind_ok, is_v6_eq_of_run hm, bind_ok]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [inc, bind_ok]
          exact hrest

/-- What a run of `datagram::contains_v6` answers. -/
inductive ContainsV6Run (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize) :
    Bool → Prop
  | mk {out : Bool}
      (loop : ContainsV6LoopRun addresses target 0#usize out) :
      ContainsV6Run addresses target out

theorem contains_v6_to_run {addresses : Slice datagram.IpAddress} {target : Std.Array U8 16#usize}
    {out : Bool} (h : datagram.contains_v6 addresses target = ok out) :
    ContainsV6Run addresses target out := by
  unfold datagram.contains_v6 at h
  have hrl := (contains_v6_loop_iff addresses target 0#usize out).mp h
  exact .mk hrl

theorem contains_v6_of_run {addresses : Slice datagram.IpAddress} {target : Std.Array U8 16#usize}
    {out : Bool} (run : ContainsV6Run addresses target out) :
    datagram.contains_v6 addresses target = ok out := by
  unfold datagram.contains_v6
  match run with
  | .mk (loop := hl) => exact (contains_v6_loop_iff addresses target 0#usize out).mpr hl

/-- `datagram::contains_v6` returns `out` if and only if a `ContainsV6Run` yields `out`. -/
theorem contains_v6_effect (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize)
    (out : Bool) :
    datagram.contains_v6 addresses target = ok out ↔
      ContainsV6Run addresses target out :=
  ⟨contains_v6_to_run, contains_v6_of_run⟩

end ProtoUdpEffect
