module

public import FictionetProtoUdp.Groups.datagram_contains_v4_loop
public import ProtoUdp.Effect.IsV4Eq
public import CoreProofs.Lemmas.Loop.For
import Library
import all FictionetProtoUdp.Groups.datagram_contains_v4_loop

/-! # `datagram::contains_v4`, the one place proofs read it

`contains_v4` scans `addresses` for an IPv4 entry matching `target` via
`is_v4_eq`, returning `true` on the first match and `false` otherwise.

`contains_v4_effect` states its run as `ContainsV4Run` (built from
`ContainsV4LoopRun` via `Loop.LoopFirst`). This is the only file that unfolds
`datagram.contains_v4` or names `datagram.contains_v4_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Entry `i` matches IPv4 `target`: the search stops with `true`. -/
inductive ContainsV4Hit (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize)
    (i : Usize) : Bool → Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (matched : isV4EqValue ia target = true) :
      ContainsV4Hit addresses target i true

/-- Entry `i` does not match IPv4 `target`: the search continues to `i + 1`. -/
inductive ContainsV4Skip (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize)
    (i : Usize) : Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (missed : isV4EqValue ia target = false) :
      ContainsV4Skip addresses target i

/-- What a run of `contains_v4`'s loop answers. -/
abbrev ContainsV4LoopRun (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize) :
    Usize → Bool → Prop :=
  Loop.LoopFirst (Slice.len addresses)
    (ContainsV4Skip addresses target) (ContainsV4Hit addresses target) false

private theorem contains_v4_hit_skip_absurd {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 4#usize} {i : Usize} {r : Bool}
    (hh : ContainsV4Hit addresses target i r) (hs : ContainsV4Skip addresses target i) :
    False := by
  match hh, hs with
  | .mk (at_i := ha1) (matched := hm), .mk (at_i := ha2) (missed := hms) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hm] at hms
    exact absurd hms (by decide)

private theorem contains_v4_loop_iff (addresses : Slice datagram.IpAddress)
    (target : Std.Array U8 4#usize) (i : Usize) (out : Bool) :
    datagram.contains_v4_loop addresses target i = ok out ↔
      ContainsV4LoopRun addresses target i out := by
  refine Loop.loopSearch_iff (datagram.contains_v4_loop addresses target) (Slice.len addresses)
    (ContainsV4Skip addresses target) (ContainsV4Hit addresses target) false ?_ ?_ i out
  · intro j r past
    have hnot : ¬ j < Slice.len addresses := fun h => past (by scalar_tac)
    conv_lhs => rw [datagram.contains_v4_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro j j1 r below inc
    have hlt : j < Slice.len addresses := by scalar_tac
    conv_lhs => rw [datagram.contains_v4_loop]
    simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨ia, hia, h1⟩ := Library.bind_ok_inv h
      rw [is_v4_eq_eq, bind_ok] at h1
      cases hm : isV4EqValue ia target with
      | true =>
        simp only [hm, ↓reduceIte, Result.ok.injEq] at h1
        subst h1
        exact Or.inl (.mk hia hm)
      | false =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h1
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨.mk hia hm, hrest⟩
    · rintro (hh | ⟨hs, hrest⟩)
      · match hh with
        | .mk (at_i := hia) (matched := hm) =>
          rw [hia, bind_ok, is_v4_eq_eq, bind_ok]
          simp only [hm, ↓reduceIte]
      · match hs with
        | .mk (at_i := hia) (missed := hm) =>
          rw [hia, bind_ok, is_v4_eq_eq, bind_ok]
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          rw [inc, bind_ok]
          exact hrest

/-- What a run of `datagram::contains_v4` answers. -/
inductive ContainsV4Run (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize) :
    Bool → Prop
  | mk {out : Bool}
      (loop : ContainsV4LoopRun addresses target 0#usize out) :
      ContainsV4Run addresses target out

theorem contains_v4_to_run {addresses : Slice datagram.IpAddress} {target : Std.Array U8 4#usize}
    {out : Bool} (h : datagram.contains_v4 addresses target = ok out) :
    ContainsV4Run addresses target out := by
  unfold datagram.contains_v4 at h
  have hrl := (contains_v4_loop_iff addresses target 0#usize out).mp h
  exact .mk hrl

theorem contains_v4_of_run {addresses : Slice datagram.IpAddress} {target : Std.Array U8 4#usize}
    {out : Bool} (run : ContainsV4Run addresses target out) :
    datagram.contains_v4 addresses target = ok out := by
  unfold datagram.contains_v4
  match run with
  | .mk (loop := hl) => exact (contains_v4_loop_iff addresses target 0#usize out).mpr hl

/-- `datagram::contains_v4` returns `out` if and only if a `ContainsV4Run` yields `out`. -/
theorem contains_v4_effect (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize)
    (out : Bool) :
    datagram.contains_v4 addresses target = ok out ↔
      ContainsV4Run addresses target out :=
  ⟨contains_v4_to_run, contains_v4_of_run⟩

end ProtoUdpEffect
