module

public import FictionetProtoUdp.Groups.datagram_contains_v4_loop
public import ProtoUdp.Effect.IsV4Eq
public import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `datagram::contains_v4`, the one place proofs read it

`contains_v4` scans `addresses` for an IPv4 entry matching `target` via
`is_v4_eq`, returning `true` on the first match and `false` otherwise.

`contains_v4_effect` states its run as `ContainsV4Run` (built from
`ContainsV4LoopRun` via `Loop.LoopSearchSteps`), carrying the exact step count.
This is the only file that unfolds `datagram.contains_v4` or names
`datagram.contains_v4_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Entry `i` matches IPv4 `target`: the search stops with `true`. -/
inductive ContainsV4Hit (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize)
    (i : Usize) : Bool → Nat → Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (matched : isV4EqValue ia target = true) :
      ContainsV4Hit addresses target i true 1

/-- Entry `i` does not match IPv4 `target`: the search continues to `i + 1`. -/
inductive ContainsV4Skip (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize)
    (i : Usize) : Nat → Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (missed : isV4EqValue ia target = false) :
      ContainsV4Skip addresses target i 1

/-- What a run of `contains_v4`'s loop answers and the steps it takes. -/
abbrev ContainsV4LoopRun (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize) :
    Usize → Bool → Nat → Prop :=
  Loop.LoopSearchSteps (Slice.len addresses)
    (ContainsV4Skip addresses target) (ContainsV4Hit addresses target) false

private theorem contains_v4_hit_skip_absurd {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 4#usize} {i : Usize} {r : Bool} {w1 w2 : Nat}
    (hh : ContainsV4Hit addresses target i r w1) (hs : ContainsV4Skip addresses target i w2) :
    False := by
  match hh, hs with
  | .mk (at_i := ha1) (matched := hm), .mk (at_i := ha2) (missed := hms) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hm] at hms
    exact absurd hms (by decide)

/-- Every run of `contains_v4`'s loop produces the same result and step count. -/
theorem ContainsV4LoopRun.det {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 4#usize} {i : Usize} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : ContainsV4LoopRun addresses target i out1 s1)
    (r2 : ContainsV4LoopRun addresses target i out2 s2) :
    out1 = out2 ∧ s1 = s2 :=
  Loop.LoopSearchSteps.det r1 r2
    (fun _ _ _ h1 h2 => match h1, h2 with | .mk .., .mk .. => rfl)
    (fun _ _ _ _ _ h1 h2 => match h1, h2 with | .mk .., .mk .. => ⟨rfl, rfl⟩)
    (fun _ _ _ _ hs hh => contains_v4_hit_skip_absurd hh hs)

private theorem contains_v4_loop_iff (addresses : Slice datagram.IpAddress)
    (target : Std.Array U8 4#usize) (i : Usize) (out : Bool) :
    datagram.contains_v4_loop addresses target i = ok out ↔
      ∃ steps, ContainsV4LoopRun addresses target i out steps := by
  refine Loop.loopSearchSteps_iff (datagram.contains_v4_loop addresses target) (Slice.len addresses)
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
        exact Or.inl ⟨1, .mk hia hm⟩
      | false =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h1
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨⟨1, .mk hia hm⟩, hrest⟩
    · rintro (⟨_, hh⟩ | ⟨⟨_, hs⟩, hrest⟩)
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

/-- What a run of `datagram::contains_v4` answers and the steps it takes. -/
inductive ContainsV4Run (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize) :
    Bool → Nat → Prop
  | mk {out : Bool} {wl : Nat}
      (loop : ContainsV4LoopRun addresses target 0#usize out wl) :
      ContainsV4Run addresses target out (1 + wl)

/-- Every run of `datagram::contains_v4` produces the same result and step count. -/
theorem ContainsV4Run.det {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 4#usize} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : ContainsV4Run addresses target out1 s1)
    (r2 : ContainsV4Run addresses target out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (loop := hl1), .mk (loop := hl2) =>
    obtain ⟨rfl, rfl⟩ := ContainsV4LoopRun.det hl1 hl2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::contains_v4` from its inputs. -/
noncomputable def containsV4Steps (addresses : Slice datagram.IpAddress)
    (target : Std.Array U8 4#usize) : Nat :=
  open Classical in
  if h : ∃ out w, ContainsV4Run addresses target out w then
    h.choose_spec.choose
  else 0

theorem contains_v4_to_run {addresses : Slice datagram.IpAddress} {target : Std.Array U8 4#usize}
    {out : Bool} (h : datagram.contains_v4 addresses target = ok out) :
    ContainsV4Run addresses target out (containsV4Steps addresses target) := by
  have hrun : ∃ w, ContainsV4Run addresses target out w := by
    unfold datagram.contains_v4 at h
    obtain ⟨wl, hrl⟩ := (contains_v4_loop_iff addresses target 0#usize out).mp h
    exact ⟨_, .mk hrl⟩
  obtain ⟨w, run⟩ := hrun
  have hst : containsV4Steps addresses target = w := by
    unfold containsV4Steps
    have hex : ∃ o s, ContainsV4Run addresses target o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (ContainsV4Run.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem contains_v4_of_run {addresses : Slice datagram.IpAddress} {target : Std.Array U8 4#usize}
    {out : Bool} {steps : Nat} (run : ContainsV4Run addresses target out steps) :
    datagram.contains_v4 addresses target = ok out := by
  unfold datagram.contains_v4
  match run with
  | .mk (loop := hl) => exact (contains_v4_loop_iff addresses target 0#usize out).mpr ⟨_, hl⟩

/-- `datagram::contains_v4` returns `out` if and only if a `ContainsV4Run` yields `out`. -/
theorem contains_v4_effect (addresses : Slice datagram.IpAddress) (target : Std.Array U8 4#usize)
    (out : Bool) :
    datagram.contains_v4 addresses target = ok out ↔
      ContainsV4Run addresses target out (containsV4Steps addresses target) :=
  ⟨contains_v4_to_run, contains_v4_of_run⟩

end ProtoUdpEffect
