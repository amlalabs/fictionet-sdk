module

public import FictionetProtoUdp.Groups.datagram_contains_v6_loop
public import ProtoUdp.Effect.IsV6Eq
public import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `datagram::contains_v6`, the one place proofs read it

`contains_v6` scans `addresses` for an IPv6 entry matching `target` via
`is_v6_eq`, returning `true` on the first match and `false` otherwise.

`contains_v6_effect` states its run as `ContainsV6Run` (built from
`ContainsV6LoopRun` via `Loop.LoopSearchSteps`), carrying the exact step count.
This is the only file that unfolds `datagram.contains_v6` or names
`datagram.contains_v6_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Entry `i` matches IPv6 `target`: the search stops with `true`. -/
inductive ContainsV6Hit (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize)
    (i : Usize) : Bool → Nat → Prop
  | mk {ia : datagram.IpAddress} {we : Nat}
      (at_i : Slice.index_usize addresses i = ok ia)
      (matched : IsV6EqRun ia target true we) :
      ContainsV6Hit addresses target i true we

/-- Entry `i` does not match IPv6 `target`: the search continues to `i + 1`. -/
inductive ContainsV6Skip (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize)
    (i : Usize) : Nat → Prop
  | mk {ia : datagram.IpAddress} {we : Nat}
      (at_i : Slice.index_usize addresses i = ok ia)
      (missed : IsV6EqRun ia target false we) :
      ContainsV6Skip addresses target i we

/-- What a run of `contains_v6`'s loop answers and the steps it takes. -/
abbrev ContainsV6LoopRun (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize) :
    Usize → Bool → Nat → Prop :=
  Loop.LoopSearchSteps (Slice.len addresses)
    (ContainsV6Skip addresses target) (ContainsV6Hit addresses target) false

private theorem contains_v6_hit_det {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 16#usize} {i : Usize} {r1 r2 : Bool} {w1 w2 : Nat}
    (h1 : ContainsV6Hit addresses target i r1 w1) (h2 : ContainsV6Hit addresses target i r2 w2) :
    r1 = r2 ∧ w1 = w2 := by
  match h1, h2 with
  | .mk (at_i := ha1) (matched := hm1), .mk (at_i := ha2) (matched := hm2) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    obtain ⟨_, rfl⟩ := IsV6EqRun.det hm1 hm2
    exact ⟨rfl, rfl⟩

private theorem contains_v6_skip_det {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 16#usize} {i : Usize} {w1 w2 : Nat}
    (h1 : ContainsV6Skip addresses target i w1) (h2 : ContainsV6Skip addresses target i w2) :
    w1 = w2 := by
  match h1, h2 with
  | .mk (at_i := ha1) (missed := hm1), .mk (at_i := ha2) (missed := hm2) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    exact (IsV6EqRun.det hm1 hm2).2

private theorem contains_v6_hit_skip_absurd {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 16#usize} {i : Usize} {r : Bool} {w1 w2 : Nat}
    (hh : ContainsV6Hit addresses target i r w1) (hs : ContainsV6Skip addresses target i w2) :
    False := by
  match hh, hs with
  | .mk (at_i := ha1) (matched := hm1), .mk (at_i := ha2) (missed := hm2) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    exact absurd (IsV6EqRun.det hm1 hm2).1 (by decide)

/-- Every run of `contains_v6`'s loop produces the same result and step count. -/
theorem ContainsV6LoopRun.det {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 16#usize} {i : Usize} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : ContainsV6LoopRun addresses target i out1 s1)
    (r2 : ContainsV6LoopRun addresses target i out2 s2) :
    out1 = out2 ∧ s1 = s2 :=
  Loop.LoopSearchSteps.det r1 r2
    (fun _ _ _ h1 h2 => contains_v6_skip_det h1 h2)
    (fun _ _ _ _ _ h1 h2 => contains_v6_hit_det h1 h2)
    (fun _ _ _ _ hs hh => contains_v6_hit_skip_absurd hh hs)

private theorem contains_v6_loop_iff (addresses : Slice datagram.IpAddress)
    (target : Std.Array U8 16#usize) (i : Usize) (out : Bool) :
    datagram.contains_v6_loop addresses target i = ok out ↔
      ∃ steps, ContainsV6LoopRun addresses target i out steps := by
  refine Loop.loopSearchSteps_iff (datagram.contains_v6_loop addresses target) (Slice.len addresses)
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
        exact Or.inl ⟨_, .mk hia hrb⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h2
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨⟨_, .mk hia hrb⟩, hrest⟩
    · rintro (⟨_, hh⟩ | ⟨⟨_, hs⟩, hrest⟩)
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

/-- What a run of `datagram::contains_v6` answers and the steps it takes. -/
inductive ContainsV6Run (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize) :
    Bool → Nat → Prop
  | mk {out : Bool} {wl : Nat}
      (loop : ContainsV6LoopRun addresses target 0#usize out wl) :
      ContainsV6Run addresses target out (1 + wl)

/-- Every run of `datagram::contains_v6` produces the same result and step count. -/
theorem ContainsV6Run.det {addresses : Slice datagram.IpAddress}
    {target : Std.Array U8 16#usize} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : ContainsV6Run addresses target out1 s1)
    (r2 : ContainsV6Run addresses target out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (loop := hl1), .mk (loop := hl2) =>
    obtain ⟨rfl, rfl⟩ := ContainsV6LoopRun.det hl1 hl2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::contains_v6` from its inputs. -/
noncomputable def containsV6Steps (addresses : Slice datagram.IpAddress)
    (target : Std.Array U8 16#usize) : Nat :=
  open Classical in
  if h : ∃ out w, ContainsV6Run addresses target out w then
    h.choose_spec.choose
  else 0

theorem contains_v6_to_run {addresses : Slice datagram.IpAddress} {target : Std.Array U8 16#usize}
    {out : Bool} (h : datagram.contains_v6 addresses target = ok out) :
    ContainsV6Run addresses target out (containsV6Steps addresses target) := by
  have hrun : ∃ w, ContainsV6Run addresses target out w := by
    unfold datagram.contains_v6 at h
    obtain ⟨wl, hrl⟩ := (contains_v6_loop_iff addresses target 0#usize out).mp h
    exact ⟨_, .mk hrl⟩
  obtain ⟨w, run⟩ := hrun
  have hst : containsV6Steps addresses target = w := by
    unfold containsV6Steps
    have hex : ∃ o s, ContainsV6Run addresses target o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (ContainsV6Run.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem contains_v6_of_run {addresses : Slice datagram.IpAddress} {target : Std.Array U8 16#usize}
    {out : Bool} {steps : Nat} (run : ContainsV6Run addresses target out steps) :
    datagram.contains_v6 addresses target = ok out := by
  unfold datagram.contains_v6
  match run with
  | .mk (loop := hl) => exact (contains_v6_loop_iff addresses target 0#usize out).mpr ⟨_, hl⟩

/-- `datagram::contains_v6` returns `out` if and only if a `ContainsV6Run` yields `out`. -/
theorem contains_v6_effect (addresses : Slice datagram.IpAddress) (target : Std.Array U8 16#usize)
    (out : Bool) :
    datagram.contains_v6 addresses target = ok out ↔
      ContainsV6Run addresses target out (containsV6Steps addresses target) :=
  ⟨contains_v6_to_run, contains_v6_of_run⟩

end ProtoUdpEffect
