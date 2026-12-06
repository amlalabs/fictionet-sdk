module

public import FictionetProtoUdp.Groups.datagram_has_any_v4_loop
public import ProtoUdp.Effect.IsV4Addr
public import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `datagram::has_any_v4`, the one place proofs read it

`has_any_v4` scans `addresses` for any IPv4 entry via `is_v4_addr`, returning
`true` on the first IPv4 entry and `false` if none is present.

`has_any_v4_effect` states its run as `HasAnyV4Run` (built from
`HasAnyV4LoopRun` via `Loop.LoopSearchSteps`), carrying the exact step count.
This is the only file that unfolds `datagram.has_any_v4` or names
`datagram.has_any_v4_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Entry `i` is an IPv4 address: the search stops with `true`. -/
inductive HasAnyV4Hit (addresses : Slice datagram.IpAddress) (i : Usize) : Bool → Nat → Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (is_v4 : isV4AddrValue ia = true) :
      HasAnyV4Hit addresses i true 1

/-- Entry `i` is not an IPv4 address: the search continues to `i + 1`. -/
inductive HasAnyV4Skip (addresses : Slice datagram.IpAddress) (i : Usize) : Nat → Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (not_v4 : isV4AddrValue ia = false) :
      HasAnyV4Skip addresses i 1

/-- What a run of `has_any_v4`'s loop answers and the steps it takes. -/
abbrev HasAnyV4LoopRun (addresses : Slice datagram.IpAddress) : Usize → Bool → Nat → Prop :=
  Loop.LoopSearchSteps (Slice.len addresses)
    (HasAnyV4Skip addresses) (HasAnyV4Hit addresses) false

private theorem has_any_v4_hit_skip_absurd {addresses : Slice datagram.IpAddress}
    {i : Usize} {r : Bool} {w1 w2 : Nat}
    (hh : HasAnyV4Hit addresses i r w1) (hs : HasAnyV4Skip addresses i w2) : False := by
  match hh, hs with
  | .mk (at_i := ha1) (is_v4 := hv1), .mk (at_i := ha2) (not_v4 := hv2) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hv1] at hv2
    exact absurd hv2 (by decide)

/-- Every run of `has_any_v4`'s loop produces the same result and step count. -/
theorem HasAnyV4LoopRun.det {addresses : Slice datagram.IpAddress} {i : Usize}
    {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : HasAnyV4LoopRun addresses i out1 s1) (r2 : HasAnyV4LoopRun addresses i out2 s2) :
    out1 = out2 ∧ s1 = s2 :=
  Loop.LoopSearchSteps.det r1 r2
    (fun _ _ _ h1 h2 => match h1, h2 with | .mk .., .mk .. => rfl)
    (fun _ _ _ _ _ h1 h2 => match h1, h2 with | .mk .., .mk .. => ⟨rfl, rfl⟩)
    (fun _ _ _ _ hs hh => has_any_v4_hit_skip_absurd hh hs)

private theorem has_any_v4_loop_iff (addresses : Slice datagram.IpAddress)
    (i : Usize) (out : Bool) :
    datagram.has_any_v4_loop addresses i = ok out ↔
      ∃ steps, HasAnyV4LoopRun addresses i out steps := by
  refine Loop.loopSearchSteps_iff (datagram.has_any_v4_loop addresses) (Slice.len addresses)
    (HasAnyV4Skip addresses) (HasAnyV4Hit addresses) false ?_ ?_ i out
  · intro j r past
    have hnot : ¬ j < Slice.len addresses := fun h => past (by scalar_tac)
    conv_lhs => rw [datagram.has_any_v4_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro j j1 r below inc
    have hlt : j < Slice.len addresses := by scalar_tac
    conv_lhs => rw [datagram.has_any_v4_loop]
    simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨ia, hia, h1⟩ := Library.bind_ok_inv h
      rw [is_v4_addr_eq, bind_ok] at h1
      cases hm : isV4AddrValue ia with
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
        | .mk (at_i := hia) (is_v4 := hm) =>
          rw [hia, bind_ok, is_v4_addr_eq, bind_ok]
          simp only [hm, ↓reduceIte]
      · match hs with
        | .mk (at_i := hia) (not_v4 := hm) =>
          rw [hia, bind_ok, is_v4_addr_eq, bind_ok]
          simp only [hm, Bool.false_eq_true, ↓reduceIte]
          rw [inc, bind_ok]
          exact hrest

/-- What a run of `datagram::has_any_v4` answers and the steps it takes. -/
inductive HasAnyV4Run (addresses : Slice datagram.IpAddress) : Bool → Nat → Prop
  | mk {out : Bool} {wl : Nat}
      (loop : HasAnyV4LoopRun addresses 0#usize out wl) :
      HasAnyV4Run addresses out (1 + wl)

/-- Every run of `datagram::has_any_v4` produces the same result and step count. -/
theorem HasAnyV4Run.det {addresses : Slice datagram.IpAddress} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : HasAnyV4Run addresses out1 s1) (r2 : HasAnyV4Run addresses out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (loop := hl1), .mk (loop := hl2) =>
    obtain ⟨rfl, rfl⟩ := HasAnyV4LoopRun.det hl1 hl2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::has_any_v4` from its input. -/
noncomputable def hasAnyV4Steps (addresses : Slice datagram.IpAddress) : Nat :=
  open Classical in
  if h : ∃ out w, HasAnyV4Run addresses out w then
    h.choose_spec.choose
  else 0

theorem has_any_v4_to_run {addresses : Slice datagram.IpAddress} {out : Bool}
    (h : datagram.has_any_v4 addresses = ok out) :
    HasAnyV4Run addresses out (hasAnyV4Steps addresses) := by
  have hrun : ∃ w, HasAnyV4Run addresses out w := by
    unfold datagram.has_any_v4 at h
    obtain ⟨wl, hrl⟩ := (has_any_v4_loop_iff addresses 0#usize out).mp h
    exact ⟨_, .mk hrl⟩
  obtain ⟨w, run⟩ := hrun
  have hst : hasAnyV4Steps addresses = w := by
    unfold hasAnyV4Steps
    have hex : ∃ o s, HasAnyV4Run addresses o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (HasAnyV4Run.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem has_any_v4_of_run {addresses : Slice datagram.IpAddress} {out : Bool} {steps : Nat}
    (run : HasAnyV4Run addresses out steps) : datagram.has_any_v4 addresses = ok out := by
  unfold datagram.has_any_v4
  match run with
  | .mk (loop := hl) => exact (has_any_v4_loop_iff addresses 0#usize out).mpr ⟨_, hl⟩

/-- `datagram::has_any_v4` returns `out` if and only if a `HasAnyV4Run` yields `out`. -/
theorem has_any_v4_effect (addresses : Slice datagram.IpAddress) (out : Bool) :
    datagram.has_any_v4 addresses = ok out ↔
      HasAnyV4Run addresses out (hasAnyV4Steps addresses) :=
  ⟨has_any_v4_to_run, has_any_v4_of_run⟩

end ProtoUdpEffect
