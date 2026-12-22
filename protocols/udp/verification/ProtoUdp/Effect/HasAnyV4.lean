module

public import FictionetProtoUdp.Groups.datagram_has_any_v4_loop
public import ProtoUdp.Effect.IsV4Addr
public import CoreProofs.Lemmas.Loop.For
import Library
import all FictionetProtoUdp.Groups.datagram_has_any_v4_loop

/-! # `datagram::has_any_v4`, the one place proofs read it

`has_any_v4` scans `addresses` for any IPv4 entry via `is_v4_addr`, returning
`true` on the first IPv4 entry and `false` if none is present.

`has_any_v4_effect` states its run as `HasAnyV4Run` (built from
`HasAnyV4LoopRun` via `Loop.LoopFirst`). This is the only file that unfolds
`datagram.has_any_v4` or names `datagram.has_any_v4_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Entry `i` is an IPv4 address: the search stops with `true`. -/
inductive HasAnyV4Hit (addresses : Slice datagram.IpAddress) (i : Usize) : Bool → Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (is_v4 : isV4AddrValue ia = true) :
      HasAnyV4Hit addresses i true

/-- Entry `i` is not an IPv4 address: the search continues to `i + 1`. -/
inductive HasAnyV4Skip (addresses : Slice datagram.IpAddress) (i : Usize) : Prop
  | mk {ia : datagram.IpAddress}
      (at_i : Slice.index_usize addresses i = ok ia)
      (not_v4 : isV4AddrValue ia = false) :
      HasAnyV4Skip addresses i

/-- What a run of `has_any_v4`'s loop answers. -/
abbrev HasAnyV4LoopRun (addresses : Slice datagram.IpAddress) : Usize → Bool → Prop :=
  Loop.LoopFirst (Slice.len addresses)
    (HasAnyV4Skip addresses) (HasAnyV4Hit addresses) false

private theorem has_any_v4_hit_skip_absurd {addresses : Slice datagram.IpAddress}
    {i : Usize} {r : Bool}
    (hh : HasAnyV4Hit addresses i r) (hs : HasAnyV4Skip addresses i) : False := by
  match hh, hs with
  | .mk (at_i := ha1) (is_v4 := hv1), .mk (at_i := ha2) (not_v4 := hv2) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hv1] at hv2
    exact absurd hv2 (by decide)

private theorem has_any_v4_loop_iff (addresses : Slice datagram.IpAddress)
    (i : Usize) (out : Bool) :
    datagram.has_any_v4_loop addresses i = ok out ↔
      HasAnyV4LoopRun addresses i out := by
  refine Loop.loopSearch_iff (datagram.has_any_v4_loop addresses) (Slice.len addresses)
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
        exact Or.inl (.mk hia hm)
      | false =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h1
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨.mk hia hm, hrest⟩
    · rintro (hh | ⟨hs, hrest⟩)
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

/-- What a run of `datagram::has_any_v4` answers. -/
inductive HasAnyV4Run (addresses : Slice datagram.IpAddress) : Bool → Prop
  | mk {out : Bool}
      (loop : HasAnyV4LoopRun addresses 0#usize out) :
      HasAnyV4Run addresses out

theorem has_any_v4_to_run {addresses : Slice datagram.IpAddress} {out : Bool}
    (h : datagram.has_any_v4 addresses = ok out) :
    HasAnyV4Run addresses out := by
  unfold datagram.has_any_v4 at h
  have hrl := (has_any_v4_loop_iff addresses 0#usize out).mp h
  exact .mk hrl

theorem has_any_v4_of_run {addresses : Slice datagram.IpAddress} {out : Bool}
    (run : HasAnyV4Run addresses out) : datagram.has_any_v4 addresses = ok out := by
  unfold datagram.has_any_v4
  match run with
  | .mk (loop := hl) => exact (has_any_v4_loop_iff addresses 0#usize out).mpr hl

/-- `datagram::has_any_v4` returns `out` if and only if a `HasAnyV4Run` yields `out`. -/
theorem has_any_v4_effect (addresses : Slice datagram.IpAddress) (out : Bool) :
    datagram.has_any_v4 addresses = ok out ↔
      HasAnyV4Run addresses out :=
  ⟨has_any_v4_to_run, has_any_v4_of_run⟩

end ProtoUdpEffect
