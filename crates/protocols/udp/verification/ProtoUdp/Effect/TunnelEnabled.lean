module

public import FictionetProtoUdp.Groups.datagram_tunnel_enabled_loop
public import CoreProofs.Lemmas.Loop.For
import Library
import all FictionetProtoUdp.Groups.datagram_tunnel_enabled_loop

/-! # `datagram::tunnel_enabled`, the one place proofs read it

`tunnel_enabled` scans `entries` for a port range containing `port`, returning
`true` on the first match and `false` if no entry contains `port`.

`tunnel_enabled_effect` states its run as `TunnelEnabledRun` (built from
`TunnelEnabledLoopRun` via `Loop.LoopFirst`). This is the only file that unfolds
`datagram.tunnel_enabled` or names `datagram.tunnel_enabled_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Entry `i` covers `port`: the search stops with `true`. -/
inductive TunnelEnabledHit (entries : Slice datagram.TunnelRange) (port : Std.U16) (i : Usize) :
    Bool → Prop
  | mk {entry : datagram.TunnelRange}
      (at_i : Slice.index_usize entries i = ok entry)
      (in_range : ((entry.low <= port) && (port <= entry.high)) = true) :
      TunnelEnabledHit entries port i true

/-- Entry `i` does not cover `port`: the search continues to `i + 1`. -/
inductive TunnelEnabledSkip (entries : Slice datagram.TunnelRange) (port : Std.U16) (i : Usize) :
    Prop
  | mk {entry : datagram.TunnelRange}
      (at_i : Slice.index_usize entries i = ok entry)
      (out_of_range : ((entry.low <= port) && (port <= entry.high)) = false) :
      TunnelEnabledSkip entries port i

/-- What a run of `tunnel_enabled`'s loop answers. -/
abbrev TunnelEnabledLoopRun (entries : Slice datagram.TunnelRange) (port : Std.U16) :
    Usize → Bool → Prop :=
  Loop.LoopFirst (Slice.len entries)
    (TunnelEnabledSkip entries port) (TunnelEnabledHit entries port) false

private theorem tunnel_hit_skip_absurd {entries : Slice datagram.TunnelRange} {port : Std.U16}
    {i : Usize} {r : Bool}
    (hh : TunnelEnabledHit entries port i r) (hs : TunnelEnabledSkip entries port i) :
    False := by
  match hh, hs with
  | .mk (at_i := ha1) (in_range := hin), .mk (at_i := ha2) (out_of_range := hout) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hin] at hout
    exact absurd hout (by decide)

private theorem tunnel_enabled_loop_iff (entries : Slice datagram.TunnelRange) (port : Std.U16)
    (i : Usize) (out : Bool) :
    datagram.tunnel_enabled_loop entries port i = ok out ↔
      TunnelEnabledLoopRun entries port i out := by
  refine Loop.loopSearch_iff (datagram.tunnel_enabled_loop entries port) (Slice.len entries)
    (TunnelEnabledSkip entries port) (TunnelEnabledHit entries port) false ?_ ?_ i out
  · intro j r past
    have hnot : ¬ j < Slice.len entries := fun h => past (by scalar_tac)
    conv_lhs => rw [datagram.tunnel_enabled_loop]
    simp only [hnot, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro j j1 r below inc
    have hlt : j < Slice.len entries := by scalar_tac
    conv_lhs => rw [datagram.tunnel_enabled_loop]
    simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨entry, he, h1⟩ := Library.bind_ok_inv h
      cases hcond : ((entry.low <= port) && (port <= entry.high)) with
      | true =>
        simp only [hcond, ↓reduceIte, Result.ok.injEq] at h1
        subst h1
        exact Or.inl (.mk he hcond)
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h1
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨.mk he hcond, hrest⟩
    · rintro (hh | ⟨hs, hrest⟩)
      · match hh with
        | .mk (at_i := he) (in_range := hcond) =>
          rw [he, bind_ok]
          simp only [hcond, ↓reduceIte]
      · match hs with
        | .mk (at_i := he) (out_of_range := hcond) =>
          rw [he, bind_ok]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          rw [inc, bind_ok]
          exact hrest

/-- What a run of `datagram::tunnel_enabled` answers. -/
inductive TunnelEnabledRun (entries : Slice datagram.TunnelRange) (port : Std.U16) :
    Bool → Prop
  | mk {out : Bool}
      (loop : TunnelEnabledLoopRun entries port 0#usize out) :
      TunnelEnabledRun entries port out

theorem tunnel_enabled_to_run {entries : Slice datagram.TunnelRange} {port : Std.U16} {out : Bool}
    (h : datagram.tunnel_enabled entries port = ok out) :
    TunnelEnabledRun entries port out := by
  unfold datagram.tunnel_enabled at h
  have hrl := (tunnel_enabled_loop_iff entries port 0#usize out).mp h
  exact .mk hrl

theorem tunnel_enabled_of_run {entries : Slice datagram.TunnelRange} {port : Std.U16}
    {out : Bool} (run : TunnelEnabledRun entries port out) :
    datagram.tunnel_enabled entries port = ok out := by
  unfold datagram.tunnel_enabled
  match run with
  | .mk (loop := hl) => exact (tunnel_enabled_loop_iff entries port 0#usize out).mpr hl

/-- `datagram::tunnel_enabled` returns `out` if and only if a
`TunnelEnabledRun` yields `out`. -/
theorem tunnel_enabled_effect (entries : Slice datagram.TunnelRange) (port : Std.U16) (out : Bool) :
    datagram.tunnel_enabled entries port = ok out ↔
      TunnelEnabledRun entries port out :=
  ⟨tunnel_enabled_to_run, tunnel_enabled_of_run⟩

end ProtoUdpEffect
