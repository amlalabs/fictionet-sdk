module

public import FictionetProtoUdp.Groups.datagram_tunnel_enabled_loop
public import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `datagram::tunnel_enabled`, the one place proofs read it

`tunnel_enabled` scans `entries` for a port range containing `port`, returning
`true` on the first match and `false` if no entry contains `port`.

`tunnel_enabled_effect` states its run as `TunnelEnabledRun` (built from
`TunnelEnabledLoopRun` via `Loop.LoopSearchSteps`), carrying the exact step
count. This is the only file that unfolds `datagram.tunnel_enabled` or names
`datagram.tunnel_enabled_loop`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Entry `i` covers `port`: the search stops with `true`. -/
inductive TunnelEnabledHit (entries : Slice datagram.TunnelRange) (port : Std.U16) (i : Usize) :
    Bool → Nat → Prop
  | mk {entry : datagram.TunnelRange}
      (at_i : Slice.index_usize entries i = ok entry)
      (in_range : ((entry.low <= port) && (port <= entry.high)) = true) :
      TunnelEnabledHit entries port i true 0

/-- Entry `i` does not cover `port`: the search continues to `i + 1`. -/
inductive TunnelEnabledSkip (entries : Slice datagram.TunnelRange) (port : Std.U16) (i : Usize) :
    Nat → Prop
  | mk {entry : datagram.TunnelRange}
      (at_i : Slice.index_usize entries i = ok entry)
      (out_of_range : ((entry.low <= port) && (port <= entry.high)) = false) :
      TunnelEnabledSkip entries port i 0

/-- What a run of `tunnel_enabled`'s loop answers and the steps it takes. -/
abbrev TunnelEnabledLoopRun (entries : Slice datagram.TunnelRange) (port : Std.U16) :
    Usize → Bool → Nat → Prop :=
  Loop.LoopSearchSteps (Slice.len entries)
    (TunnelEnabledSkip entries port) (TunnelEnabledHit entries port) false

private theorem tunnel_hit_skip_absurd {entries : Slice datagram.TunnelRange} {port : Std.U16}
    {i : Usize} {r : Bool} {w1 w2 : Nat}
    (hh : TunnelEnabledHit entries port i r w1) (hs : TunnelEnabledSkip entries port i w2) :
    False := by
  match hh, hs with
  | .mk (at_i := ha1) (in_range := hin), .mk (at_i := ha2) (out_of_range := hout) =>
    rw [ha1, Result.ok.injEq] at ha2; subst ha2
    rw [hin] at hout
    exact absurd hout (by decide)

/-- Every run of `tunnel_enabled`'s loop produces the same result and step count. -/
theorem TunnelEnabledLoopRun.det {entries : Slice datagram.TunnelRange} {port : Std.U16}
    {i : Usize} {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : TunnelEnabledLoopRun entries port i out1 s1)
    (r2 : TunnelEnabledLoopRun entries port i out2 s2) :
    out1 = out2 ∧ s1 = s2 :=
  Loop.LoopSearchSteps.det r1 r2
    (fun _ _ _ h1 h2 => match h1, h2 with | .mk .., .mk .. => rfl)
    (fun _ _ _ _ _ h1 h2 => match h1, h2 with | .mk .., .mk .. => ⟨rfl, rfl⟩)
    (fun _ _ _ _ hs hh => tunnel_hit_skip_absurd hh hs)

private theorem tunnel_enabled_loop_iff (entries : Slice datagram.TunnelRange) (port : Std.U16)
    (i : Usize) (out : Bool) :
    datagram.tunnel_enabled_loop entries port i = ok out ↔
      ∃ steps, TunnelEnabledLoopRun entries port i out steps := by
  refine Loop.loopSearchSteps_iff (datagram.tunnel_enabled_loop entries port) (Slice.len entries)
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
        exact Or.inl ⟨0, .mk he hcond⟩
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨j2, hj2, hrest⟩ := Library.bind_ok_inv h1
        rw [inc] at hj2
        cases Library.ok_inj hj2
        exact Or.inr ⟨⟨0, .mk he hcond⟩, hrest⟩
    · rintro (⟨_, hh⟩ | ⟨⟨_, hs⟩, hrest⟩)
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

/-- What a run of `datagram::tunnel_enabled` answers and the steps it takes. -/
inductive TunnelEnabledRun (entries : Slice datagram.TunnelRange) (port : Std.U16) :
    Bool → Nat → Prop
  | mk {out : Bool} {wl : Nat}
      (loop : TunnelEnabledLoopRun entries port 0#usize out wl) :
      TunnelEnabledRun entries port out (1 + wl)

/-- Every run of `datagram::tunnel_enabled` produces the same result and step count. -/
theorem TunnelEnabledRun.det {entries : Slice datagram.TunnelRange} {port : Std.U16}
    {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : TunnelEnabledRun entries port out1 s1)
    (r2 : TunnelEnabledRun entries port out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (loop := hl1), .mk (loop := hl2) =>
    obtain ⟨rfl, rfl⟩ := TunnelEnabledLoopRun.det hl1 hl2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::tunnel_enabled` from its inputs. -/
noncomputable def tunnelEnabledSteps (entries : Slice datagram.TunnelRange)
    (port : Std.U16) : Nat :=
  open Classical in
  if h : ∃ out w, TunnelEnabledRun entries port out w then
    h.choose_spec.choose
  else 0

theorem tunnel_enabled_to_run {entries : Slice datagram.TunnelRange} {port : Std.U16} {out : Bool}
    (h : datagram.tunnel_enabled entries port = ok out) :
    TunnelEnabledRun entries port out (tunnelEnabledSteps entries port) := by
  have hrun : ∃ w, TunnelEnabledRun entries port out w := by
    unfold datagram.tunnel_enabled at h
    obtain ⟨wl, hrl⟩ := (tunnel_enabled_loop_iff entries port 0#usize out).mp h
    exact ⟨_, .mk hrl⟩
  obtain ⟨w, run⟩ := hrun
  have hst : tunnelEnabledSteps entries port = w := by
    unfold tunnelEnabledSteps
    have hex : ∃ o s, TunnelEnabledRun entries port o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (TunnelEnabledRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem tunnel_enabled_of_run {entries : Slice datagram.TunnelRange} {port : Std.U16}
    {out : Bool} {steps : Nat} (run : TunnelEnabledRun entries port out steps) :
    datagram.tunnel_enabled entries port = ok out := by
  unfold datagram.tunnel_enabled
  match run with
  | .mk (loop := hl) => exact (tunnel_enabled_loop_iff entries port 0#usize out).mpr ⟨_, hl⟩

/-- `datagram::tunnel_enabled` returns `out` if and only if a
`TunnelEnabledRun` yields `out`. -/
theorem tunnel_enabled_effect (entries : Slice datagram.TunnelRange) (port : Std.U16) (out : Bool) :
    datagram.tunnel_enabled entries port = ok out ↔
      TunnelEnabledRun entries port out (tunnelEnabledSteps entries port) :=
  ⟨tunnel_enabled_to_run, tunnel_enabled_of_run⟩

end ProtoUdpEffect
