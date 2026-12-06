module

public import FictionetProtoUdp.Groups.datagram_may_omit_checksum
public import ProtoUdp.Effect.RoutingAddresses
public import ProtoUdp.Effect.MayOmitChecksum
public import ProtoUdp.Effect.Write
import Library

/-! # `datagram::write_recommended`, the one place proofs read it

`write_recommended` rejects requests with source port zero, checks
`may_omit_checksum` when `request.checksum` is `Omitted`, computes the
checksum addresses via `routing_addresses`, and writes the datagram via `write`.

`write_recommended_effect` states all four outcomes as `WriteRecommendedRun`,
carrying the step count of the call plus the helpers run on that branch. This
is the only file that unfolds `datagram.write_recommended`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Computing `routing_addresses` and writing the datagram. -/
inductive WriteRecommendedEmit (context : datagram.SendContext)
    (route : Slice (Std.Array U8 16#usize)) (segments_left : Usize)
    (request : datagram.SendRequest) (octets : Slice U8) :
    (Bool × Slice U8) → Nat → Prop
  | mk {addrs : datagram.Addresses} {out : Bool × Slice U8} {wr ww : Nat}
      (routing_run : RoutingAddressesRun context.addresses route segments_left addrs wr)
      (write_run : WriteRun addrs request.source_port request.destination_port
        request.checksum octets out ww) :
      WriteRecommendedEmit context route segments_left request octets out (wr + ww)

/-- What a run of `datagram::write_recommended` answers and the steps it takes. -/
inductive WriteRecommendedRun {T : Type} (inst : datagram.SendTunnels T)
    (context : datagram.SendContext) (route : Slice (Std.Array U8 16#usize))
    (segments_left : Usize) (tunnels : T) (request : datagram.SendRequest)
    (octets : Slice U8) : (Bool × Slice U8) → Nat → Prop
  | zero_source
      (src_zero : request.source_port = 0#u16) :
      WriteRecommendedRun inst context route segments_left tunnels request octets
        (false, octets) 1
  | computed {out : Bool × Slice U8} {we : Nat}
      (src_nonzero : request.source_port ≠ 0#u16)
      (is_computed : request.checksum = .Computed)
      (emit_run : WriteRecommendedEmit context route segments_left request octets out we) :
      WriteRecommendedRun inst context route segments_left tunnels request octets out (1 + we)
  | omitted_allowed {out : Bool × Slice U8} {wm we : Nat}
      (src_nonzero : request.source_port ≠ 0#u16)
      (is_omitted : request.checksum = .Omitted)
      (omit_run : MayOmitChecksumRun inst context tunnels
        request.source_port request.destination_port true wm)
      (emit_run : WriteRecommendedEmit context route segments_left request octets out we) :
      WriteRecommendedRun inst context route segments_left tunnels request octets out
        (1 + wm + we)
  | omitted_forbidden {wm : Nat}
      (src_nonzero : request.source_port ≠ 0#u16)
      (is_omitted : request.checksum = .Omitted)
      (omit_run : MayOmitChecksumRun inst context tunnels
        request.source_port request.destination_port false wm) :
      WriteRecommendedRun inst context route segments_left tunnels request octets
        (false, octets) (1 + wm)

private theorem write_recommended_emit_det {context : datagram.SendContext}
    {route : Slice (Std.Array U8 16#usize)} {segments_left : Usize}
    {request : datagram.SendRequest} {octets : Slice U8}
    {o1 o2 : Bool × Slice U8} {s1 s2 : Nat}
    (r1 : WriteRecommendedEmit context route segments_left request octets o1 s1)
    (r2 : WriteRecommendedEmit context route segments_left request octets o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .mk (routing_run := hr1) (write_run := hw1),
    .mk (routing_run := hr2) (write_run := hw2) =>
    obtain ⟨rfl, rfl⟩ := RoutingAddressesRun.det hr1 hr2
    obtain ⟨rfl, rfl⟩ := WriteRun.det hw1 hw2
    exact ⟨rfl, rfl⟩

/-- Every run of `datagram::write_recommended` produces the same pair and step count. -/
theorem WriteRecommendedRun.det {T : Type} {inst : datagram.SendTunnels T}
    {context : datagram.SendContext} {route : Slice (Std.Array U8 16#usize)}
    {segments_left : Usize} {tunnels : T} {request : datagram.SendRequest}
    {octets : Slice U8} {out1 out2 : Bool × Slice U8} {s1 s2 : Nat}
    (r1 : WriteRecommendedRun inst context route segments_left tunnels request octets out1 s1)
    (r2 : WriteRecommendedRun inst context route segments_left tunnels request octets out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .zero_source .., .zero_source .. => exact ⟨rfl, rfl⟩
  | .zero_source (src_zero := h1), .computed (src_nonzero := h2) .. => exact absurd h1 h2
  | .zero_source (src_zero := h1), .omitted_allowed (src_nonzero := h2) .. => exact absurd h1 h2
  | .zero_source (src_zero := h1), .omitted_forbidden (src_nonzero := h2) .. => exact absurd h1 h2
  | .computed (src_nonzero := h1) .., .zero_source (src_zero := h2) => exact absurd h2 h1
  | .computed (emit_run := he1) .., .computed (emit_run := he2) .. =>
    obtain ⟨rfl, rfl⟩ := write_recommended_emit_det he1 he2
    exact ⟨rfl, rfl⟩
  | .computed (is_computed := h1) .., .omitted_allowed (is_omitted := h2) .. =>
    rw [h1] at h2; cases h2
  | .computed (is_computed := h1) .., .omitted_forbidden (is_omitted := h2) .. =>
    rw [h1] at h2; cases h2
  | .omitted_allowed (src_nonzero := h1) .., .zero_source (src_zero := h2) => exact absurd h2 h1
  | .omitted_allowed (is_omitted := h1) .., .computed (is_computed := h2) .. =>
    rw [h1] at h2; cases h2
  | .omitted_allowed (omit_run := hm1) (emit_run := he1) ..,
    .omitted_allowed (omit_run := hm2) (emit_run := he2) .. =>
    obtain ⟨_, rfl⟩ := MayOmitChecksumRun.det hm1 hm2
    obtain ⟨rfl, rfl⟩ := write_recommended_emit_det he1 he2
    exact ⟨rfl, rfl⟩
  | .omitted_allowed (omit_run := hm1) .., .omitted_forbidden (omit_run := hm2) .. =>
    exact absurd (MayOmitChecksumRun.det hm1 hm2).1 (by decide)
  | .omitted_forbidden (src_nonzero := h1) .., .zero_source (src_zero := h2) => exact absurd h2 h1
  | .omitted_forbidden (is_omitted := h1) .., .computed (is_computed := h2) .. =>
    rw [h1] at h2; cases h2
  | .omitted_forbidden (omit_run := hm1) .., .omitted_allowed (omit_run := hm2) .. =>
    exact absurd (MayOmitChecksumRun.det hm1 hm2).1 (by decide)
  | .omitted_forbidden (omit_run := hm1) .., .omitted_forbidden (omit_run := hm2) .. =>
    obtain ⟨_, rfl⟩ := MayOmitChecksumRun.det hm1 hm2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::write_recommended` from its inputs. -/
noncomputable def writeRecommendedSteps {T : Type} (inst : datagram.SendTunnels T)
    (context : datagram.SendContext) (route : Slice (Std.Array U8 16#usize))
    (segments_left : Usize) (tunnels : T) (request : datagram.SendRequest)
    (octets : Slice U8) : Nat :=
  open Classical in
  if h : ∃ out w, WriteRecommendedRun inst context route segments_left tunnels request octets out w
  then h.choose_spec.choose
  else 0

theorem write_recommended_to_run {T : Type} {inst : datagram.SendTunnels T}
    {context : datagram.SendContext} {route : Slice (Std.Array U8 16#usize)}
    {segments_left : Usize} {tunnels : T} {request : datagram.SendRequest}
    {octets : Slice U8} {out : Bool × Slice U8}
    (h : datagram.write_recommended inst context route segments_left tunnels request octets = ok out) :
    WriteRecommendedRun inst context route segments_left tunnels request octets out
      (writeRecommendedSteps inst context route segments_left tunnels request octets) := by
  have hrun : ∃ w, WriteRecommendedRun inst context route segments_left tunnels request octets out w := by
    unfold datagram.write_recommended at h
    by_cases hsrc : request.source_port = 0#u16
    · simp only [hsrc, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact ⟨1, .zero_source hsrc⟩
    · simp only [hsrc, ↓reduceIte] at h
      cases hck : request.checksum with
      | Computed =>
        rw [hck] at h
        obtain ⟨addrs, ha, hw⟩ := Library.bind_ok_inv h
        have hra := routing_addresses_to_run ha
        have hrw := write_to_run (hck ▸ hw)
        exact ⟨_, .computed hsrc hck (.mk hra hrw)⟩
      | Omitted =>
        rw [hck] at h
        obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv h
        have hrm := may_omit_checksum_to_run hb
        cases b with
        | true =>
          simp only [↓reduceIte] at h1
          obtain ⟨addrs, ha, hw⟩ := Library.bind_ok_inv h1
          have hra := routing_addresses_to_run ha
          have hrw := write_to_run (hck ▸ hw)
          exact ⟨_, .omitted_allowed hsrc hck hrm (.mk hra hrw)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
          subst h1
          exact ⟨_, .omitted_forbidden hsrc hck hrm⟩
  obtain ⟨w, run⟩ := hrun
  have hst : writeRecommendedSteps inst context route segments_left tunnels request octets = w := by
    unfold writeRecommendedSteps
    have hex : ∃ o s, WriteRecommendedRun inst context route segments_left tunnels request octets o s :=
      ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (WriteRecommendedRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem write_recommended_of_run {T : Type} {inst : datagram.SendTunnels T}
    {context : datagram.SendContext} {route : Slice (Std.Array U8 16#usize)}
    {segments_left : Usize} {tunnels : T} {request : datagram.SendRequest}
    {octets : Slice U8} {out : Bool × Slice U8} {steps : Nat}
    (run : WriteRecommendedRun inst context route segments_left tunnels request octets out steps) :
    datagram.write_recommended inst context route segments_left tunnels request octets = ok out := by
  unfold datagram.write_recommended
  match run with
  | .zero_source (src_zero := hsrc) =>
    simp only [hsrc, ↓reduceIte]
  | .computed (src_nonzero := hsrc) (is_computed := hck) (emit_run := he) =>
    simp only [hsrc, ↓reduceIte, hck]
    match he with
    | .mk (routing_run := hra) (write_run := hrw) =>
      rw [routing_addresses_of_run hra, bind_ok]
      have hw := write_of_run hrw
      rwa [hck] at hw
  | .omitted_allowed (src_nonzero := hsrc) (is_omitted := hck) (omit_run := hrm) (emit_run := he) =>
    simp only [hsrc, ↓reduceIte, hck]
    rw [may_omit_checksum_of_run hrm, bind_ok]
    simp only [↓reduceIte]
    match he with
    | .mk (routing_run := hra) (write_run := hrw) =>
      rw [routing_addresses_of_run hra, bind_ok]
      have hw := write_of_run hrw
      rwa [hck] at hw
  | .omitted_forbidden (src_nonzero := hsrc) (is_omitted := hck) (omit_run := hrm) =>
    simp only [hsrc, ↓reduceIte, hck]
    rw [may_omit_checksum_of_run hrm, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]

/-- `datagram::write_recommended` returns `out` if and only if a
`WriteRecommendedRun` yields `out`. -/
theorem write_recommended_effect {T : Type} (inst : datagram.SendTunnels T)
    (context : datagram.SendContext) (route : Slice (Std.Array U8 16#usize))
    (segments_left : Usize) (tunnels : T) (request : datagram.SendRequest)
    (octets : Slice U8) (out : Bool × Slice U8) :
    datagram.write_recommended inst context route segments_left tunnels request octets = ok out ↔
      WriteRecommendedRun inst context route segments_left tunnels request octets out
        (writeRecommendedSteps inst context route segments_left tunnels request octets) :=
  ⟨write_recommended_to_run, write_recommended_of_run⟩

end ProtoUdpEffect
