module

public import FictionetProtoUdp.Groups.datagram_may_omit_checksum
public import ProtoUdp.Effect.RoutingAddresses
public import ProtoUdp.Effect.MayOmitChecksum
public import ProtoUdp.Effect.Write
import Library
public import FictionetProtoUdp.Groups.datagram_write_recommended
import all FictionetProtoUdp.Groups.datagram_write_recommended

/-! # `datagram::write_recommended`, the one place proofs read it

`write_recommended` rejects requests with source port zero, checks
`may_omit_checksum` when `request.checksum` is `Omitted`, computes the
checksum addresses via `routing_addresses`, and writes the datagram via `write`.

`write_recommended_effect` states all four outcomes as `WriteRecommendedRun`.
This is the only file that unfolds `datagram.write_recommended`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Computing `routing_addresses` and writing the datagram. -/
inductive WriteRecommendedEmit (context : datagram.SendContext)
    (route : Slice (Std.Array U8 16#usize)) (segments_left : Usize)
    (request : datagram.SendRequest) (octets : Slice U8) :
    (Bool × Slice U8) → Prop
  | mk {addrs : datagram.Addresses} {out : Bool × Slice U8}
      (routing_run : RoutingAddressesRun context.addresses route segments_left addrs)
      (write_run : WriteRun addrs request.source_port request.destination_port
        request.checksum octets out) :
      WriteRecommendedEmit context route segments_left request octets out

/-- What a run of `datagram::write_recommended` answers. -/
inductive WriteRecommendedRun {T : Type} (inst : datagram.SendTunnels T)
    (context : datagram.SendContext) (route : Slice (Std.Array U8 16#usize))
    (segments_left : Usize) (tunnels : T) (request : datagram.SendRequest)
    (octets : Slice U8) : (Bool × Slice U8) → Prop
  | zero_source
      (src_zero : request.source_port = 0#u16) :
      WriteRecommendedRun inst context route segments_left tunnels request octets
        (false, octets)
  | computed {out : Bool × Slice U8}
      (src_nonzero : request.source_port ≠ 0#u16)
      (is_computed : request.checksum = .Computed)
      (emit_run : WriteRecommendedEmit context route segments_left request octets out) :
      WriteRecommendedRun inst context route segments_left tunnels request octets out
  | omitted_allowed {out : Bool × Slice U8}
      (src_nonzero : request.source_port ≠ 0#u16)
      (is_omitted : request.checksum = .Omitted)
      (omit_run : MayOmitChecksumRun inst context tunnels
        request.source_port request.destination_port true)
      (emit_run : WriteRecommendedEmit context route segments_left request octets out) :
      WriteRecommendedRun inst context route segments_left tunnels request octets out
  | omitted_forbidden
      (src_nonzero : request.source_port ≠ 0#u16)
      (is_omitted : request.checksum = .Omitted)
      (omit_run : MayOmitChecksumRun inst context tunnels
        request.source_port request.destination_port false) :
      WriteRecommendedRun inst context route segments_left tunnels request octets
        (false, octets)

theorem write_recommended_to_run {T : Type} {inst : datagram.SendTunnels T}
    {context : datagram.SendContext} {route : Slice (Std.Array U8 16#usize)}
    {segments_left : Usize} {tunnels : T} {request : datagram.SendRequest}
    {octets : Slice U8} {out : Bool × Slice U8}
    (h : datagram.write_recommended inst context route segments_left tunnels request octets = ok out) :
    WriteRecommendedRun inst context route segments_left tunnels request octets out := by
  unfold datagram.write_recommended at h
  by_cases hsrc : request.source_port = 0#u16
  · simp only [hsrc, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .zero_source hsrc
  · simp only [hsrc, ↓reduceIte] at h
    cases hck : request.checksum with
    | Computed =>
      rw [hck] at h
      obtain ⟨addrs, ha, hw⟩ := Library.bind_ok_inv h
      have hra := routing_addresses_to_run ha
      have hrw := write_to_run (hck ▸ hw)
      exact .computed hsrc hck (.mk hra hrw)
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
        exact .omitted_allowed hsrc hck hrm (.mk hra hrw)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
        subst h1
        exact .omitted_forbidden hsrc hck hrm

theorem write_recommended_of_run {T : Type} {inst : datagram.SendTunnels T}
    {context : datagram.SendContext} {route : Slice (Std.Array U8 16#usize)}
    {segments_left : Usize} {tunnels : T} {request : datagram.SendRequest}
    {octets : Slice U8} {out : Bool × Slice U8}
    (run : WriteRecommendedRun inst context route segments_left tunnels request octets out) :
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
      WriteRecommendedRun inst context route segments_left tunnels request octets out :=
  ⟨write_recommended_to_run, write_recommended_of_run⟩

end ProtoUdpEffect
