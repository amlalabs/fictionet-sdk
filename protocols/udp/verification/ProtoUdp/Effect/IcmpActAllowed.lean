module

public import FictionetProtoUdp.Groups.datagram_quote_originated
public import ProtoUdp.Effect.QuoteOriginated
public import FictionetProtoUdp.Groups.datagram_icmp_act_allowed
import all FictionetProtoUdp.Groups.datagram_icmp_act_allowed

/-! # `datagram::icmp_act_allowed`, the one place proofs read it

`icmp_act_allowed` allows acting on an ICMP error immediately for IPv4 or
computed-checksum IPv6 quotes, and delegates zero-checksum IPv6 quotes to
`quote_originated`.

`icmp_act_allowed_effect` states all three outcomes as `IcmpActAllowedRun`. This
is the only file that unfolds `datagram.icmp_act_allowed`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- What a run of `datagram::icmp_act_allowed` answers. -/
inductive IcmpActAllowedRun {T : Type} (inst : datagram.LocalPorts T)
    (quote : datagram.IcmpQuote) (checksum : datagram.Checksum)
    (local_addresses : Slice datagram.IpAddress) (ports : T) : Bool → Prop
  | v4 {source destination : Std.Array U8 4#usize}
      (is_v4 : quote.addresses = .V4 source destination) :
      IcmpActAllowedRun inst quote checksum local_addresses ports true
  | v6_computed {source destination : Std.Array U8 16#usize}
      (is_v6 : quote.addresses = .V6 source destination)
      (is_computed : checksum = .Computed) :
      IcmpActAllowedRun inst quote checksum local_addresses ports true
  | v6_omitted {source destination : Std.Array U8 16#usize} {out : Bool}
      (is_v6 : quote.addresses = .V6 source destination)
      (is_omitted : checksum = .Omitted)
      (originated_run : QuoteOriginatedRun inst quote local_addresses ports out) :
      IcmpActAllowedRun inst quote checksum local_addresses ports out

private theorem quote_with_same_addresses (quote : datagram.IcmpQuote) :
    { quote with addresses := quote.addresses } = quote := by
  cases quote; rfl

theorem icmp_act_allowed_to_run {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {checksum : datagram.Checksum}
    {local_addresses : Slice datagram.IpAddress} {ports : T} {out : Bool}
    (h : datagram.icmp_act_allowed inst quote checksum local_addresses ports = ok out) :
    IcmpActAllowedRun inst quote checksum local_addresses ports out := by
  unfold datagram.icmp_act_allowed at h
  cases ha : quote.addresses with
  | V4 source destination =>
    rw [ha] at h
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .v4 ha
  | V6 source destination =>
    have hq : { quote with addresses := datagram.Addresses.V6 source destination } = quote := by
      rw [← ha]
    rw [ha] at h
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at h
    cases hck : checksum with
    | Computed =>
      rw [hck] at h
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact .v6_computed ha rfl
    | Omitted =>
      rw [hck] at h
      simp only [bind_ok, ↓reduceIte, hq] at h
      exact .v6_omitted ha rfl (quote_originated_to_run h)

theorem icmp_act_allowed_of_run {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {checksum : datagram.Checksum}
    {local_addresses : Slice datagram.IpAddress} {ports : T} {out : Bool}
    (run : IcmpActAllowedRun inst quote checksum local_addresses ports out) :
    datagram.icmp_act_allowed inst quote checksum local_addresses ports = ok out := by
  unfold datagram.icmp_act_allowed
  match run with
  | .v4 (is_v4 := ha) =>
    rw [ha]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | .v6_computed (is_v6 := ha) (is_computed := hck) =>
    rw [ha]
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, hck, Bool.false_eq_true]
  | .v6_omitted (source := src) (destination := dst) (is_v6 := ha) (is_omitted := hck)
      (originated_run := hq) =>
    have hqeq : { quote with addresses := datagram.Addresses.V6 src dst } = quote := by
      rw [← ha]
    rw [ha]
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, hck, hqeq]
    exact quote_originated_of_run hq

/-- `datagram::icmp_act_allowed` returns `out` if and only if an
`IcmpActAllowedRun` yields `out`. -/
theorem icmp_act_allowed_effect {T : Type} (inst : datagram.LocalPorts T)
    (quote : datagram.IcmpQuote) (checksum : datagram.Checksum)
    (local_addresses : Slice datagram.IpAddress) (ports : T) (out : Bool) :
    datagram.icmp_act_allowed inst quote checksum local_addresses ports = ok out ↔
      IcmpActAllowedRun inst quote checksum local_addresses ports out :=
  ⟨icmp_act_allowed_to_run, icmp_act_allowed_of_run⟩

end ProtoUdpEffect
