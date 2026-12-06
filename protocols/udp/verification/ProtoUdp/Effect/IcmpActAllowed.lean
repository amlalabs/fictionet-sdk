module

public import FictionetProtoUdp.Groups.datagram_quote_originated
public import ProtoUdp.Effect.QuoteOriginated

/-! # `datagram::icmp_act_allowed`, the one place proofs read it

`icmp_act_allowed` allows acting on an ICMP error immediately for IPv4 or
computed-checksum IPv6 quotes, and delegates zero-checksum IPv6 quotes to
`quote_originated`.

`icmp_act_allowed_effect` states all three outcomes as `IcmpActAllowedRun`,
carrying the step count of the call plus `quote_originated` when it runs. This
is the only file that unfolds `datagram.icmp_act_allowed`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- What a run of `datagram::icmp_act_allowed` answers and the steps it takes. -/
inductive IcmpActAllowedRun {T : Type} (inst : datagram.LocalPorts T)
    (quote : datagram.IcmpQuote) (checksum : datagram.Checksum)
    (local_addresses : Slice datagram.IpAddress) (ports : T) : Bool → Nat → Prop
  | v4 {source destination : Std.Array U8 4#usize}
      (is_v4 : quote.addresses = .V4 source destination) :
      IcmpActAllowedRun inst quote checksum local_addresses ports true 1
  | v6_computed {source destination : Std.Array U8 16#usize}
      (is_v6 : quote.addresses = .V6 source destination)
      (is_computed : checksum = .Computed) :
      IcmpActAllowedRun inst quote checksum local_addresses ports true 1
  | v6_omitted {source destination : Std.Array U8 16#usize} {out : Bool} {wq : Nat}
      (is_v6 : quote.addresses = .V6 source destination)
      (is_omitted : checksum = .Omitted)
      (originated_run : QuoteOriginatedRun inst quote local_addresses ports out wq) :
      IcmpActAllowedRun inst quote checksum local_addresses ports out (1 + wq)

/-- Every run of `datagram::icmp_act_allowed` produces the same result and step count. -/
theorem IcmpActAllowedRun.det {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {checksum : datagram.Checksum}
    {local_addresses : Slice datagram.IpAddress} {ports : T}
    {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : IcmpActAllowedRun inst quote checksum local_addresses ports out1 s1)
    (r2 : IcmpActAllowedRun inst quote checksum local_addresses ports out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v4 .., .v4 .. => exact ⟨rfl, rfl⟩
  | .v4 (is_v4 := h1), .v6_computed (is_v6 := h2) .. => rw [h1] at h2; cases h2
  | .v4 (is_v4 := h1), .v6_omitted (is_v6 := h2) .. => rw [h1] at h2; cases h2
  | .v6_computed (is_v6 := h1) .., .v4 (is_v4 := h2) => rw [h1] at h2; cases h2
  | .v6_computed .., .v6_computed .. => exact ⟨rfl, rfl⟩
  | .v6_computed (is_computed := h1) .., .v6_omitted (is_omitted := h2) .. =>
    rw [h1] at h2; cases h2
  | .v6_omitted (is_v6 := h1) .., .v4 (is_v4 := h2) => rw [h1] at h2; cases h2
  | .v6_omitted (is_omitted := h1) .., .v6_computed (is_computed := h2) .. =>
    rw [h1] at h2; cases h2
  | .v6_omitted (originated_run := hq1) .., .v6_omitted (originated_run := hq2) .. =>
    obtain ⟨rfl, rfl⟩ := QuoteOriginatedRun.det hq1 hq2
    exact ⟨rfl, rfl⟩

/-- Exact step count of `datagram::icmp_act_allowed` from its inputs. -/
noncomputable def icmpActAllowedSteps {T : Type} (inst : datagram.LocalPorts T)
    (quote : datagram.IcmpQuote) (checksum : datagram.Checksum)
    (local_addresses : Slice datagram.IpAddress) (ports : T) : Nat :=
  open Classical in
  if h : ∃ out w, IcmpActAllowedRun inst quote checksum local_addresses ports out w then
    h.choose_spec.choose
  else 0

private theorem quote_with_same_addresses (quote : datagram.IcmpQuote) :
    { quote with addresses := quote.addresses } = quote := by
  cases quote; rfl

theorem icmp_act_allowed_to_run {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {checksum : datagram.Checksum}
    {local_addresses : Slice datagram.IpAddress} {ports : T} {out : Bool}
    (h : datagram.icmp_act_allowed inst quote checksum local_addresses ports = ok out) :
    IcmpActAllowedRun inst quote checksum local_addresses ports out
      (icmpActAllowedSteps inst quote checksum local_addresses ports) := by
  have hrun : ∃ w, IcmpActAllowedRun inst quote checksum local_addresses ports out w := by
    unfold datagram.icmp_act_allowed at h
    cases ha : quote.addresses with
    | V4 source destination =>
      rw [ha] at h
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
      subst h
      exact ⟨1, .v4 ha⟩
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
        exact ⟨1, .v6_computed ha rfl⟩
      | Omitted =>
        rw [hck] at h
        simp only [bind_ok, ↓reduceIte, hq] at h
        exact ⟨_, .v6_omitted ha rfl (quote_originated_to_run h)⟩
  obtain ⟨w, run⟩ := hrun
  have hst : icmpActAllowedSteps inst quote checksum local_addresses ports = w := by
    unfold icmpActAllowedSteps
    have hex : ∃ o s, IcmpActAllowedRun inst quote checksum local_addresses ports o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (IcmpActAllowedRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem icmp_act_allowed_of_run {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {checksum : datagram.Checksum}
    {local_addresses : Slice datagram.IpAddress} {ports : T} {out : Bool} {steps : Nat}
    (run : IcmpActAllowedRun inst quote checksum local_addresses ports out steps) :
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
      IcmpActAllowedRun inst quote checksum local_addresses ports out
        (icmpActAllowedSteps inst quote checksum local_addresses ports) :=
  ⟨icmp_act_allowed_to_run, icmp_act_allowed_of_run⟩

end ProtoUdpEffect
