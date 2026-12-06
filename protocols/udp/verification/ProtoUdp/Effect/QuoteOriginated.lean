module

public import FictionetProtoUdp.Groups.datagram_quote_originated
public import ProtoUdp.Effect.ContainsV4
public import ProtoUdp.Effect.ContainsV6
import Library

/-! # `datagram::quote_originated`, the one place proofs read it

`quote_originated` checks whether `quote.addresses`'s source address belongs to
`local_addresses` (via `contains_v4` or `contains_v6`), and if so whether
`ports` sends from `quote.source_port`.

`quote_originated_effect` states every outcome as `QuoteOriginatedRun`,
carrying the step count of the call plus its address-search helper. This is the
only file that unfolds `datagram.quote_originated`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Checking whether the quoted source address belongs to `local_addresses`. -/
inductive QuoteOwnedRun (local_addresses : Slice datagram.IpAddress) :
    datagram.Addresses → Bool → Nat → Prop
  | v4 {source destination : Std.Array U8 4#usize} {owned : Bool} {wc : Nat}
      (contains_run : ContainsV4Run local_addresses source owned wc) :
      QuoteOwnedRun local_addresses (.V4 source destination) owned wc
  | v6 {source destination : Std.Array U8 16#usize} {owned : Bool} {wc : Nat}
      (contains_run : ContainsV6Run local_addresses source owned wc) :
      QuoteOwnedRun local_addresses (.V6 source destination) owned wc

/-- What a run of `datagram::quote_originated` answers and the steps it takes. -/
inductive QuoteOriginatedRun {T : Type} (inst : datagram.LocalPorts T)
    (quote : datagram.IcmpQuote) (local_addresses : Slice datagram.IpAddress) (ports : T) :
    Bool → Nat → Prop
  | not_owned {wo : Nat}
      (owned_run : QuoteOwnedRun local_addresses quote.addresses false wo) :
      QuoteOriginatedRun inst quote local_addresses ports false (1 + wo)
  | owned {out : Bool} {wo : Nat}
      (owned_run : QuoteOwnedRun local_addresses quote.addresses true wo)
      (sends_ok : inst.sends_from ports quote.source_port = ok out) :
      QuoteOriginatedRun inst quote local_addresses ports out (1 + wo)

private theorem quote_owned_det {local_addresses : Slice datagram.IpAddress}
    {addresses : datagram.Addresses} {o1 o2 : Bool} {s1 s2 : Nat}
    (r1 : QuoteOwnedRun local_addresses addresses o1 s1)
    (r2 : QuoteOwnedRun local_addresses addresses o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1, r2 with
  | .v4 (contains_run := h1), .v4 (contains_run := h2) =>
    exact ContainsV4Run.det h1 h2
  | .v6 (contains_run := h1), .v6 (contains_run := h2) =>
    exact ContainsV6Run.det h1 h2

/-- Every run of `datagram::quote_originated` produces the same result and step count. -/
theorem QuoteOriginatedRun.det {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {local_addresses : Slice datagram.IpAddress} {ports : T}
    {out1 out2 : Bool} {s1 s2 : Nat}
    (r1 : QuoteOriginatedRun inst quote local_addresses ports out1 s1)
    (r2 : QuoteOriginatedRun inst quote local_addresses ports out2 s2) :
    out1 = out2 ∧ s1 = s2 := by
  match r1, r2 with
  | .not_owned (owned_run := h1), .not_owned (owned_run := h2) =>
    obtain ⟨_, rfl⟩ := quote_owned_det h1 h2
    exact ⟨rfl, rfl⟩
  | .not_owned (owned_run := h1), .owned (owned_run := h2) .. =>
    exact absurd (quote_owned_det h1 h2).1 (by decide)
  | .owned (owned_run := h1) .., .not_owned (owned_run := h2) =>
    exact absurd (quote_owned_det h1 h2).1 (by decide)
  | .owned (owned_run := h1) (sends_ok := hs1), .owned (owned_run := h2) (sends_ok := hs2) =>
    obtain ⟨_, rfl⟩ := quote_owned_det h1 h2
    rw [hs1, Result.ok.injEq] at hs2
    exact ⟨hs2, rfl⟩

/-- Exact step count of `datagram::quote_originated` from its inputs. -/
noncomputable def quoteOriginatedSteps {T : Type} (inst : datagram.LocalPorts T)
    (quote : datagram.IcmpQuote) (local_addresses : Slice datagram.IpAddress) (ports : T) : Nat :=
  open Classical in
  if h : ∃ out w, QuoteOriginatedRun inst quote local_addresses ports out w then
    h.choose_spec.choose
  else 0

theorem quote_originated_to_run {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {local_addresses : Slice datagram.IpAddress} {ports : T}
    {out : Bool}
    (h : datagram.quote_originated inst quote local_addresses ports = ok out) :
    QuoteOriginatedRun inst quote local_addresses ports out
      (quoteOriginatedSteps inst quote local_addresses ports) := by
  have hrun : ∃ w, QuoteOriginatedRun inst quote local_addresses ports out w := by
    unfold datagram.quote_originated at h
    obtain ⟨owned, ho, h1⟩ := Library.bind_ok_inv h
    have hro : ∃ wo, QuoteOwnedRun local_addresses quote.addresses owned wo := by
      cases ha : quote.addresses with
      | V4 source destination =>
        rw [ha] at ho
        exact ⟨_, .v4 (contains_v4_to_run ho)⟩
      | V6 source destination =>
        rw [ha] at ho
        exact ⟨_, .v6 (contains_v6_to_run ho)⟩
    obtain ⟨wo, hro⟩ := hro
    cases owned with
    | true =>
      simp only [↓reduceIte] at h1
      exact ⟨_, .owned hro h1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
      subst h1
      exact ⟨_, .not_owned hro⟩
  obtain ⟨w, run⟩ := hrun
  have hst : quoteOriginatedSteps inst quote local_addresses ports = w := by
    unfold quoteOriginatedSteps
    have hex : ∃ o s, QuoteOriginatedRun inst quote local_addresses ports o s := ⟨out, w, run⟩
    simp only [hex, ↓reduceDIte]
    exact (QuoteOriginatedRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

private theorem quote_owned_eval {local_addresses : Slice datagram.IpAddress}
    {addresses : datagram.Addresses} {owned : Bool} {wo : Nat} {α : Type}
    {f : Bool → Result α} (h : QuoteOwnedRun local_addresses addresses owned wo) :
    (do
      let b ← match addresses with
        | .V4 source _ => datagram.contains_v4 local_addresses source
        | .V6 source _ => datagram.contains_v6 local_addresses source
      f b) = f owned := by
  match h with
  | .v4 (contains_run := hc) => dsimp only; rw [contains_v4_of_run hc, bind_ok]
  | .v6 (contains_run := hc) => dsimp only; rw [contains_v6_of_run hc, bind_ok]

theorem quote_originated_of_run {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {local_addresses : Slice datagram.IpAddress} {ports : T}
    {out : Bool} {steps : Nat}
    (run : QuoteOriginatedRun inst quote local_addresses ports out steps) :
    datagram.quote_originated inst quote local_addresses ports = ok out := by
  unfold datagram.quote_originated
  match run with
  | .not_owned (owned_run := hro) =>
    refine Eq.trans (quote_owned_eval hro) ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
  | .owned (owned_run := hro) (sends_ok := hs) =>
    refine Eq.trans (quote_owned_eval hro) ?_
    simp only [↓reduceIte]
    exact hs

/-- `datagram::quote_originated` returns `out` if and only if a
`QuoteOriginatedRun` yields `out`. -/
theorem quote_originated_effect {T : Type} (inst : datagram.LocalPorts T)
    (quote : datagram.IcmpQuote) (local_addresses : Slice datagram.IpAddress) (ports : T)
    (out : Bool) :
    datagram.quote_originated inst quote local_addresses ports = ok out ↔
      QuoteOriginatedRun inst quote local_addresses ports out
        (quoteOriginatedSteps inst quote local_addresses ports) :=
  ⟨quote_originated_to_run, quote_originated_of_run⟩

end ProtoUdpEffect
