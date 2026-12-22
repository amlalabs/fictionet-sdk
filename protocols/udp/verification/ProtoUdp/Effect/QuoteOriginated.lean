module

public import FictionetProtoUdp.Groups.datagram_quote_originated
public import ProtoUdp.Effect.ContainsV4
public import ProtoUdp.Effect.ContainsV6
import Library
import all FictionetProtoUdp.Groups.datagram_quote_originated

/-! # `datagram::quote_originated`, the one place proofs read it

`quote_originated` checks whether `quote.addresses`'s source address belongs to
`local_addresses` (via `contains_v4` or `contains_v6`), and if so whether
`ports` sends from `quote.source_port`.

`quote_originated_effect` states every outcome as `QuoteOriginatedRun`. This is
the only file that unfolds `datagram.quote_originated`. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_udp

set_option autoImplicit false

namespace ProtoUdpEffect

/-- Checking whether the quoted source address belongs to `local_addresses`. -/
inductive QuoteOwnedRun (local_addresses : Slice datagram.IpAddress) :
    datagram.Addresses → Bool → Prop
  | v4 {source destination : Std.Array U8 4#usize} {owned : Bool}
      (contains_run : ContainsV4Run local_addresses source owned) :
      QuoteOwnedRun local_addresses (.V4 source destination) owned
  | v6 {source destination : Std.Array U8 16#usize} {owned : Bool}
      (contains_run : ContainsV6Run local_addresses source owned) :
      QuoteOwnedRun local_addresses (.V6 source destination) owned

/-- What a run of `datagram::quote_originated` answers. -/
inductive QuoteOriginatedRun {T : Type} (inst : datagram.LocalPorts T)
    (quote : datagram.IcmpQuote) (local_addresses : Slice datagram.IpAddress) (ports : T) :
    Bool → Prop
  | not_owned
      (owned_run : QuoteOwnedRun local_addresses quote.addresses false) :
      QuoteOriginatedRun inst quote local_addresses ports false
  | owned {out : Bool}
      (owned_run : QuoteOwnedRun local_addresses quote.addresses true)
      (sends_ok : inst.sends_from ports quote.source_port = ok out) :
      QuoteOriginatedRun inst quote local_addresses ports out

theorem quote_originated_to_run {T : Type} {inst : datagram.LocalPorts T}
    {quote : datagram.IcmpQuote} {local_addresses : Slice datagram.IpAddress} {ports : T}
    {out : Bool}
    (h : datagram.quote_originated inst quote local_addresses ports = ok out) :
    QuoteOriginatedRun inst quote local_addresses ports out := by
  unfold datagram.quote_originated at h
  obtain ⟨owned, ho, h1⟩ := Library.bind_ok_inv h
  have hro : QuoteOwnedRun local_addresses quote.addresses owned := by
    cases ha : quote.addresses with
    | V4 source destination =>
      rw [ha] at ho
      exact .v4 (contains_v4_to_run ho)
    | V6 source destination =>
      rw [ha] at ho
      exact .v6 (contains_v6_to_run ho)
  have hro := hro
  cases owned with
  | true =>
    simp only [↓reduceIte] at h1
    exact .owned hro h1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
    subst h1
    exact .not_owned hro

private theorem quote_owned_eval {local_addresses : Slice datagram.IpAddress}
    {addresses : datagram.Addresses} {owned : Bool} {α : Type}
    {f : Bool → Result α} (h : QuoteOwnedRun local_addresses addresses owned) :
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
    {out : Bool}
    (run : QuoteOriginatedRun inst quote local_addresses ports out) :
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
      QuoteOriginatedRun inst quote local_addresses ports out :=
  ⟨quote_originated_to_run, quote_originated_of_run⟩

end ProtoUdpEffect
