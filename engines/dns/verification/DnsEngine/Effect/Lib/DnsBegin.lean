import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.Bind

/-! # `Dns::begin`, the one place proofs read it

`begin` starts a lookup in a free slot: with a free slot in range it reads
the servers the request cannot reach (`Config::unreachable`), starts the row
(`lookup::begin`), takes the slot (`Slots::take_free`), and charges the
client `2 * work_limit + 1` credits; with no free slot it changes nothing.
`dns_begin_effect` states a run as `DnsBeginRun`; it is the only proof that
unfolds `Dns.begin`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- What a run of `begin` on request `request` did. -/
inductive DnsBeginRun (s : Dns L S A C Q P X) (request : Lookup S) : Dns L S A C Q P X → Prop
  /-- No free slot in range: nothing changes. -/
  | full {slot : Usize}
      (free : slots.Slots.free (Pending.Insts.CoreMarkerCopy S A) s.lookups = ok slot)
      (out : ¬ slot < L) :
      DnsBeginRun s request s
  /-- The lookup starts in slot `slot` and the client is charged. -/
  | begun {slot : Usize} {unreachable : U64} {row row' : Pending S A}
      {sl : slots.Slots (Pending S A) L} {double cost c : U64}
      (free : slots.Slots.free (Pending.Insts.CoreMarkerCopy S A) s.lookups = ok slot)
      (inside : slot < L)
      (skip : tick.Config.unreachable s.config request = ok unreachable)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (start : lookup.begin row request s.now s.config.work_limit s.config.udp_receive
        unreachable = ok row')
      (take : slots.Slots.take_free (Pending.Insts.CoreMarkerCopy S A)
        (withRow s slot row').lookups = ok sl)
      (twice : 2#u64 * UScalar.cast .U64 s.config.work_limit = ok double)
      (plus : double + 1#u64 = ok cost)
      (charge : s.client_credits + cost = ok c) :
      DnsBeginRun s request { s with client_credits := c, lookups := sl }

private theorem dns_begin_of_run {s s' : Dns L S A C Q P X} {request : Lookup S}
    (run : DnsBeginRun s request s') : Dns.begin s request = ok s' := by
  cases run with
  | full free out =>
    unfold Dns.begin
    simp only [free, bind_ok, bind_tc_ok, out, ↓reduceIte]
  | begun free inside skip read start take twice plus charge =>
    unfold Dns.begin
    simp only [free, bind_ok, bind_tc_ok, inside, ↓reduceIte, skip]
    rw [rows_index_mut s _ _ read]
    simp only [bind_ok, bind_tc_ok, uncurry_apply_pair, start]
    have take' := take
    unfold withRow at take'
    simp only [take', lift, bind_ok, bind_tc_ok, twice, plus, charge]

private theorem dns_begin_run_of {s s' : Dns L S A C Q P X} {request : Lookup S}
    (h : Dns.begin s request = ok s') : DnsBeginRun s request s' := by
  unfold Dns.begin at h
  obtain ⟨slot, free, h⟩ := bind_ok_inv h
  by_cases inside : slot < L
  · simp only [inside, ↓reduceIte] at h
    obtain ⟨u, skip, h⟩ := bind_ok_inv h
    obtain ⟨⟨row0, back⟩, hmut, h⟩ := bind_ok_inv h
    obtain ⟨row, read, hmut⟩ := bind_ok_inv hmut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
    simp only [uncurry_apply_pair] at h
    obtain ⟨row', start, h⟩ := bind_ok_inv h
    obtain ⟨sl, take, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok, bind_tc_ok] at h
    obtain ⟨double, twice, h⟩ := bind_ok_inv h
    obtain ⟨cost, plus, h⟩ := bind_ok_inv h
    obtain ⟨c, charge, h⟩ := bind_ok_inv h
    rw [← ok_inj h]
    exact .begun free inside skip read start take twice plus charge
  · simp only [inside, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .full free inside

/-- The effect lemma of `Dns::begin`. -/
theorem dns_begin_effect (s s' : Dns L S A C Q P X) (request : Lookup S) :
    Dns.begin s request = ok s' ↔ DnsBeginRun s request s' :=
  ⟨dns_begin_run_of, dns_begin_of_run⟩

/-- `begin` changes the credits and the lookups only. -/
theorem DnsBeginRun.same {s s' : Dns L S A C Q P X} {request : Lookup S}
    (run : DnsBeginRun s request s') :
    ∀ p, p ∉ [DnsPart.client_credits, DnsPart.lookups] → p.Same s s' := by
  cases run with
  | full => intro p _; exact DnsPart.Same.refl p s
  | begun => dns_same

/-- The credits `begin` charges: `2 * work_limit + 1` on top of what the
client held. -/
theorem dns_begin_charge_val {s : Dns L S A C Q P X} {double cost c : U64}
    (twice : 2#u64 * UScalar.cast .U64 s.config.work_limit = ok double)
    (plus : double + 1#u64 = ok cost)
    (charge : s.client_credits + cost = ok c) :
    c.val = s.client_credits.val + (2 * s.config.work_limit.val + 1) := by
  have h1 := UScalar.mul_equiv (2#u64) (UScalar.cast .U64 s.config.work_limit)
  have h2 := UScalar.add_equiv double 1#u64
  have h3 := UScalar.add_equiv s.client_credits cost
  have twice' : (2#u64).mul (UScalar.cast .U64 s.config.work_limit) = ok double := twice
  rw [twice'] at h1; rw [plus] at h2; rw [charge] at h3
  simp at h1 h2 h3
  have hc : (UScalar.cast .U64 s.config.work_limit).val = s.config.work_limit.val := by
    scalar_tac
  omega

end DnsEffect.Lib
