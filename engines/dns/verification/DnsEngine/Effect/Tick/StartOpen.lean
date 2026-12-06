import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.L2Loops
import DnsEngine.Effect.Dns.Enqueue

/-! # `Dns::start_open`, the one place proofs read it

`start_open` (`startOpen`) starts one open from `local` to `remote` for the
lookup in slot `slot`: when the open table has a free place the open goes
there, waited for `tcp_wait`; the lookup is charged one unit of its work and
two credits, and the connect is queued. `start_open_effect` states a run as
`StartOpenRun`; it is the only proof that unfolds `tick.Dns.start_open`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- An open from `local` to `remote` with deadline `deadline`. -/
structure StartOpenMade (o : Open) (local_ remote : Endpoint) (deadline : U64) : Prop where
  fromLocal : o.«local» = local_
  toRemote : o.remote = remote
  until_ : o.deadline = deadline

/-- The charge of one open to the lookup in slot `slot`: its row read, one
unit of its work and two credits taken. -/
structure StartOpenCharge (s : Dns L S A C Q P X) (slot : Usize) (row : Pending S A)
    (rem : U32) (cred : U64) : Prop where
  read : Array.index_usize s.lookups.rows slot = ok row
  take : row.remaining - 1#u32 = ok rem
  charge : s.client_credits - 2#u64 = ok cred

/-- What a run of `start_open` did: with a free place in the open table, the
open goes there; then the charge and the queued connect. -/
inductive StartOpenRun (s : Dns L S A C Q P X) (slot : Usize) (local_ remote : Endpoint) :
    Dns L S A C Q P X → Prop
  | opened {deadline : U64} {o : Open} {opening : Array Open C} {count : Usize}
      {row : Pending S A} {rem : U32} {cred : U64} {s' : Dns L S A C Q P X}
      (free : s.opening_count < C)
      (wait : s.now + s.config.tcp_wait = ok deadline)
      (made : StartOpenMade o local_ remote deadline)
      (put : Array.update s.opening s.opening_count o = ok opening)
      (next : s.opening_count + 1#usize = ok count)
      (cost : StartOpenCharge s slot row rem cred)
      (enqueue : Dns.enqueue
        { withRow s slot { row with remaining := rem } with
          opening_count := count, client_credits := cred, opening := opening }
        (Queued.Connect local_ remote) = ok s') :
      StartOpenRun s slot local_ remote s'
  | full {row : Pending S A} {rem : U32} {cred : U64} {s' : Dns L S A C Q P X}
      (noPlace : ¬ s.opening_count < C)
      (cost : StartOpenCharge s slot row rem cred)
      (enqueue : Dns.enqueue
        { withRow s slot { row with remaining := rem } with client_credits := cred }
        (Queued.Connect local_ remote) = ok s') :
      StartOpenRun s slot local_ remote s'

private theorem start_open_of_run {s s' : Dns L S A C Q P X} {slot : Usize}
    {local_ remote : Endpoint} (run : StartOpenRun s slot local_ remote s') :
    tick.Dns.start_open s slot local_ remote = ok s' := by
  unfold tick.Dns.start_open
  cases run with
  | @opened deadline o opening count row rem cred _ free wait made put next cost enqueue =>
    obtain ⟨l, r, d⟩ := o
    obtain ⟨hl, hr, hd⟩ := made
    simp only at hl hr hd
    subst hl hr hd
    simp only [free, ↓reduceIte, wait, put, next, bind_ok, bind_tc_ok, cost.read, cost.take,
      rows_index_mut _ _ _ cost.read, cost.charge, uncurry_apply_pair]
    exact enqueue
  | full noPlace cost enqueue =>
    simp only [noPlace, ↓reduceIte, bind_ok, bind_tc_ok, cost.read, cost.take,
      rows_index_mut _ _ _ cost.read, cost.charge, uncurry_apply_pair]
    exact enqueue

private theorem run_of_start_open {s s' : Dns L S A C Q P X} {slot : Usize}
    {local_ remote : Endpoint} (h : tick.Dns.start_open s slot local_ remote = ok s') :
    StartOpenRun s slot local_ remote s' := by
  unfold tick.Dns.start_open at h
  by_cases free : s.opening_count < C
  · simp only [free, ↓reduceIte] at h
    obtain ⟨⟨count, cfg, opening⟩, place, h⟩ := bind_ok_inv h
    obtain ⟨deadline, wait, place⟩ := bind_ok_inv place
    obtain ⟨opening0, put, place⟩ := bind_ok_inv place
    obtain ⟨count0, next, place⟩ := bind_ok_inv place
    obtain ⟨rfl, hrest⟩ := Prod.mk.inj (ok_inj place)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest
    simp only [uncurry_apply_pair] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    obtain ⟨rem, take, h⟩ := bind_ok_inv h
    simp only [rows_index_mut _ _ _ read, bind_ok, bind_tc_ok, uncurry_apply_pair] at h
    obtain ⟨cred, charge, h⟩ := bind_ok_inv h
    exact .opened free wait ⟨rfl, rfl, rfl⟩ put next ⟨read, take, charge⟩ h
  · simp only [free, ↓reduceIte, bind_ok, bind_tc_ok, uncurry_apply_pair] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    obtain ⟨rem, take, h⟩ := bind_ok_inv h
    simp only [rows_index_mut _ _ _ read, bind_ok, bind_tc_ok, uncurry_apply_pair] at h
    obtain ⟨cred, charge, h⟩ := bind_ok_inv h
    exact .full free ⟨read, take, charge⟩ h

/-- The effect lemma of `Dns::start_open`. -/
theorem start_open_effect (s s' : Dns L S A C Q P X) (slot : Usize) (local_ remote : Endpoint) :
    tick.Dns.start_open s slot local_ remote = ok s' ↔ StartOpenRun s slot local_ remote s' :=
  ⟨run_of_start_open, start_open_of_run⟩

/-- `start_open` changes the open table and its count, the lookups, the
client credits and the output queue only. -/
theorem StartOpenRun.same {s s' : Dns L S A C Q P X} {slot : Usize} {local_ remote : Endpoint}
    (run : StartOpenRun s slot local_ remote s') :
    ∀ p, p ∉ [Part.opening, Part.openingCount, Part.lookups, Part.clientCredits,
      Part.output] → p.Same s s' := by
  have hl : ∀ p, p ∈ [Part.opening, Part.openingCount, Part.lookups,
      Part.clientCredits, Part.output] ∨ p ∈ [Part.output] →
      p ∈ [Part.opening, Part.openingCount, Part.lookups, Part.clientCredits,
        Part.output] := by
    intro p hp
    rcases hp with hp | hp
    · exact hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢; tauto
  cases run with
  | opened _ _ _ _ _ _ enqueue =>
    exact l2_same_trans (by unfold withRow; dns_same) (DnsEffect.Dns.enqueue_frame enqueue) hl
  | full _ _ enqueue =>
    exact l2_same_trans (by unfold withRow; dns_same) (DnsEffect.Dns.enqueue_frame enqueue) hl

end DnsEffect.Tick
