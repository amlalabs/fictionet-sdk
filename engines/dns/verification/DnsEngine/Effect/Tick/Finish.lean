import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L2Loops

/-! # `Dns::finish`, the one place proofs read it

`finish` fails the lookup at list position `at` with `why`: when the
position names a slot of the table, the lookup leaves the list
(`remove_at`), its credits (two per unit of work left, and one for its
result) are released, every query of its handle still queued leaves the
output queue (`QueryOf`), and its failure is queued. A position past the
table changes nothing. `finish_effect` states a run as `FinishRun`; it is the
only proof that unfolds `tick.Dns.finish`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {L S A C Q P X : Usize}

/-- What a run of `finish` at position `at` did. -/
inductive FinishRun (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) :
    Dns L S A C Q P X → Prop
  | outside {slot : Usize}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (out : ¬ slot < L) :
      FinishRun s at_ why s
  | failed {slot : Usize} {row : Pending S A} {credits cred : U64}
      {lookups : slots.Slots (Pending S A) L} {q : fictionet_core.queue.Queue Queued Q}
      {s' : Dns L S A C Q P X}
      (find : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
      (inside : slot < L)
      (read : Array.index_usize s.lookups.rows slot = ok row)
      (cost : credits.val = 2 * row.remaining.val + 1)
      (remove : slots.Slots.remove_at (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ =
        ok lookups)
      (release : s.client_credits - credits = ok cred)
      (drop : table.drop_where table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued
        s.output row.request.handle = ok q)
      (enqueue : Dns.enqueue { s with client_credits := cred, output := q, lookups := lookups }
        (Queued.Failed row.request.handle why) = ok s') :
      FinishRun s at_ why s'

/-- The credits the body computes for a row: two per unit of work left, and
one. -/
private structure FinishCredits (row : Pending S A) (i1 c : U64) : Prop where
  double : 2#u64 * UScalar.cast .U64 row.remaining = ok i1
  plusOne : i1 + 1#u64 = ok c
  value : c.val = 2 * row.remaining.val + 1

private theorem finish_credits (row : Pending S A) : ∃ i1 c : U64, FinishCredits row i1 c := by
  have hcast : (UScalar.cast .U64 row.remaining).val = row.remaining.val := by scalar_tac
  obtain ⟨i1, hmul, hv1⟩ := ok_of_spec
    (UScalar.mul_spec (x := 2#u64) (y := UScalar.cast .U64 row.remaining) (by scalar_tac))
  obtain ⟨c, hadd, hv2⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 1#u64) (by scalar_tac))
  exact ⟨i1, c, { double := hmul, plusOne := hadd, value := by scalar_tac }⟩

private theorem finish_of_run {s s' : Dns L S A C Q P X} {at_ : Usize} {why : Failure}
    (run : FinishRun s at_ why s') : tick.Dns.finish s at_ why = ok s' := by
  cases run with
  | outside find out =>
    unfold tick.Dns.finish
    simp only [find, bind_ok, bind_tc_ok, out, ↓reduceIte]
  | @failed slot row credits cred lookups q _ find inside read cost remove release drop enqueue =>
    unfold tick.Dns.finish
    obtain ⟨i1, c, hc⟩ := finish_credits row
    have hcred : c = credits := by have := hc.value; scalar_tac
    subst hcred
    simp only [find, bind_ok, bind_tc_ok, inside, ↓reduceIte, read, lift, hc.double, hc.plusOne,
      remove, release, drop]
    exact enqueue

private theorem run_of_finish {s s' : Dns L S A C Q P X} {at_ : Usize} {why : Failure}
    (h : tick.Dns.finish s at_ why = ok s') : FinishRun s at_ why s' := by
  unfold tick.Dns.finish at h
  obtain ⟨slot, find, h⟩ := bind_ok_inv h
  by_cases inside : slot < L
  · simp only [inside, ↓reduceIte] at h
    obtain ⟨row, read, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok, bind_tc_ok] at h
    obtain ⟨i1, hmul, h⟩ := bind_ok_inv h
    obtain ⟨c, hadd, h⟩ := bind_ok_inv h
    obtain ⟨lookups, remove, h⟩ := bind_ok_inv h
    obtain ⟨cred, release, h⟩ := bind_ok_inv h
    obtain ⟨q, drop, h⟩ := bind_ok_inv h
    obtain ⟨i1', c', hc⟩ := finish_credits row
    have hmul' := hc.double
    rw [hmul] at hmul'
    obtain rfl := ok_inj hmul'
    have hadd' := hc.plusOne
    rw [hadd] at hadd'
    obtain rfl := ok_inj hadd'
    exact .failed find inside read hc.value remove release drop h
  · simp only [inside, ↓reduceIte] at h
    rw [← ok_inj h]
    exact .outside find inside

/-- The effect lemma of `Dns::finish`. -/
theorem finish_effect (s s' : Dns L S A C Q P X) (at_ : Usize) (why : Failure) :
    tick.Dns.finish s at_ why = ok s' ↔ FinishRun s at_ why s' :=
  ⟨run_of_finish, finish_of_run⟩

/-- `finish` changes the lookups, the client credits and the output queue
only. -/
theorem FinishRun.same {s s' : Dns L S A C Q P X} {at_ : Usize} {why : Failure}
    (run : FinishRun s at_ why s') :
    ∀ p, p ∉ [DnsPart.lookups, DnsPart.client_credits, DnsPart.output] → p.Same s s' := by
  cases run with
  | outside => intro p _; exact DnsPart.Same.refl p s
  | failed _ _ _ _ _ _ _ enqueue =>
    refine l2_same_trans (l1 := [DnsPart.lookups, DnsPart.client_credits, DnsPart.output])
      (l2 := [DnsPart.output]) (by dns_same) (l2_enqueue_same enqueue) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    tauto

end DnsEffect.Tick
