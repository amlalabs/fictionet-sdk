import FictionetEngineDns
import DnsEngine.Record.Resolver
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.DnsUnsend

/-! # `Dns::release_unsent`, the one place proofs read it

`release_unsent` handles a connection with key `key` that closed before its
queued TCP queries went out: when the connection is known
(`reply::connection_remote`), it takes the output queue round once
(`Queue::len` places), popping each queued output and pushing it back, and
for each TCP query on `key` it gives the lookup back its send to the
connection's remote end (`unsend`). With no such connection it changes
nothing. A pass of the queue is `DnsReleaseUnsentLoop`, one constructor per
output kind; `dns_release_unsent_effect` states a run as
`DnsReleaseUnsentRun`. This file is the only one that unfolds
`Dns.release_unsent` or names its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsResolverRecord DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lib

variable {L S A C Q P X : Usize}

/-- `left` more places of the queue taken round from `s`, ending in `s'`. -/
inductive DnsReleaseUnsentLoop (key : U64) (remote : Endpoint) :
    Dns L S A C Q P X → Usize → Dns L S A C Q P X → Prop
  /-- No places left. -/
  | done {s : Dns L S A C Q P X} {left : Usize} (stop : ¬ left > 0#usize) :
      DnsReleaseUnsentLoop key remote s left s
  /-- The queue is empty: nothing to push back. -/
  | empty {s s' : Dns L S A C Q P X} {left left' : Usize}
      {q : fictionet_core.queue.Queue Queued Q}
      (go : left > 0#usize)
      (pop : fictionet_core.queue.Queue.pop s.output = ok (none, q))
      (next : left - 1#usize = ok left')
      (rest : DnsReleaseUnsentLoop key remote { s with output := q } left' s') :
      DnsReleaseUnsentLoop key remote s left s'
  /-- An output that is no TCP query on `key`: pushed back. -/
  | other {s s' : Dns L S A C Q P X} {left left' : Usize} {item : Queued}
      {q q' : fictionet_core.queue.Queue Queued Q} {b : core.result.Result Unit Queued}
      (go : left > 0#usize)
      (pop : fictionet_core.queue.Queue.pop s.output = ok (some item, q))
      (skip : Queued.tcp_query_on item key = ok none)
      (push : fictionet_core.queue.Queue.push q item = ok (b, q'))
      (next : left - 1#usize = ok left')
      (rest : DnsReleaseUnsentLoop key remote { s with output := q' } left' s') :
      DnsReleaseUnsentLoop key remote s left s'
  /-- A TCP query on `key` for lookup `handle`: its send taken back, then
  pushed back. -/
  | unsent {s s1 s' : Dns L S A C Q P X} {left left' : Usize} {item : Queued} {handle : U64}
      {q q' : fictionet_core.queue.Queue Queued Q} {b : core.result.Result Unit Queued}
      (go : left > 0#usize)
      (pop : fictionet_core.queue.Queue.pop s.output = ok (some item, q))
      (query : Queued.tcp_query_on item key = ok (some handle))
      (unsend : Dns.unsend { s with output := q } handle remote = ok s1)
      (push : fictionet_core.queue.Queue.push s1.output item = ok (b, q'))
      (next : left - 1#usize = ok left')
      (rest : DnsReleaseUnsentLoop key remote { s1 with output := q' } left' s') :
      DnsReleaseUnsentLoop key remote s left s'

/-- What a run of `release_unsent` on key `key` did. -/
inductive DnsReleaseUnsentRun (s : Dns L S A C Q P X) (key : U64) : Dns L S A C Q P X → Prop
  /-- No connection with the key: nothing changes. -/
  | unknown (find : reply.connection_remote s.connections s.connection_count key = ok none) :
      DnsReleaseUnsentRun s key s
  /-- The queue taken round once from the connection's remote end. -/
  | released {remote : Endpoint} {left : Usize} {s' : Dns L S A C Q P X}
      (find : reply.connection_remote s.connections s.connection_count key = ok (some remote))
      (len : fictionet_core.queue.Queue.impl.len s.output = ok left)
      (loop : DnsReleaseUnsentLoop key remote s left s') :
      DnsReleaseUnsentRun s key s'

/-- The resolver's fields in the order the loop carries them. -/
private def releaseFields (s : Dns L S A C Q P X) :=
  (s.now, s.connection_count, s.opening_count, s.client_credits, s.draw, s.server_idle,
    s.output, s.config, s.lookups, s.rtts, s.connections, s.opening)

private theorem release_loop_of_rel {key : U64} {remote : Endpoint}
    {s s' : Dns L S A C Q P X} {left : Usize}
    (run : DnsReleaseUnsentLoop key remote s left s') :
    Dns.release_unsent_loop s.now s.connection_count s.opening_count s.client_credits s.draw
      s.server_idle s.output s.config s.lookups s.rtts s.connections s.opening key remote left =
      ok (releaseFields s') := by
  induction run with
  | done stop =>
    unfold Dns.release_unsent_loop
    simp only [stop, ↓reduceIte]
    rfl
  | empty go pop next rest ih =>
    unfold Dns.release_unsent_loop
    simp only [go, ↓reduceIte, pop, bind_ok, bind_tc_ok, uncurry_apply_pair, next]
    exact ih
  | other go pop skip push next rest ih =>
    unfold Dns.release_unsent_loop
    simp only [go, ↓reduceIte, pop, bind_ok, bind_tc_ok, uncurry_apply_pair, skip, push, next]
    exact ih
  | unsent go pop query unsend push next rest ih =>
    unfold Dns.release_unsent_loop
    simp only [go, ↓reduceIte, pop, bind_ok, bind_tc_ok, uncurry_apply_pair, query, unsend,
      push, next]
    exact ih

private theorem release_pred {left left' : Usize} (next : left - 1#usize = ok left') :
    left'.val = left.val - 1 ∧ 1 ≤ left.val := by
  have h := UScalar.sub_equiv left 1#usize
  rw [next] at h
  simp at h
  omega

private theorem release_rel_of_loop (key : U64) (remote : Endpoint) (n : Nat) :
    ∀ (s : Dns L S A C Q P X) (left : Usize), left.val = n → ∀ t,
      Dns.release_unsent_loop s.now s.connection_count s.opening_count s.client_credits s.draw
        s.server_idle s.output s.config s.lookups s.rtts s.connections s.opening key remote
        left = ok t →
      ∃ s', t = releaseFields s' ∧ DnsReleaseUnsentLoop key remote s left s' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s left hn t h
  unfold Dns.release_unsent_loop at h
  by_cases go : left > 0#usize
  · simp only [go, ↓reduceIte] at h
    obtain ⟨⟨o2, q1⟩, pop, h⟩ := bind_ok_inv h
    cases o2 with
    | none =>
      simp only [uncurry_apply_pair, bind_ok, bind_tc_ok] at h
      obtain ⟨left', next, h⟩ := bind_ok_inv h
      have hlt := release_pred next
      obtain ⟨s', ht, rest⟩ := ih left'.val (by omega) { s with output := q1 } left' rfl t h
      exact ⟨s', ht, .empty go pop next rest⟩
    | some item =>
      simp only [uncurry_apply_pair] at h
      obtain ⟨tup, hin, h⟩ := bind_ok_inv h
      obtain ⟨o5, query, hin⟩ := bind_ok_inv hin
      cases o5 with
      | none =>
        simp only [bind_ok, bind_tc_ok] at hin
        obtain ⟨⟨b, q3⟩, push, hin⟩ := bind_ok_inv hin
        simp only [uncurry_apply_pair] at hin
        have htup := ok_inj hin
        subst htup
        simp only [bind_ok, bind_tc_ok, uncurry_apply_pair] at h
        obtain ⟨left', next, h⟩ := bind_ok_inv h
        have hlt := release_pred next
        obtain ⟨s', ht, rest⟩ := ih left'.val (by omega) { s with output := q3 } left' rfl t h
        exact ⟨s', ht, .other go pop query push next rest⟩
      | some handle =>
        simp only [] at hin
        obtain ⟨s1, unsend, hin⟩ := bind_ok_inv hin
        obtain ⟨⟨b, q3⟩, push, hin⟩ := bind_ok_inv hin
        simp only [uncurry_apply_pair] at hin
        have htup := ok_inj hin
        subst htup
        simp only [bind_ok, bind_tc_ok, uncurry_apply_pair] at h
        obtain ⟨left', next, h⟩ := bind_ok_inv h
        have hlt := release_pred next
        obtain ⟨s', ht, rest⟩ := ih left'.val (by omega) { s1 with output := q3 } left' rfl t h
        exact ⟨s', ht, .unsent go pop query unsend push next rest⟩
  · simp only [go, ↓reduceIte] at h
    exact ⟨s, (ok_inj h).symm, .done go⟩

private theorem dns_release_unsent_of_run {s s' : Dns L S A C Q P X} {key : U64}
    (run : DnsReleaseUnsentRun s key s') : Dns.release_unsent s key = ok s' := by
  cases run with
  | unknown find =>
    unfold Dns.release_unsent
    simp only [find, bind_ok, bind_tc_ok]
  | released find len loop =>
    unfold Dns.release_unsent
    simp only [find, bind_ok, bind_tc_ok, len, release_loop_of_rel loop, releaseFields,
      uncurry_apply_pair]

private theorem dns_release_unsent_run_of {s s' : Dns L S A C Q P X} {key : U64}
    (h : Dns.release_unsent s key = ok s') : DnsReleaseUnsentRun s key s' := by
  unfold Dns.release_unsent at h
  obtain ⟨o, find, h⟩ := bind_ok_inv h
  cases o with
  | none =>
    simp only [] at h
    rw [← ok_inj h]
    exact .unknown find
  | some remote =>
    simp only [] at h
    obtain ⟨left, len, h⟩ := bind_ok_inv h
    obtain ⟨t, hl, h⟩ := bind_ok_inv h
    obtain ⟨s1, ht, loop⟩ := release_rel_of_loop key remote left.val s left rfl t hl
    subst ht
    simp only [releaseFields, uncurry_apply_pair] at h
    rw [← ok_inj h]
    exact .released find len loop

/-- The effect lemma of `Dns::release_unsent`. -/
theorem dns_release_unsent_effect (s s' : Dns L S A C Q P X) (key : U64) :
    Dns.release_unsent s key = ok s' ↔ DnsReleaseUnsentRun s key s' :=
  ⟨dns_release_unsent_run_of, dns_release_unsent_of_run⟩

private theorem release_output_same (s : Dns L S A C Q P X)
    (q : fictionet_core.queue.Queue Queued Q) :
    ∀ p, p ∉ [DnsPart.output, DnsPart.lookups] → p.Same s { s with output := q } := by
  dns_same

/-- A pass of the queue changes the output queue and the lookups only. -/
theorem DnsReleaseUnsentLoop.same {key : U64} {remote : Endpoint}
    {s s' : Dns L S A C Q P X} {left : Usize} (run : DnsReleaseUnsentLoop key remote s left s') :
    ∀ p, p ∉ [DnsPart.output, DnsPart.lookups] → p.Same s s' := by
  induction run with
  | done => intro p _; exact DnsPart.Same.refl p _
  | empty go pop next rest ih =>
    intro p hp; exact (release_output_same _ _ p hp).trans (ih p hp)
  | other go pop skip push next rest ih =>
    intro p hp; exact (release_output_same _ _ p hp).trans (ih p hp)
  | unsent go pop query unsend push next rest ih =>
    intro p hp
    have hu := ((dns_unsend_effect _ _ _ _).mp unsend).same p
      (fun hm => hp (List.mem_cons_of_mem _ hm))
    exact ((release_output_same _ _ p hp).trans hu).trans
      ((release_output_same _ _ p hp).trans (ih p hp))

/-- `release_unsent` changes the output queue and the lookups only. -/
theorem DnsReleaseUnsentRun.same {s s' : Dns L S A C Q P X} {key : U64}
    (run : DnsReleaseUnsentRun s key s') :
    ∀ p, p ∉ [DnsPart.output, DnsPart.lookups] → p.Same s s' := by
  cases run with
  | unknown => intro p _; exact DnsPart.Same.refl p s
  | released find len loop => exact loop.same

end DnsEffect.Lib
