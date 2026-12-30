import DnsEngine.Top.Resolver.Replies
import DnsEngine.Step.Resolver.RoomInputs
import DnsEngine.Step.Resolver.RoomReply
import DnsEngine.Lemmas.Resolver.New

/-! # How long the queue has to be

A caller asks for a number of lookups at once, the work of each, and a number
of connections. `queue_length_suffices`: with `max_retained` at least
`max_lookups * (2 * work_limit + 1) + connections` (and a queue at least as long
as `max_retained`, which `Dns::new` checks), at every state of every run from
`Dns::new`

* the queue has a place for the result of every live lookup;
* once the queue is drained, `Dns::room` is true: no due query, open or
  close waits for a place;
* a new lookup is refused as busy only when `max_lookups` are live, or when
  the queued outputs, connections and opens are more than `connections` and
  the work the live lookups have spent, two for each unit.

Without `connections` the length is too short: one connection left open by an
ended lookup takes the credit the last lookup needs. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverRoom

open DnsResolverInv DnsResolverLog DnsEngineCancel

variable {B : Type} {L S A C Q P X R : Usize}

/-- `Dns::new` starts with the room, no lookup and no credits. -/
theorem new_room (cfg : Config P X) (s0 : Dns L S A C Q P X)
    (hnew : Dns.new L S A C Q cfg = ok (some s0)) : Room cfg.max_lookups.val 0 s0 := by
  have new := new_parts cfg s0 hnew
  obtain ⟨e, fresh⟩ := new.slots_new
  obtain ⟨hslots, hcount⟩ := slots_new_ok _ e _ new.max_lookups_lt fresh
  have hlive : live s0.lookups = [] :=
    List.eq_nil_of_length_eq_zero ((live_length _ hslots).trans hcount)
  match (DnsEffect.Lib.dns_new_effect cfg (some s0)).mp hnew with
  | .built (fields := fields) .. =>
    exact {
      slots := hslots
      listed := by omega
      queue := ⟨[], new.output_empty, by simp [hcount]⟩
      credits := by rw [fields.client_credits, reserved, hlive]; rfl }

/-- Every state of a run keeps the room. -/
theorem run_room (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (n : Nat)
    (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    Room cfg.max_lookups.val 0 (st n) := by
  induction n with
  | zero => exact hst ▸ new_room cfg s0 hnew
  | succ n ih =>
    have before : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1)) :=
      fun i hi => hcalls i (by omega)
    have h := ih before
    have hcfg := (run_inv inst cfg s0 hnew st call ans hst n before).config
    have hcall := hcalls n (by omega)
    unfold Called at hcall
    split at hcall
    · exact step_room h (by rw [hcfg]) hcall
    · exact take_reply_room h hcall
    · rename_i at_ _ _ _
      obtain ⟨-, taken, missed⟩ := hcall
      by_cases hat : at_.val < (st n).lookups.count.val
      · obtain ⟨_, -, take⟩ := taken hat
        exact take_reply_room h take
      · rw [(missed hat).2]; exact h
    · cases hcall

/-- What a lookup has paid for the work it spent of `work`: two credits for
each query, open or other unit. -/
def paid (work : Nat) (p : Pending S A) : Nat := 2 * (work - p.remaining.val)

/-- What all live lookups have paid. -/
def spent (work : Nat) (s : Dns L S A C Q P X) : Nat := ((live s.lookups).map (paid work)).sum

/-- Two shares of one amount for each entry of a list add up to it for each. -/
theorem sum_shares {α : Type _} (f g : α → Nat) (c : Nat) : ∀ l : List α,
    (∀ x ∈ l, f x + g x = c) → (l.map f).sum + (l.map g).sum = l.length * c
  | [], _ => by simp
  | x :: l, h => by
    have hx := h x (List.mem_cons_self)
    have := sum_shares f g c l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- What the live lookups hold and what they have paid is all their work and
their results. -/
theorem reserved_add_spent {cfg : Config P X} {d : List (U16 × U16)} {s : Dns L S A C Q P X}
    (h : Inv cfg d s) (hsl : SlotsOk s.lookups) :
    reserved s.lookups + spent cfg.work_limit.val s =
      s.lookups.count.val * (2 * cfg.work_limit.val + 1) := by
  rw [← live_length _ hsl]
  refine sum_shares _ _ _ _ fun p hp => ?_
  obtain ⟨o, -, ho⟩ := List.mem_filterMap.mp hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ho
  have := (h.rows o.val (by rw [← s.lookups.rows.property]; exact hi)).count_ok.work
  unfold held paid
  omega

/-- Every live lookup holds the credit of its result. -/
theorem count_le_reserved {s : Dns L S A C Q P X} (hsl : SlotsOk s.lookups) :
    s.lookups.count.val ≤ reserved s.lookups := by
  rw [← live_length _ hsl, reserved, ← List.length_map (f := held)]
  refine List.length_le_sum_of_one_le _ fun n hn => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hn
  unfold held
  omega

/-- What a queue of the length worked out from the limits gives at a state. -/
structure QueueSuffices (cfg : Config P X) (connections : Nat) (s : Dns L S A C Q P X) : Prop where
  /-- A place for the result of every live lookup. -/
  results : s.output.len.val + s.lookups.count.val ≤ Q.val
  /-- With the queue drained, every other output has a place. -/
  drained : s.output.len.val = 0 → Dns.room s = ok true
  /-- A lookup is refused as busy only for one of the two limits. -/
  busy : ∀ req h s', Dns.step s (.Lookup req) = ok (some (.Failed h .Busy), s') →
    cfg.max_lookups.val ≤ s.lookups.count.val ∨
    connections + spent cfg.work_limit.val s <
      s.output.len.val + s.connection_count.val + s.opening_count.val

/-- The queue length worked out from the limits is enough: see the module
comment. -/
theorem queue_length_suffices (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (connections : Nat)
    (hlen : cfg.max_lookups.val * (2 * cfg.work_limit.val + 1) + connections ≤
      cfg.max_retained.val)
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (n : Nat)
    (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1))) :
    QueueSuffices cfg connections (st n) := by
  have h := run_room inst cfg s0 hnew st call ans hst n hcalls
  have hi := run_inv inst cfg s0 hnew st call ans hst n hcalls
  obtain ⟨xs, hxs, hle⟩ := h.queue
  have hq := hxs.1
  have hlisted := h.listed
  match (DnsEffect.Lib.dns_new_effect cfg (some s0)).mp hnew with
  | .built (checks := checks) .. =>
    have hw := checks.work_limit_pos
    have hm := checks.lookups_pos
    have hfit := checks.retained_queue
    obtain ⟨cost, hcost⟩ : ∃ cost, cost = 2 * cfg.work_limit.val + 1 := ⟨_, rfl⟩
    rw [← hcost] at hlen
    have hthree : cfg.max_lookups.val * 3 ≤ cfg.max_lookups.val * cost :=
      Nat.mul_le_mul_left _ (by omega)
    refine { results := by omega, drained := fun h0 => ?_, busy := fun req hh s' run => ?_ }
    · refine (DnsEffect.Lib.room_effect _ true).mpr ⟨by omega, ?_⟩
      exact (decide_eq_true (by unfold DnsEffect.Lib.roomFor; omega)).symm
    · cases (DnsEffect.Lib.dns_step_effect _ _ _ _).mp run with
      | lookup look =>
      cases (DnsEffect.Dns.lookup_effect _ _ _ _).mp look with
      | busy _ full =>
      by_contra hno
      rw [not_or, Nat.not_le, Nat.not_lt] at hno
      obtain ⟨hlive, haround⟩ := hno
      have hsum := reserved_add_spent hi h.slots
      rw [← hcost] at hsum
      have hcredits := h.credits
      have hresults := count_le_reserved h.slots
      -- The other lookups leave the credits of one.
      have hone : ((st n).lookups.count.val + 1) * cost ≤ cfg.max_lookups.val * cost :=
        Nat.mul_le_mul_right _ hlive
      rw [Nat.succ_mul] at hone
      refine absurd ((DnsEffect.Dns.lookup_room_answer full).mpr {
        listed := by rw [hi.config]; exact hlive
        queue := by omega
        credits := by rw [hi.config]; unfold DnsEffect.Dns.retainedOf; omega }) (by decide)

end DnsResolverRoom
