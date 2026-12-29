import StackProofs.Acceptance.OnMemory
import LinkLayer.Effect.Pull
import LinkLayer.Lemmas.Nd.Core.Query.Routers

/-! # The router report a pull retries

A pull that pops the head of a ring holding the ordinary notice limit, on
Ethernet, with the selected router not yet reported, queues the link's
parameters again (`Link::pull_owed`, `LinkEffect.retryAfterPop`). The retry
changes only the ring, its length and the router last reported; it turns an
untold router into a told one, so the ring length plus `untoldRouter` falls
by one with each pop. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkLayerState LinkLayerNdCore

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackDifftest

/-- One while the link, on Ethernet, has not reported the router it selects. -/
def untoldRouter (s : lm.State) : Nat :=
  match s.medium with
  | .Ethernet => if selectedRouter s.nd = s.nd.router_told then 0 else 1
  | .Ip => 0

/-- The link's parameters with the router it selects, as `owe_parameters`
queues them. -/
def routerReport (s : lm.State) : OwedUp :=
  .Parameters { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := selectedRouter s.nd }

/-- The report a pop of the head of `s` queues again: with the ring at the
ordinary limit and the router untold. -/
def retried (s : lm.State) : List OwedUp :=
  if s.owed_up_len.val = s.upward_notices.val ∧ untoldRouter s = 1 then [routerReport s] else []

/-- The reports a drain of `n` queued notices from `s` adds at its end: one,
when on Ethernet the router is untold and the ring reaches the ordinary
limit on the way down. -/
def drainRetry (s : lm.State) (n : Nat) : List OwedUp :=
  if untoldRouter s = 1 ∧ 0 < s.upward_notices.val ∧ s.upward_notices.val ≤ n then [routerReport s] else []

theorem untoldRouter_le (s : lm.State) : untoldRouter s ≤ 1 := by
  unfold untoldRouter
  split
  · split <;> omega
  · omega

/-- The three readings depend only on the medium, the ND state but the
router told, and the limit. -/
theorem untoldRouter_congr {s t : lm.State} (medium : t.medium = s.medium) (nd : t.nd = s.nd) :
    untoldRouter t = untoldRouter s := by
  unfold untoldRouter
  rw [medium, nd]

theorem routerReport_congr {s t : lm.State} (told : U128)
    (nd : t.nd = { s.nd with router_told := told }) : routerReport t = routerReport s := by
  unfold routerReport
  rw [nd]
  rfl

theorem drainRetry_congr {s t : lm.State} (n : Nat) (medium : t.medium = s.medium) (nd : t.nd = s.nd)
    (limit : t.upward_notices = s.upward_notices) : drainRetry t n = drainRetry s n := by
  have report : routerReport t = routerReport s := routerReport_congr s.nd.router_told (by rw [nd])
  unfold drainRetry
  rw [untoldRouter_congr medium nd, report, limit]

/-- `drainRetry` of no notices is empty. -/
theorem drainRetry_zero (s : lm.State) : drainRetry s 0 = [] := by
  unfold drainRetry
  simp only [Nat.le_zero, ite_eq_right_iff]
  intro h
  omega

/-- One pop of a drain: the report it retries, then those of the rest. -/
theorem drainRetry_step {m next : lm.State} {k : Nat} (len : m.owed_up_len.val = k + 1)
    (limit : next.upward_notices = m.upward_notices)
    (nd : next.nd = { m.nd with router_told := next.nd.router_told })
    (untold : untoldRouter next + (retried m).length = untoldRouter m) :
    retried m ++ drainRetry next (k + (retried m).length) = drainRetry m (k + 1) := by
  have report : routerReport next = routerReport m := routerReport_congr _ nd
  have bound := untoldRouter_le next
  unfold retried at untold ⊢
  unfold drainRetry
  rw [report, limit]
  by_cases r : m.owed_up_len.val = m.upward_notices.val ∧ untoldRouter m = 1
  · rw [ite_eq_left r] at untold ⊢
    simp only [List.length_singleton] at untold ⊢
    have zero : untoldRouter next = 0 := by omega
    have whole : untoldRouter m = 1 ∧ 0 < m.upward_notices.val ∧ m.upward_notices.val ≤ k + 1 := by omega
    have notNext : ¬ (untoldRouter next = 1 ∧ 0 < m.upward_notices.val ∧ m.upward_notices.val ≤ k + 1) :=
      fun h => by omega
    rw [ite_eq_left whole, ite_eq_right notNext, List.append_nil]
  · rw [ite_eq_right r] at untold ⊢
    simp only [List.length_nil, Nat.add_zero] at untold ⊢
    rw [untold, List.nil_append]
    by_cases top : m.upward_notices.val = k + 1
    · have notOne : ¬ untoldRouter m = 1 := fun one => r ⟨by omega, one⟩
      rw [ite_eq_right (fun h => notOne h.1), ite_eq_right (fun h => notOne h.1)]
    · have same : m.upward_notices.val ≤ k ↔ m.upward_notices.val ≤ k + 1 := by omega
      simp only [same]

/-- Two steps that each keep all but the router told and the upward ring
keep all but those. -/
theorem ring_frame_trans {a b c : lm.State}
    (hab : b = { a with
      nd := { a.nd with router_told := b.nd.router_told }, owed_up := b.owed_up,
      owed_up_start := b.owed_up_start, owed_up_len := b.owed_up_len })
    (hbc : c = { b with
      nd := { b.nd with router_told := c.nd.router_told }, owed_up := c.owed_up,
      owed_up_start := c.owed_up_start, owed_up_len := c.owed_up_len }) :
    c = { a with
      nd := { a.nd with router_told := c.nd.router_told }, owed_up := c.owed_up,
      owed_up_start := c.owed_up_start, owed_up_len := c.owed_up_len } := by
  calc c = { b with
        nd := { b.nd with router_told := c.nd.router_told }, owed_up := c.owed_up,
        owed_up_start := c.owed_up_start, owed_up_len := c.owed_up_len } := hbc
    _ = _ := by rw [hab]

/-- **The retry after a pop.** The pop leaves the link `before` with the
clock `t`, the head `st` and the length `ln`; the retry succeeds, keeps all
but the ring, its length and the router told, appends `retried before` to
the ring, and lowers the ring length plus `untoldRouter` by one with the
pop. The search for a router in turn starts at a place of the two-place
list (`place`), as the link's invariant keeps it (`router_next_lt`). -/
theorem retry_spec (before : lm.State) (t : U64) (st ln : Usize)
    (length : ln.val + 1 = before.owed_up_len.val) (head : st.val < before.owed_up.val.length)
    (fits : before.owed_up_len.val = before.upward_notices.val → before.upward_notices.val ≤ before.owed_up.val.length)
    (place : before.nd.router_next.val < 2) :
    ∃ out, LinkEffect.retryAfterPop lm.mem before
        { before with now := t, owed_up_start := st, owed_up_len := ln } = ok out ∧
      out = { before with
        now := t, nd := { before.nd with router_told := out.nd.router_told },
        owed_up := out.owed_up, owed_up_start := st, owed_up_len := out.owed_up_len } ∧
      (retried before = [] → out.owed_up = before.owed_up) ∧
      out.owed_up_len.val = ln.val + (retried before).length ∧
      untoldRouter out + (retried before).length = untoldRouter before ∧
      ringElems out.owed_up.val st.val out.owed_up_len.val out.owed_up.val.length =
        ringElems before.owed_up.val st.val ln.val before.owed_up.val.length ++ retried before := by
  let popped : lm.State := { before with now := t, owed_up_start := st, owed_up_len := ln }
  have untoldPopped : untoldRouter popped = untoldRouter before := untoldRouter_congr rfl rfl
  -- No retry: the pull keeps `popped`.
  have keep : retried before = [] → LinkEffect.retryAfterPop lm.mem before popped = ok popped →
      ∃ out, LinkEffect.retryAfterPop lm.mem before popped = ok out ∧
      out = { before with
        now := t, nd := { before.nd with router_told := out.nd.router_told },
        owed_up := out.owed_up, owed_up_start := st, owed_up_len := out.owed_up_len } ∧
      (retried before = [] → out.owed_up = before.owed_up) ∧
      out.owed_up_len.val = ln.val + (retried before).length ∧
      untoldRouter out + (retried before).length = untoldRouter before ∧
      ringElems out.owed_up.val st.val out.owed_up_len.val out.owed_up.val.length =
        ringElems before.owed_up.val st.val ln.val before.owed_up.val.length ++ retried before := by
    intro none run
    rw [none]
    exact ⟨popped, run, rfl, fun _ => rfl, rfl, by rw [untoldPopped]; rfl, by rw [List.append_nil]⟩
  have media : before.medium = .Ip ∨ before.medium = .Ethernet := by
    cases before.medium <;> simp
  rcases media with hmed | hmed
  · -- IP medium: no retry.
    have none : retried before = [] := by
      unfold retried untoldRouter
      rw [hmed]
      simp
    exact keep none (LinkEffect.retryAfterPop_bare lm.mem hmed rfl)
  · -- Ethernet.
    have eth := LinkEffect.retryAfterPop_ethernet lm.mem (popped := popped) hmed rfl
    by_cases full : before.owed_up_len = before.upward_notices
    · rw [ite_eq_left full, default_router_eq _ place, Std.bind_ok] at eth
      have fullVal : before.owed_up_len.val = before.upward_notices.val := by rw [full]
      by_cases changed : selectedRouter before.nd = before.nd.router_told
      · have none : retried before = [] := by
          unfold retried untoldRouter
          rw [hmed]
          simp [changed]
        exact keep none (by rw [eth]; simp [changed])
      · have some : retried before = [routerReport before] := by
          unfold retried untoldRouter
          rw [hmed]
          simp [changed, fullVal]
        have active : (selectedRouter before.nd != before.nd.router_told) = true := by simp [changed]
        rw [active, ite_eq_left rfl] at eth
        have bound : popped.upward_notices.val ≤ popped.owed_up.val.length := fits fullVal
        have room : popped.owed_up_len.val < popped.upward_notices.val := by
          change ln.val < before.upward_notices.val
          omega
        obtain ⟨queued, post⟩ := owe_up_spec popped (routerReport popped) head bound room
        let out : lm.State := { queued with nd := { queued.nd with router_told := selectedRouter popped.nd } }
        have run : discovery.Link.owe_parameters lm.mem popped = ok out := by
          have chosen : nd.Nd.default_router lm.mem popped.nd = ok (selectedRouter popped.nd) :=
            default_router_eq popped.nd place
          have write := post.run
          unfold routerReport at write
          unfold discovery.Link.owe_parameters discovery.Link.parameters
          simp only [chosen, Std.bind_ok, write, uncurry_apply_pair, ↓reduceIte]
          rfl
        have queuedNd : queued.nd = popped.nd := by rw [post.frame]
        have report : routerReport popped = routerReport before := routerReport_congr before.nd.router_told rfl
        refine ⟨out, eth.trans run, ?_, ?_, ?_, ?_, ?_⟩
        · change { queued with nd := { queued.nd with router_told := selectedRouter popped.nd } } = _
          conv_lhs => rw [post.frame]
        · intro none
          rw [some] at none
          cases none
        · rw [some]
          exact post.len_eq
        · have qm : queued.medium = .Ethernet := by rw [post.frame]; exact hmed
          have told : untoldRouter out = 0 := by
            unfold untoldRouter
            change (match queued.medium with
              | .Ethernet => if selectedRouter { queued.nd with router_told := selectedRouter popped.nd } =
                  selectedRouter popped.nd then 0 else 1
              | .Ip => 0) = 0
            rw [qm, queuedNd]
            simp only [ite_eq_left_iff]
            intro h
            exact absurd rfl h
          have was : untoldRouter before = 1 := by
            unfold untoldRouter
            rw [hmed]
            simp [changed]
          rw [told, some, was]
          rfl
        · have ring := post.ring
          rw [post.start_eq] at ring
          change ringElems queued.owed_up.val st.val queued.owed_up_len.val queued.owed_up.val.length = _
          rw [some, ← report]
          exact ring
    · have none : retried before = [] := by
        unfold retried
        have : ¬ before.owed_up_len.val = before.upward_notices.val :=
          fun same => full (UScalar.eq_of_val_eq same)
        simp [this]
      rw [ite_eq_right full] at eth
      exact keep none eth

end StackDifftest
