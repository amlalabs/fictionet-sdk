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

/-- One when a pop of the head of `s` queues a router report again: with the ring at the ordinary limit and the router untold. -/
def retried (s : lm.State) : Nat :=
  if s.owed_up_len.val = s.upward_notices.val ∧ untoldRouter s = 1 then 1 else 0

theorem untoldRouter_congr {s t : lm.State} (medium : t.medium = s.medium) (nd : t.nd = s.nd) :
    untoldRouter t = untoldRouter s := by
  unfold untoldRouter
  rw [medium, nd]

/-- **The retry after a pop.** The pop leaves the link `before` with the
clock `t`, the head `st` and the length `ln`; the retry succeeds, keeps all
but the ring, its length and the router told, adds `retried before` to the
length, and lowers the ring length plus `untoldRouter` by one with the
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
      out.owed_up_len.val = ln.val + retried before ∧
      untoldRouter out + retried before = untoldRouter before := by
  let popped : lm.State := { before with now := t, owed_up_start := st, owed_up_len := ln }
  have untoldPopped : untoldRouter popped = untoldRouter before := untoldRouter_congr rfl rfl
  -- No retry: the pull keeps `popped`.
  have keep : retried before = 0 → LinkEffect.retryAfterPop lm.mem before popped = ok popped →
      ∃ out, LinkEffect.retryAfterPop lm.mem before popped = ok out ∧
      out = { before with
        now := t, nd := { before.nd with router_told := out.nd.router_told },
        owed_up := out.owed_up, owed_up_start := st, owed_up_len := out.owed_up_len } ∧
      out.owed_up_len.val = ln.val + retried before ∧
      untoldRouter out + retried before = untoldRouter before := by
    intro none run
    rw [none]
    exact ⟨popped, run, rfl, rfl, by rw [untoldPopped]; rfl⟩
  have media : before.medium = .Ip ∨ before.medium = .Ethernet := by
    cases before.medium <;> simp
  rcases media with hmed | hmed
  · -- IP medium: no retry.
    have none : retried before = 0 := by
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
      · have none : retried before = 0 := by
          unfold retried untoldRouter
          rw [hmed]
          simp [changed]
        exact keep none (by rw [eth]; simp [changed])
      · have some : retried before = 1 := by
          unfold retried untoldRouter
          rw [hmed]
          simp [changed, fullVal]
        have active : (selectedRouter before.nd != before.nd.router_told) = true := by simp [changed]
        rw [active, ite_eq_left rfl] at eth
        have bound : popped.upward_notices.val ≤ popped.owed_up.val.length := fits fullVal
        have room : popped.owed_up_len.val < popped.upward_notices.val := by
          change ln.val < before.upward_notices.val
          omega
        obtain ⟨queued, post⟩ := owe_up_spec popped (.Parameters
          { link_mtu := popped.nd.link_mtu, cur_hop_limit := popped.nd.cur_hop_limit, router := selectedRouter popped.nd }) head bound room
        let out : lm.State := { queued with nd := { queued.nd with router_told := selectedRouter popped.nd } }
        have run : discovery.Link.owe_parameters lm.mem popped = ok out := by
          have chosen : nd.Nd.default_router lm.mem popped.nd = ok (selectedRouter popped.nd) :=
            default_router_eq popped.nd place
          have write := post.run
          unfold discovery.Link.owe_parameters discovery.Link.parameters
          simp only [chosen, Std.bind_ok, write, uncurry_apply_pair, ↓reduceIte]
          rfl
        have queuedNd : queued.nd = popped.nd := by rw [post.frame]
        refine ⟨out, eth.trans run, ?_, ?_, ?_⟩
        · change { queued with nd := { queued.nd with router_told := selectedRouter popped.nd } } = _
          conv_lhs => rw [post.frame]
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
    · have none : retried before = 0 := by
        unfold retried
        have : ¬ before.owed_up_len.val = before.upward_notices.val :=
          fun same => full (UScalar.eq_of_val_eq same)
        simp [this]
      rw [ite_eq_right full] at eth
      exact keep none eth

end StackDifftest
