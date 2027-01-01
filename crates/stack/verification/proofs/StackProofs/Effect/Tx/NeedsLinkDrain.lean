import FictionetStack.Groups.tx_Stack_needs_link_drain
import Link.Spec.NdHost
import LinkLayer.Effect.Wake
import LinkLayer.Top.WakeClock
import StackProofs.Acceptance.OnMemory

/-! # When the stack asks Link for a frame -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open _root_.Link.Calls (LinkMemory)
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackDifftest

variable {im : IpMemory}

/-- Whenever `link_due` caches `min(link.due, link.arp_due)` and `owed_up_len = 0`,
    any `Link.wake ≤ last_now` (whether from ND/DAD timers, ARP expiry via
    `arp_due`, or ready owed frames) and any expired RFC 4861 §7.2.2
    `Link.Nd.Host.NsSpacing` retransmission deadline makes
    `tx.Stack.needs_link_drain` return `ok true` — over every host config. -/
theorem needs_link_drain_complete_rfc {m : LinkMemory} (s : stackOn! m im)
    (hcache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (hup : s.link.owed_up_len = 0#usize)
    (hnow : s.link.now.val < U64.max) :
    (∀ w,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        m.mem
        s.link = ok w →
      w.val ≤ s.last_now.val →
      tx.Stack.needs_link_drain m.mem im.mem s = ok true) ∧
    (∀ lastSent,
      s.link.due.val = lastSent + s.link.nd.retrans_ms.val →
      Link.Nd.Host.NsSpacing s.link.nd.retrans_ms.val [lastSent, s.last_now.val] →
      tx.Stack.needs_link_drain m.mem im.mem s = ok true) := by
  constructor
  · intro w hwake hdue
    have owes : s.link.owed_len > 0#usize ∨ s.last_now ≥ s.link_due := by
      by_contra none_
      obtain ⟨owed, early⟩ := not_or.mp none_
      have early : ¬ s.link_due.val ≤ s.last_now.val := early
      obtain ⟨_, run, after⟩ := LinkLayerTop.wake_later m.mem (s := s.link) (t := s.last_now.val)
        (by scalar_tac) hup (by omega) (by omega) (.inr hnow)
      cases Library.ok_inj (run.symm.trans hwake)
      omega
    simpa [tx.Stack.needs_link_drain] using owes
  · intro lastSent hdue hsp
    unfold Link.Nd.Host.NsSpacing at hsp
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hsp
    have hge : s.last_now >= s.link_due := by
      show s.link_due.val ≤ s.last_now.val
      have h1 := hsp.1
      omega
    unfold tx.Stack.needs_link_drain
    simp [hge]

/-- `needs_link_drain_complete_rfc` while the layer below deferred a frame at
    the link's time: `Link.wake` answers the next time (`now + 1`, at most
    `u64::MAX - 1`) while a frame is owed now (an owed frame, or `link_due`
    come), and `link_due` otherwise; `tx.Stack.needs_link_drain` answers
    whether a frame is owed or `link_due` has come at `last_now`, and an
    expired RFC 4861 §7.2.2 `Link.Nd.Host.NsSpacing` retransmission deadline
    makes it return `ok true`, as without a deferral. -/
theorem needs_link_drain_complete_rfc_deferred {m : LinkMemory} (s : stackOn! m im)
    (hcache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (hup : s.link.owed_up_len = 0#usize)
    (hdeferred : s.link.deferred = .At s.link.now) :
    (∃ w, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
          m.mem
          s.link = ok w ∧
        ((s.link.owed_len > 0#usize ∨ s.link_due.val ≤ s.link.now.val) →
          w.val = min (s.link.now.val + 1) (U64.max - 1)) ∧
        (¬ (s.link.owed_len > 0#usize ∨ s.link_due.val ≤ s.link.now.val) →
          w.val = s.link_due.val) ∧
        (tx.Stack.needs_link_drain m.mem im.mem s = ok true ↔
          (s.link.owed_len > 0#usize ∨ s.link_due.val ≤ s.last_now.val))) ∧
    (∀ lastSent,
      s.link.due.val = lastSent + s.link.nd.retrans_ms.val →
      Link.Nd.Host.NsSpacing s.link.nd.retrans_ms.val [lastSent, s.last_now.val] →
      tx.Stack.needs_link_drain m.mem im.mem s = ok true) := by
  refine ⟨?_, ?_⟩
  swap
  · intro lastSent hdue hsp
    unfold Link.Nd.Host.NsSpacing at hsp
    simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hsp
    have hge : s.last_now >= s.link_due := by
      show s.link_due.val ≤ s.last_now.val
      have h1 := hsp.1
      omega
    unfold tx.Stack.needs_link_drain
    simp [hge]
  · obtain ⟨w, hw, run⟩ := LinkEffect.wake_effect m.mem s.link
    have hdrain : tx.Stack.needs_link_drain m.mem im.mem s = ok true ↔
        (s.link.owed_len > 0#usize ∨ s.link_due.val ≤ s.last_now.val) := by
      unfold tx.Stack.needs_link_drain
      simp only [Result.ok.injEq, Bool.or_eq_true, decide_eq_true_eq]
      exact Iff.rfl
    cases run with
    | plain h => simp [hdeferred, LinkEffect.deferredAt] at h
    | held _ d =>
      cases d with
      | up h => rw [hup] at h; exact absurd h (by decide)
      | next _ hnow hv =>
        refine ⟨_, hw, fun _ => hv, fun hno => (hno ?_).elim, hdrain⟩
        rcases hnow with h | h | h
        · exact Or.inl h
        · have : s.link.arp_due.val ≤ s.link.now.val := h
          exact Or.inr (by omega)
        · have : s.link.due.val ≤ s.link.now.val := h
          exact Or.inr (by omega)
      | timer _ hno =>
        refine ⟨_, hw, fun hyes => (hno ?_).elim, fun _ => ?_, hdrain⟩
        · unfold LinkEffect.owedNow
          rcases hyes with h | h
          · exact Or.inl h
          · by_cases ha : s.link.arp_due.val ≤ s.link.due.val
            · exact Or.inr (Or.inl (show s.link.arp_due.val ≤ s.link.now.val by omega))
            · exact Or.inr (Or.inr (show s.link.due.val ≤ s.link.now.val by omega))
        · split
          · rename_i hlt
            have : s.link.arp_due.val < s.link.due.val := hlt
            omega
          · rename_i hlt
            have : ¬ s.link.arp_due.val < s.link.due.val := hlt
            omega

end StackDifftest
