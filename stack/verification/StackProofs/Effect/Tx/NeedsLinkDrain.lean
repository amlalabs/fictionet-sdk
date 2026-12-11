import FictionetStack.Groups.tx_Stack_needs_link_drain
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.DeferredNow
import LinkLayer.Effect.WakeDeferred
import LinkLayer.Effect.Wake
import FictionetStack
import TcpLayer.Effect.Conn.Constants
import Link.Facts.Core
import Link.Facts.NdHost
import Ip.Facts.ProtoSpec
import IpLayer.Effect.ArenasFit
import IpLayer.Effect.HostNew
import IpLayer.Effect.MemoryLayout
import IpLayer.Effect.New
import StackProofs.Lemmas.IpInvCfgFrame
import IpLayer.Lemmas.Host.HostJoinGroup6
import IpLayer.Lemmas.V4.Refused
import IpLayer.Step.DropTo
import IpLayer.Step.Prepare
import IpLayer.Step.Send
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6
import LinkLayer.Lemmas.Nd.Core.Apply6Failure
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.DadTimer
import LinkLayer.Lemmas.Nd.Core.DropOldest
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.Sending6
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Step.Nd.Core
import LinkLayer.Top.Nd.Bridge
import TcpProtoSpec
import StackProofs.Lemmas.EffectSupport

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackDifftest

variable {R MB : Usize}

/-- Whenever `link_due` caches `min(link.due, link.arp_due)` and `owed_up_len = 0`,
    any `Link.wake ≤ last_now` (whether from ND/DAD timers, ARP expiry via
    `arp_due`, or ready owed frames) and any expired RFC 4861 §7.2.2
    `Link.Nd.Host.NsSpacing` retransmission deadline makes
    `tx.Stack.needs_link_drain` return `ok true` — over every host config. -/
theorem needs_link_drain_complete_rfc (s : Stack R MB)
    (hcache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (hup : s.link.owed_up_len = 0#usize)
    (hnow : s.link.now.val < U64.max) :
    (∀ w,
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
        fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
        s.link = ok w →
      w.val ≤ s.last_now.val →
      tx.Stack.needs_link_drain s = ok true) ∧
    (∀ lastSent,
      s.link.due.val = lastSent + s.link.nd.retrans_ms.val →
      Link.Nd.Host.NsSpacing s.link.nd.retrans_ms.val [lastSent, s.last_now.val] →
      tx.Stack.needs_link_drain s = ok true) := by
  constructor
  · intro w hwake hdue
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake at hwake
    rw [hup] at hwake
    unfold tx.Stack.needs_link_drain
    by_cases hpos : s.link.owed_len > 0#usize
    · simp [hpos]
    · simp only [hpos, decide_false, Bool.false_or, show ¬ (0#usize > 0#usize) by decide] at hwake
      have hw_min : min s.link.due.val s.link.arp_due.val ≤ w.val := by
        rw [LinkEffect.deferred_now_eq] at hwake
        obtain ⟨wd, hwd, hrun⟩ := LinkEffect.wake_deferred_effect fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.link
        have hat : ∀ a0 : U64, a0.val = min s.link.due.val s.link.arp_due.val →
            (if a0 ≤ s.link.now then
              (if LinkEffect.deferredAt s.link.deferred s.link.now = true then
                fictionet_layer_link.Link.wake_deferred
                  fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
                  s.link
              else ok a0)
            else ok a0) = ok w →
            min s.link.due.val s.link.arp_due.val ≤ w.val := by
          intro a0 hatv h
          by_cases hle : a0 ≤ s.link.now
          · by_cases hd : LinkEffect.deferredAt s.link.deferred s.link.now = true
            · simp only [hle, hd, ↓reduceIte, hwd, Result.ok.injEq] at h
              subst h
              have hlev : a0.val ≤ s.link.now.val := hle
              cases hrun with
              | up hup' => rw [hup] at hup'; exact absurd hup' (by decide)
              | next _ _ hwv => omega
              | timer _ hno =>
                exfalso; apply hno
                by_cases ha : s.link.arp_due.val < s.link.due.val
                · exact Or.inr (Or.inl (show s.link.arp_due.val ≤ s.link.now.val by omega))
                · exact Or.inr (Or.inr (show s.link.due.val ≤ s.link.now.val by omega))
            · simp only [hle, hd, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h
              rw [← h]; omega
          · simp only [hle, ↓reduceIte, Result.ok.injEq] at h
            rw [← h]; omega
        by_cases ha : s.link.arp_due < s.link.due
        · simp only [ha, ↓reduceIte, Std.bind_ok] at hwake
          have : s.link.arp_due.val < s.link.due.val := ha
          exact hat _ (by omega) hwake
        · simp only [ha, ↓reduceIte, Std.bind_ok] at hwake
          have : ¬ (s.link.arp_due.val < s.link.due.val) := ha
          exact hat _ (by omega) hwake
      have hge : s.last_now >= s.link_due := by
        show s.link_due.val ≤ s.last_now.val
        omega
      simp [hge]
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
theorem needs_link_drain_complete_rfc_deferred (s : Stack R MB)
    (hcache : s.link_due.val = min s.link.due.val s.link.arp_due.val)
    (hup : s.link.owed_up_len = 0#usize)
    (hdeferred : s.link.deferred = .At s.link.now) :
    (∃ w, fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
          fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
          s.link = ok w ∧
        ((s.link.owed_len > 0#usize ∨ s.link_due.val ≤ s.link.now.val) →
          w.val = min (s.link.now.val + 1) (U64.max - 1)) ∧
        (¬ (s.link.owed_len > 0#usize ∨ s.link_due.val ≤ s.link.now.val) →
          w.val = s.link_due.val) ∧
        (tx.Stack.needs_link_drain s = ok true ↔
          (s.link.owed_len > 0#usize ∨ s.link_due.val ≤ s.last_now.val))) ∧
    (∀ lastSent,
      s.link.due.val = lastSent + s.link.nd.retrans_ms.val →
      Link.Nd.Host.NsSpacing s.link.nd.retrans_ms.val [lastSent, s.last_now.val] →
      tx.Stack.needs_link_drain s = ok true) := by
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
  · obtain ⟨w, hw, run⟩ := LinkEffect.wake_effect fictionet_layer_link.memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32 s.link
    have hdrain : tx.Stack.needs_link_drain s = ok true ↔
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

open Aeneas Aeneas.Std Result ControlFlow Error

namespace StackEffect.Tx

variable {R MB : Usize}

theorem needs_link_drain_eq (self : Stack R MB) :
    tx.Stack.needs_link_drain self = (do
  ok ((self.link.owed_len > 0#usize) || (self.last_now >= self.link_due))
  ) := by
  rfl

end StackEffect.Tx
