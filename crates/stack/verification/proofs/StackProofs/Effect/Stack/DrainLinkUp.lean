import FictionetStack.Groups.Stack_drain_link_up_loop
import IpLayer.Top.Wake
import Link.Spec.NdHost
import LinkLayer.Top.WakeClock
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.ClampedNow
import StackProofs.Effect.Stack.DrainPull
import StackProofs.Effect.Stack.LowerWake
import StackProofs.Effect.Stack.NextPollMs
import StackProofs.Effect.Stack.SyncLinkDue

/-! # After `drain_link_up` nothing is owed up, and the stack's next poll is after its clock -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open _root_.Link.Calls (LinkMemory)
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackDifftest

variable {im : IpMemory}

/-- Draining `Link`'s `owed_up` queue empties `owed_up_len`, refreshes
    `link_due = min(link.due, link.arp_due)`, preserves the host's RFC 4861
    §6.3.2 link parameters (`Link.Nd.Host.Variables.parameters`), and leaves
    `Stack.next_poll_ms` after `last_now` exactly when each end of a static
    route that IP's clock has not reached is after `last_now`, if a poll is scheduled. The
    upper layer is told after each notice, and its `unblocked` answers. 
`six.len ≤ 8` is stated over the translated state, as the acceptance check
requires; IP's relation proves it of every related state
(`IpLayerTop.IpRelHosts.six_len`). IP walks its eight IPv6 slots up to `six.len` on an
address report.
The ARP premise is needed: with the ARP timer due and nothing else owed,
the drain leaves the timer due and the stack polls at once (native run
2026-12-13: all other premises held, `arp_due = 0`, `last_now = 5`; `next_poll_ms`
answered 5).
The ordinary notice limit fits the link's ring of notices, as `Link::new` requires: a pull from a ring at the
ordinary limit with an untold router retries the router report
(`Link::pull_owed`), and past the ring that write fails, so without it the
drain fails (Lean check: link owed_up_len = upward_notices = 49,
owed_up_start = 15, Ethernet, untold router, neither timer due). -/
theorem drain_link_up_quiescent_rfc {m : LinkMemory} {U : Type} (UpperInst : Upper U) (upper : U)
    (hupper : ∀ u, ∃ u', UpperInst.unblocked u = ok u')
    (hfailed : ∀ u now token, ∃ u', UpperInst.failed_v6 u now token = ok u') (s : stackOn! m im)
    (hstart : s.link.owed_up_start.val < (LinkMemory.notices s.link).length)
    (hlnow : s.link.now.val < s.link.due.val)
    (hnow : s.last_now.val < s.link.due.val)
    (harp : s.last_now.val < s.link.arp_due.val)
    (howed : s.link.owed_len = 0#usize)
    (owes : s.ip.host.reports.len = 0#usize ∧ s.ip.host.icmp.len = 0#usize)
    (hreasm : s.ip.reasm.earliest = core.num.U64.MAX)
    (hwant : s.ip.host.want_wake = core.num.U64.MAX)
    (hsix : s.ip.host.six.len.val ≤ 8)
    (hnotices : s.link.upward_notices.val ≤ (LinkMemory.notices s.link).length)
    (hnext : s.link.nd.router_next.val < 2) :
    ∃ s' upper', Stack.drain_link_up m.mem im.mem UpperInst s upper = ok (s', upper') ∧
      s'.link.owed_up_len = 0#usize ∧
      s'.link_due.val = min s'.link.due.val s'.link.arp_due.val ∧
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ ∧
      (∀ w, Stack.next_poll_ms m.mem im.mem s' s'.last_now core.num.U64.MAX = ok (some w) →
        (s'.last_now.val < w.val ↔
          (∀ route ∈ s'.ip.host.routes4.val.take s'.ip.host.routes4_len.val,
            s'.ip.host.now.val < route.expires_at.val → s'.last_now.val < route.expires_at.val) ∧
          ∀ route ∈ s'.ip.host.routes6.val.take s'.ip.host.routes6_len.val,
            s'.ip.host.now.val < route.expires_at.val → s'.last_now.val < route.expires_at.val)) := by
  obtain ⟨l', ip', upper', hl', hup0, holen, hdue, harp_eq, hnd_eq, reasm, ipQuiet, want, lnow⟩ :=
    drain_link_up_loop_quiet UpperInst hupper hfailed (pendingLinkDrain s.link) s.link s.ip upper s.last_now
      owes rfl hstart hlnow hnow hsix hnotices hnext
  let ld := if l'.due < l'.arp_due then l'.due else l'.arp_due
  let s' : stackOn! m im := { s with link := l', ip := ip', link_due := ld }
  have hsync : Stack.sync_link_due m.mem im.mem { s with link := l', ip := ip' } = ok s' := by
    rw [StackEffect.sync_link_due_eq]
    by_cases hlt : l'.due < l'.arp_due <;> simp [s', ld, hlt]
  have hld_val : s'.link_due.val = min s'.link.due.val s'.link.arp_due.val := by
    dsimp [s', ld]
    by_cases hlt : l'.due < l'.arp_due
    · have : l'.due.val < l'.arp_due.val := hlt
      simp [hlt]; omega
    · have : ¬ (l'.due.val < l'.arp_due.val) := hlt
      simp [hlt]; omega
  have hdrain : Stack.drain_link_up m.mem im.mem UpperInst s upper = ok (s', upper') := by
    unfold Stack.drain_link_up
    rw [hl']
    simp only [Std.bind_ok, Std.uncurry_apply_pair, hsync]
  -- The link's wake is after the stack's clock: nothing is owed and both timers are after it.
  obtain ⟨lw, hlw, hlw_gt⟩ := LinkLayerTop.wake_later m.mem (s := s'.link) (t := s'.last_now.val)
    (holen.trans howed) hup0 (hdue ▸ hnow) (harp_eq ▸ harp) (.inr (lnow.trans_le (by scalar_tac)))
  -- With no ICMP message owed, a time is before IP's wake when it is before the routes' ends.
  obtain ⟨iw, iwRun, ends⟩ := IpLayerTop.before_wake_iff (StackEffect.stackMem im) (s := s'.ip) rfl rfl ipQuiet
    (want.trans hwant) ((congrArg (·.earliest) reasm).trans hreasm)
  simp only [Slice.from_val] at ends
  let lower : U64 := if lw < iw then lw else iw
  have lowerVal : lower.val = min lw.val iw.val := by
    dsimp only [lower]
    split <;> scalar_tac
  have hlower : Stack.lower_wake m.mem im.mem s' = ok lower := by
    exact StackEffect.lower_wake_idle hlw iwRun ipQuiet.2
  have lowerMinMax : (if lower < core.num.U64.MAX then ok lower else ok core.num.U64.MAX) =
      (ok lower : Result U64) := by
    by_cases hlt : lower < core.num.U64.MAX
    · simp [hlt]
    · have hle := u64_le_max lower
      have hmax : lower = core.num.U64.MAX := UScalar.eq_of_val_eq (by
        have hnot : ¬ (lower.val < core.num.U64.MAX.val) := hlt
        omega)
      simp [hmax]
  have hparams :
      Link.Nd.Host.Variables.parameters
        ⟨s'.link.nd.link_mtu.val, s'.link.nd.cur_hop_limit.val,
         s'.link.nd.base_reachable_ms.val, s'.link.nd.reachable_ms.val,
         s'.link.nd.retrans_ms.val⟩ =
      Link.Nd.Host.Variables.parameters
        ⟨s.link.nd.link_mtu.val, s.link.nd.cur_hop_limit.val,
         s.link.nd.base_reachable_ms.val, s.link.nd.reachable_ms.val,
         s.link.nd.retrans_ms.val⟩ := by
    dsimp [s']
    rw [hnd_eq]
  refine ⟨s', upper', hdrain, hup0, hld_val, hparams, ?_⟩
  intro w hnext
  have lwMax : lw.val ≤ U64.max := by scalar_tac
  rw [StackEffect.next_poll_ms_eq, StackEffect.clamped_now_eq, StackEffect.clampedNow, ite_self] at hnext
  simp only [Std.bind_ok, hlower] at hnext
  rw [lowerMinMax] at hnext
  simp only [Std.bind_ok] at hnext
  refine Iff.trans ?_ ((ends s'.last_now.val).trans (and_iff_right (by omega)))
  by_cases hmax : lower = core.num.U64.MAX
  · simp [hmax] at hnext
  · by_cases elapsed : lower < s'.last_now
    · simp only [hmax, elapsed, ↓reduceIte, ok.injEq, Option.some.injEq] at hnext
      have early : lower.val < s'.last_now.val := elapsed
      rw [← hnext]
      omega
    · simp only [hmax, elapsed, ↓reduceIte, ok.injEq, Option.some.injEq] at hnext
      rw [← hnext]
      omega

end StackDifftest
