import IpLayer.Top.PrepareIdle
import LinkLayer.Top.PreparedReady
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Driven.PrepareLower
import StackProofs.Effect.Tx.NeedsIpDrain
import StackProofs.Effect.Tx.PrepareLowerIdle
import StackProofs.Effect.Tx.PrepareLowerRetry
import Library

/-! Uniform lower preparation against the Link/IP chain and the four-layer join. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackDriven.Prepare (ipLayer chainPrepare)
open StackEffect.Tx (ipMem)

variable {im : IpMemory}

/-! ## `prepare_lower` against `chainPrepare` -/

/-- Whenever `needs_ip_drain` is `false` and IP's clock is no later than the
stack's, full IP preparation offers nothing and updates only the path MTU
clock, with no settled-clock or infinite-reassembly restriction. -/
theorem ip_prepare_when_stack_skips (s : stackOn! lm im)
    (ipIdle : tx.Stack.needs_ip_drain lm.mem im.mem s = ok false)
    (ipClock : s.ip.host.now.val ≤ s.last_now.val) :
    (ipLayer im).prepare s.ip s.last_now = (do
      let h ← fictionet_layer_ip.Host.path_mtu_clock (ipMem im) s.ip.host s.last_now
      ok (none, { s.ip with host := h })) := by
  unfold tx.Stack.needs_ip_drain at ipIdle
  simp only [lift,
    fictionet_layer_ip.reasm.Reassembly.wake, Std.bind_ok, Result.ok.injEq,
    Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at ipIdle
  obtain ⟨⟨hQueued, hReasm⟩, hWant⟩ := ipIdle
  have hOrBits := congrArg UScalar.val hQueued
  simp only [UScalar.val_or] at hOrBits
  have hIcmpZero : IpEffect.OwesNone s.ip.host :=
    IpEffect.owes_none_val.mpr (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp hOrBits).1).1)
  have hR4Zero : s.ip.host.routes4_len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp hOrBits).1).2
  have hR6Zero : s.ip.host.routes6_len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp hOrBits).2
  have early : max (Machines.callNow s.last_now).val s.ip.host.now.val ≤ s.last_now.val := by
    rw [Machines.callNow_val]; omega
  obtain ⟨clock, _, moved, ran, stays, -⟩ := IpLayerTop.prepare_idle (mem := ipMem im) (now := s.last_now) hIcmpZero hR4Zero hR6Zero
    (.inr (early.trans_lt (not_le.mp hReasm)))
  obtain rfl := stays (.inr (early.trans_lt (not_le.mp hWant)))
  rw [moved, Std.bind_ok]
  exact ran

/-- Read the exact quiet lower receipt on the native stack independent of
the cursor's prior reservation. -/
def NetworkPrepareQuiet (s : stackOn! lm im) : Prop :=
  ∃ pending, chainPrepare lm im ⟨s.link, s.ip, .Nothing⟩ s.last_now = ok (none, ⟨s.link, s.ip, pending⟩)

private def mkLinkOffer (header : layer.Header fictionet_interface_frames.Device) : tx.LowerStep :=
  .Link { len := header.len,
          frame_len := if header.len < header.least then header.least else header.len }

/-- A quiet second prepare may replace a wait for lower progress by the
finite wake reported by Link. An offered frame keeps the original retry. -/
def lowerRetryAfterPrepare (next : Option (layer.Header fictionet_interface_frames.Device))
    (retry : layer.Retry) (now wake : U64) : layer.Retry :=
  match retry, next with
  | .OnLowerProgress, none =>
    if wake > now then
      if wake != core.num.U64.MAX then .At wake else .OnLowerProgress
    else .OnLowerProgress
  | _, _ => retry

#print axioms ip_prepare_when_stack_skips
end StackGlue.Poll
