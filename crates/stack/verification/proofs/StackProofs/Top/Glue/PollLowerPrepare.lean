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

private theorem call_time_idem (now : U64) :
    Machines.callNow (Machines.callNow now) = Machines.callNow now := by
  apply UScalar.eq_of_val_eq
  rw [Machines.callNow_val, Machines.callNow_val]
  omega

private theorem path_mtu_clock_callNow (host : fictionet_layer_ip.Host im.M
    (Std.Array fictionet_layer_ip.Cidr4 4#usize) (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize) (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize) im.Reassembly
    im.Messages im.MessageBytes
    (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize))
    (now : U64) :
    fictionet_layer_ip.Host.path_mtu_clock (ipMem im) host (Machines.callNow now) =
      fictionet_layer_ip.Host.path_mtu_clock (ipMem im) host now := by
  rw [IpLayerPmtu.path_mtu_clock_eq, IpLayerPmtu.path_mtu_clock_eq]
  split
  · unfold fictionet_layer_ip.Host.tick
    rw [Machines.call_time_eq, Machines.call_time_eq, call_time_idem]
  · rfl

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
  have hIcmpZero : s.ip.host.icmp.len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp hOrBits).1).1
  have hR4Zero : s.ip.host.routes4_len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp (Nat.or_eq_zero_iff.mp hOrBits).1).2
  have hR6Zero : s.ip.host.routes6_len = 0#usize :=
    UScalar.eq_of_val_eq (Nat.or_eq_zero_iff.mp hOrBits).2
  have hRoutesZero : s.ip.host.routes4_len ||| s.ip.host.routes6_len = 0#usize := by
    rw [hR4Zero, hR6Zero]; decide
  have hNow1Le : (Machines.callNow s.last_now).val ≤ s.last_now.val := by
    rw [Machines.callNow_val]; exact Nat.min_le_left _ _
  have hWantGt : s.last_now.val < s.ip.host.want_wake.val := by
    change ¬ (s.ip.host.want_wake.val ≤ s.last_now.val) at hWant; omega
  have hWantResult :
      (if s.ip.host.want_wake != core.num.U64.MAX then do
        let eff ← if Machines.callNow s.last_now > s.ip.host.now then ok (Machines.callNow s.last_now)
          else ok s.ip.host.now
        if s.ip.host.want_wake = 0#u64 then
          let limit ← core.num.U64.MAX - 1#u64
          if eff < limit then eff + 1#u64 else ok limit
        else if s.ip.host.want_wake ≤ eff then ok core.num.U64.MAX else ok s.ip.host.want_wake
      else ok s.ip.host.want_wake) = ok s.ip.host.want_wake := by
    by_cases hMax : s.ip.host.want_wake = core.num.U64.MAX
    · simp [hMax]
    · have hNeMax : (s.ip.host.want_wake != core.num.U64.MAX) = true := by simp [hMax]
      have hNz : s.ip.host.want_wake ≠ 0#u64 := by
        intro h0
        have h0v : s.ip.host.want_wake.val = 0 := by rw [h0]; rfl
        omega
      rw [ite_eq_left hNeMax]
      by_cases hGt : Machines.callNow s.last_now > s.ip.host.now
      · rw [ite_eq_left hGt, Std.bind_ok, ite_eq_right hNz]
        have hNotLe : ¬ (s.ip.host.want_wake ≤ Machines.callNow s.last_now) := by
          change ¬ (s.ip.host.want_wake.val ≤ (Machines.callNow s.last_now).val); omega
        rw [ite_eq_right hNotLe]
      · rw [ite_eq_right hGt, Std.bind_ok, ite_eq_right hNz]
        have hNotLe : ¬ (s.ip.host.want_wake ≤ s.ip.host.now) := by
          change ¬ (s.ip.host.want_wake.val ≤ s.ip.host.now.val); omega
        rw [ite_eq_right hNotLe]
  obtain ⟨h1, hClkRun, hClkNow, hClkIcmp⟩ :
      ∃ h1, fictionet_layer_ip.Host.path_mtu_clock (ipMem im) s.ip.host s.last_now = ok h1 ∧
        h1.now.val ≤ s.last_now.val ∧ h1.icmp.len = 0#usize := by
    rw [IpLayerPmtu.path_mtu_clock_eq]
    by_cases hAct : s.ip.host.has_pmtu4 || s.ip.host.has_pmtu6
    · obtain ⟨eff, h1, hTick⟩ := IpLayerHost.host_tick_val (ipMem im) s.ip.host s.last_now
      refine ⟨h1, by simp [hAct, hTick.run], ?_, ?_⟩
      · rw [hTick.host_eq]; dsimp only
        rw [hTick.eff_val]; omega
      · rw [hTick.host_eq]; exact hIcmpZero
    · exact ⟨s.ip.host, by simp [hAct], ipClock, hIcmpZero⟩
  have hReasmGt : s.last_now.val < s.ip.reasm.earliest.val := by
    change ¬ (s.ip.reasm.earliest.val ≤ s.last_now.val) at hReasm; omega
  have hReasmSkip :
      (if s.ip.reasm.earliest != core.num.U64.MAX then do
        let eff ← if Machines.callNow s.last_now > h1.now then ok (Machines.callNow s.last_now)
          else ok h1.now
        let i20 ← fictionet_layer_ip.reasm.Reassembly.wake (ipMem im) s.ip.reasm
        if i20 ≤ eff then fictionet_layer_ip.Ip.expire (ipMem im) { s.ip with host := h1 } eff
        else ok { s.ip with host := h1 }
      else ok { s.ip with host := h1 }) = ok { s.ip with host := h1 } := by
    by_cases hMax : s.ip.reasm.earliest = core.num.U64.MAX
    · simp [hMax]
    · have hNeMax : (s.ip.reasm.earliest != core.num.U64.MAX) = true := by simp [hMax]
      rw [ite_eq_left hNeMax]
      unfold fictionet_layer_ip.reasm.Reassembly.wake
      by_cases hGt : Machines.callNow s.last_now > h1.now
      · rw [ite_eq_left hGt, Std.bind_ok, Std.bind_ok]
        have hNotLe : ¬ (s.ip.reasm.earliest ≤ Machines.callNow s.last_now) := by
          change ¬ (s.ip.reasm.earliest.val ≤ (Machines.callNow s.last_now).val); omega
        rw [ite_eq_right hNotLe]
      · rw [ite_eq_right hGt, Std.bind_ok, Std.bind_ok]
        have hNotLe : ¬ (s.ip.reasm.earliest ≤ h1.now) := by
          change ¬ (s.ip.reasm.earliest.val ≤ h1.now.val); omega
        rw [ite_eq_right hNotLe]
  have hNoMsg : fictionet_layer_ip.icmp.Icmp.front (ipMem im) h1.icmp = ok none := by
    simp [fictionet_layer_ip.icmp.Icmp.front, hClkIcmp]
  rw [hClkRun, Std.bind_ok]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
    (ipMem im) s.ip s.last_now = ok (none, { s.ip with host := h1 })
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
  rw [Machines.call_time_eq, Std.bind_ok, hWantResult, Std.bind_ok]
  simp only [lift, hRoutesZero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  change (fictionet_layer_ip.Host.path_mtu_clock (ipMem im) s.ip.host (Machines.callNow s.last_now) >>= _) = _
  rw [path_mtu_clock_callNow, hClkRun, bind_tc_eq, Std.bind_ok]
  simp only [hClkIcmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  rw [hReasmSkip, Std.bind_ok, hNoMsg, Std.bind_ok]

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
