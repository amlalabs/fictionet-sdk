import CallTime
import FictionetLayerIp.Groups.Ip_ready
import IpLayer.Effect.Ip.Deferred
import IpLayer.Effect.PathMtuClock
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Step.Prepare
import IpLayer.Top.Join.Retries
import Library

/-! # Whether IP has a message to send now: `Ip::ready`

`ready` tells whether a message is owed that waits for nothing: no retry holds it, and it was not
put off at the clock of the call, the later of the time given and the one of IP. After a `prepare` that offers nothing, and after
`deferred_for`, no message is ready. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip Machines

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- A message is owed that waits for nothing at `now`. -/
def ipReady (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) : Bool :=
  decide (s.host.icmp.len.val ≠ 0) && (s.retry.isNone &&
    decide (s.deferred_at.val ≠ max (callNow now).val s.host.now.val))

theorem ip_ready_effect (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) : Ip.ready mem s now = ok (ipReady s now) := by
  obtain ⟨eff, effRun, effVal⟩ : ∃ eff : U64, (if callNow now > s.host.now then ok (callNow now) else ok s.host.now) = ok eff ∧
      eff.val = max (callNow now).val s.host.now.val := by
    by_cases later : callNow now > s.host.now
    · exact ⟨_, by rw [ite_eq_left later], by scalar_tac⟩
    · exact ⟨_, by rw [ite_eq_right later], by scalar_tac⟩
  unfold Ip.ready ipReady
  by_cases empty : s.host.icmp.len = 0#usize
  · simp [empty]
  · have some_ : s.host.icmp.len.val ≠ 0 := fun zero => empty (UScalar.eq_of_val_eq zero)
    cases waits : s.retry with
    | some _ => simp [empty, core.option.Option.is_some]
    | none =>
      have same : s.deferred_at = eff ↔ s.deferred_at.val = eff.val :=
        ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
      simp only [empty, ↓reduceIte, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
        call_time_eq, bind_ok, effRun, ok.injEq, some_, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        Option.isNone_none, ← effVal, ← same]
      by_cases h : s.deferred_at = eff <;> simp [h]

theorem ipReady_empty {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (empty : s.host.icmp.len.val = 0) :
    ipReady s now = false := by
  simp [ipReady, empty]

theorem ipReady_retry {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {wait} (waits : s.retry = some wait) :
    ipReady s now = false := by
  simp [ipReady, waits]

theorem ipReady_deferred {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (off : s.deferred_at.val = max (callNow now).val s.host.now.val) : ipReady s now = false := by
  simp [ipReady, off]

/-- When no message is ready, none is owed, a retry holds the first, or it was put off at the
clock of the call. -/
theorem of_ipReady_false {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (quiet : ipReady s now = false) :
    s.host.icmp.len.val = 0 ∨ s.retry.isSome = true ∨ s.deferred_at.val = max (callNow now).val s.host.now.val := by
  unfold ipReady at quiet
  cases waits : s.retry with
  | some _ => exact .inr (.inl rfl)
  | none =>
    simp only [waits, Option.isNone_none, Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at quiet
    exact quiet.imp_right .inr

/-- When `prepare` offers nothing, no owed message can be sent at that time. -/
theorem prepare_none_not_ready {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s done : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare mem s now = ok (none, done)) :
    ipReady done now = false := by
  rcases IpLayerExpire.ip_prepare_none run with empty | held | off
  · exact ipReady_empty empty
  · obtain ⟨_, waits⟩ := Option.ne_none_iff_exists'.mp held
    exact ipReady_retry waits
  · exact ipReady_deferred off

/-- A message put off at a time cannot be sent at that time. -/
theorem deferred_for_not_ready {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s done : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {retry : fictionet_core.layer.Retry}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem s now retry = ok done) :
    ipReady done now = false := by
  obtain ⟨_, _, put, rfl⟩ := IpLayerTop.deferred_for_state run
  obtain ⟨_, ran, at_⟩ := ip_deferred_effect mem s now
  cases Library.ok_inj (put.symm.trans ran)
  exact ipReady_deferred (by rw [callNow_val]; exact at_)

/-- The clock of the learned path sizes keeps the owed messages. -/
theorem path_mtu_clock_keeps_icmp {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host done : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (run : Host.path_mtu_clock mem host now = ok done) : done.icmp = host.icmp := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at run
  split at run
  · obtain ⟨⟨_, _⟩, ticked, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    cases Library.ok_inj ((IpLayerHost.host_tick_spec mem host now).symm.trans ticked)
    rfl
  · cases Library.ok_inj run; rfl

#print axioms prepare_none_not_ready
#print axioms deferred_for_not_ready
#print axioms path_mtu_clock_keeps_icmp

end IpEffect
