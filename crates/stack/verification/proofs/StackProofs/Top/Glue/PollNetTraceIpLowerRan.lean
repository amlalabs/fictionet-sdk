import IpLayer.Top.Offered
import StackProofs.Top.Glue.PollNetTraceIpLower
import StackProofs.Top.Glue.PollNetTraceIpFollow
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeLowerFrame
import StackProofs.Effect.Tx.PrepareIp
import StackProofs.Lemmas.Driven.IpMemory

/-! # A lower step that returned made the calls listed for it

Each function below returned, so each call in it returned. The list is read off the same
calls in the same order, and each starts from the IP the one before it left. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type}

theorem stack_prepare_link_keeps {a b : stackOn! lm im} {plan : Option tx.LinkPlan}
    (run : tx.Stack.prepare_link lm.mem im.mem a = ok (plan, b)) : b.ip = a.ip ∧ b.last_now = a.last_now := by
  unfold tx.Stack.prepare_link at run
  obtain ⟨⟨next, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
  have kept := stack_sync_link_due_keeps sync
  cases next with
  | none => cases Library.ok_inj run; exact kept
  | some =>
    simp only at run
    split at run <;> (cases Library.ok_inj run; exact kept)

/-- The plan of a packet of IP's own is for the message its ring offers. -/
def LowerPlanOffered (plan : Option tx.LowerStep) (ready : stackOn! lm im) : Prop :=
  ∀ own, plan = some (.Ip own) → ∃ found, Host.front (ipMem im) ready.ip.host = ok (some found) ∧
    own.total.val = own.link_len.val + found.len.val

/-- `prepare_lower_ip` made the calls of `lowerIpCalls`. -/
theorem lowerIpCalls_ran {s ready : stackOn! lm im} {plan : Option tx.LowerStep}
    (run : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (plan, ready)) :
    ∃ calls, lowerIpCalls s = ok calls ∧ IpCallsRan calls s.ip ready.ip ∧ LowerPlanOffered plan ready := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨step, waiting⟩, whole, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have asked := whole
  rw [StackEffect.Tx.prepare_ip_eq] at asked
  obtain ⟨⟨offered, prepared⟩, first, asked⟩ := Library.bind_ok_inv asked
  change (ipTakes im).LayerInst.prepare s.ip s.last_now = _ at first
  simp only [uncurry_apply_pair] at asked
  unfold lowerIpCalls
  follow first
  cases offered with
  | none =>
    cases Library.ok_inj asked
    cases Library.ok_inj run
    exact ⟨_, rfl, .one (.prepare first), fun _ no => by cases no⟩
  | some unit =>
    obtain ⟨⟨sending, headed⟩, header, asked⟩ := Library.bind_ok_inv asked
    change lm.takes.LayerInst.header s.link unit.requested = _ at header
    simp only [uncurry_apply_pair] at asked
    follow header
    obtain ⟨⟨left_, result⟩, branch, asked⟩ := Library.bind_ok_inv asked
    simp only [uncurry_apply_pair] at asked
    obtain ⟨_, sync, asked⟩ := Library.bind_ok_inv asked
    cases Library.ok_inj asked
    obtain ⟨ip, clock⟩ := stack_sync_link_due_keeps sync
    cases sending with
    | Now found =>
      obtain ⟨total, sum, branch⟩ := Library.bind_ok_inv branch
      obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
      cases Library.ok_inj branch
      cases Library.ok_inj run
      refine ⟨_, rfl, by rw [ip]; exact .one (.prepare first), ?_⟩
      rintro _ ⟨⟩
      refine ⟨unit, by rw [ip]; exact (IpLayerTop.Offered.of_prepare first).front StackDriven.ipMem_laws, ?_⟩
      exact (UScalar.add_equiv found.len unit.len |> fun h => by rw [sum] at h; exact h.2.1)
    | Never why =>
      obtain ⟨after, dropped, branch⟩ := Library.bind_ok_inv branch
      change (ipTakes im).LayerInst.unsent prepared s.last_now why = _ at dropped
      cases Library.ok_inj branch
      follow dropped
      obtain ⟨⟨next, drained⟩, again, run⟩ := Library.bind_ok_inv run
      obtain ⟨kept, _⟩ := stack_prepare_link_keeps again
      simp only [uncurry_apply_pair, bind_ok] at run
      refine ⟨_, rfl, ?_, ?_⟩
      · have last : ready.ip = after := by
          cases next <;> (cases Library.ok_inj run; exact kept.trans ip)
        rw [last]; exact .call (.prepare first) (.one (.unsent dropped))
      · intro _ own; cases next <;> (cases Library.ok_inj run; cases own)
    | Later =>
      obtain ⟨⟨asked_, retry⟩, wait, branch⟩ := Library.bind_ok_inv branch
      cases Library.ok_inj branch
      have askedIp : left_.ip = prepared := by
        rcases StackEffect.Tx.askRetry_ran wait with ⟨_, _, rfl⟩ | ⟨⟨_, rfl⟩, _⟩ <;> rfl
      have waitIp : waiting.ip = prepared := ip.trans askedIp
      dsimp only
      follow whole
      obtain ⟨⟨next, drained⟩, again, run⟩ := Library.bind_ok_inv run
      obtain ⟨kept, sameClock⟩ := stack_prepare_link_keeps again
      simp only [uncurry_apply_pair] at run
      obtain ⟨told, tells, run⟩ := Library.bind_ok_inv run
      have last : ready = told ∧ ∀ own, plan ≠ some (.Ip own) := by
        cases next <;> (cases Library.ok_inj run; exact ⟨rfl, fun _ no => by cases no⟩)
      obtain ⟨rfl, notOwn⟩ := last
      cases retry with
      | none =>
        cases Library.ok_inj tells
        exact ⟨_, rfl, by rw [kept, waitIp]; exact .one (.prepare first), fun _ own => (notOwn _ own).elim⟩
      | some retry =>
        follow again
        obtain ⟨⟨same, wait⟩, chosen, tells⟩ := Library.bind_ok_inv tells
        simp only [uncurry_apply_pair] at tells
        obtain ⟨after, written, tells⟩ := Library.bind_ok_inv tells
        cases Library.ok_inj tells
        have chose : same = drained ∧ lowerRetry drained next.isNone retry = ok wait := by
          unfold lowerRetry
          cases next with
          | some => cases Library.ok_inj chosen; cases retry <;> exact ⟨rfl, rfl⟩
          | none =>
            cases retry with
            | At _ =>
              simp only [core.option.Option.is_none, ↓reduceIte, bind_ok, Bool.false_eq_true] at chosen
              cases Library.ok_inj chosen
              exact ⟨rfl, rfl⟩
            | OnLowerProgress =>
              simp only [core.option.Option.is_none, ↓reduceIte, bind_ok] at chosen
              obtain ⟨wake, woke, chosen⟩ := Library.bind_ok_inv chosen
              obtain ⟨_, when_, chosen⟩ := Library.bind_ok_inv chosen
              cases Library.ok_inj chosen
              change lm.takes.LayerInst.wake drained.link = _ at woke
              refine ⟨rfl, ?_⟩
              simp only [Option.isNone_none]
              follow woke
              exact when_
        obtain ⟨rfl, chose⟩ := chose
        follow chose
        change (ipTakes im).LayerInst.deferred_for same.ip same.last_now wait = _ at written
        follow written
        have from_ : same.ip = prepared := kept.trans waitIp
        refine ⟨_, rfl, .call (.prepare first) ?_, fun _ own => (notOwn _ own).elim⟩
        rw [← from_]; exact .one (.deferredFor written)

/-- IP's turn in `prepare_lower`, or its clock alone. -/
theorem lowerRestCalls_ran {s ready : stackOn! lm im} {plan : Option tx.LowerStep}
    (run : (do
      let b ← tx.Stack.needs_ip_drain lm.mem im.mem s
      if b then tx.Stack.prepare_lower_ip lm.mem im.mem s
      else
        let h ← Host.path_mtu_clock (ipMem im) s.ip.host s.last_now
        ok (none, { s with ip := { s.ip with host := h } })) = ok (plan, ready)) :
    ∃ calls, lowerRestCalls s = ok calls ∧ IpCallsRan calls s.ip ready.ip ∧ LowerPlanOffered plan ready := by
  obtain ⟨due, needs, run⟩ := Library.bind_ok_inv run
  unfold lowerRestCalls
  rw [needs, bind_ok]
  cases due with
  | true => exact lowerIpCalls_ran run
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
    obtain ⟨host, clock, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rw [clock, bind_ok]
    exact ⟨_, rfl, .one (.pathMtuClock clock), fun _ no => by cases no⟩

/-- `prepare_lower` made the calls of `lowerPrepareCalls`. -/
theorem lowerPrepareCalls_ran {s ready : stackOn! lm im} {plan : Option tx.LowerStep}
    (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (plan, ready)) :
    ∃ calls, lowerPrepareCalls s = ok calls ∧ IpCallsRan calls s.ip ready.ip ∧ LowerPlanOffered plan ready := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨due, needs, run⟩ := Library.bind_ok_inv run
  unfold lowerPrepareCalls
  rw [needs, bind_ok]
  cases due with
  | true =>
    simp only [↓reduceIte] at run ⊢
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨linkPlan, next⟩, prepared, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨kept, _⟩ := stack_prepare_link_keeps prepared
    rw [prepared]
    simp only [bind_ok, uncurry_apply_pair]
    cases linkPlan with
    | none => rw [← kept]; exact lowerRestCalls_ran run
    | some =>
      cases Library.ok_inj run
      exact ⟨[], rfl, by rw [kept]; exact .none _, fun _ no => by cases no⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
    obtain ⟨link, advanced, run⟩ := Library.bind_ok_inv run
    rw [advanced, bind_ok]
    exact lowerRestCalls_ran (s := { s with link }) run

/-- `emit_lower` made the calls of `lowerEmitCalls`. -/
theorem lowerEmitCalls_ran {s after : stackOn! lm im} {step : tx.LowerStep} {out written : Slice U8}
    (offered : LowerPlanOffered (some step) s) (run : tx.Stack.emit_lower lm.mem im.mem s step out = ok (after, written)) :
    ∃ calls, lowerEmitCalls s step out = ok calls ∧ IpCallsRan calls s.ip after.ip := by
  unfold tx.Stack.emit_lower at run
  unfold lowerEmitCalls
  cases step with
  | Link plan =>
    dsimp only at run ⊢
    unfold tx.Stack.emit_link at run
    dsimp only at run
    split at run
    · rename_i room
      rw [ite_eq_left room]
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨ip, progress, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      change (ipTakes im).LayerInst.lower_progress s.ip = _ at progress
      follow progress
      exact ⟨_, rfl, by rw [(stack_sync_link_due_keeps sync).1]; exact .one (.lowerProgress progress)⟩
    · rename_i room
      rw [ite_eq_right room]
      cases Library.ok_inj run
      exact ⟨[], rfl, .none _⟩
  | Ip plan =>
    dsimp only at run ⊢
    unfold tx.Stack.emit_ip at run
    dsimp only at run
    split at run
    · rename_i room
      rw [ite_eq_left room]
      obtain ⟨⟨part, _⟩, opened, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨ip, packet⟩, emitted, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      change (ipTakes im).LayerInst.emit s.ip s.last_now part = _ at emitted
      follow opened
      follow emitted
      obtain ⟨found, front, total⟩ := offered plan rfl
      have size : part.length = found.len.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at room
        obtain ⟨⟨ordered, fits⟩, enough⟩ := room
        have ordered : plan.link_len.val ≤ plan.total.val := ordered
        have fits : plan.total.val ≤ plan.frame_len.val := fits
        have enough : plan.frame_len.val ≤ out.length := enough
        obtain ⟨sub, back, again, value, _⟩ := Machines.Calls.index_range_mut out plan.link_len plan.total
          ⟨ordered, fits.trans enough⟩
        rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst, again] at opened
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj opened
        rw [Slice.length, value, List.slice_length]
        change plan.total.val ≤ plan.frame_len.val at fits
        have : out.val.length = out.length := rfl
        omega
      exact ⟨_, rfl, by rw [(stack_sync_link_due_keeps sync).1]; exact .one (.emit front size emitted)⟩
    · rename_i room
      rw [ite_eq_right room]
      cases Library.ok_inj run
      exact ⟨[], rfl, .none _⟩

/-- **A lower step that returned made exactly the calls listed for it**, each the literal
call it names, from the IP before the step to the IP after it. -/
theorem lowerStepCalls_ran {driver : device.Device D} {now : fictionet_core.Time} {s after : stackOn! lm im} {dev dev' : D}
    {went : iface.Went} (run : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, after, dev')) :
    ∃ calls, lowerStepCalls driver now s dev = ok calls ∧ IpCallsRan calls s.ip after.ip := by
  unfold iface.egress.InterfaceOf.lower_step at run
  obtain ⟨⟨plan, ready⟩, prepare, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨first, listed, ran, offered⟩ := lowerPrepareCalls_ran prepare
  unfold lowerStepCalls
  rw [listed, bind_ok, prepare]
  simp only [bind_ok, uncurry_apply_pair]
  cases plan with
  | none => cases Library.ok_inj run; exact ⟨_, rfl, ran⟩
  | some step =>
    change iface.egress.InterfaceOf.lower_send lm.mem im.mem driver ready now dev step = _ at run
    unfold iface.egress.InterfaceOf.lower_send at run
    obtain ⟨size, sized, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨room, _⟩, asked, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    dsimp only
    rw [sized, bind_ok, asked]
    simp only [bind_ok, uncurry_apply_pair]
    cases room with
    | none => cases Library.ok_inj run; exact ⟨_, rfl, ran⟩
    | some out =>
      obtain ⟨⟨_, _⟩, emitted, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      obtain ⟨more, listed, next⟩ := lowerEmitCalls_ran offered emitted
      dsimp only
      rw [listed, bind_ok]
      exact ⟨_, rfl, ran.trans next⟩

end StackGlue.Poll
