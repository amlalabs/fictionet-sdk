import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.Memory
import StackProofs.Effect.Tx.PrepareIp
import FictionetStack.Groups.tx_Stack_needs_link_drain
import FictionetStack.Groups.tx_Stack_prepare_lower

/-! The exact native plan for sending the head of the prepared IP queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

/-- The selected plan records the returned IP head and the successful Link header
read on the actual stack that entered the IP preparation. -/
structure NativeOwedPreparedPlan (entry staged : stackOn! lm im) (plan : tx.IpOnlyPlan) : Prop where
  headers : ∃ (ipHeader : layer.Header (fictionet_interface_packets.Frame U32))
      (linkHeader : layer.Header fictionet_interface_frames.Device),
    fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      (ipMem im) entry.ip entry.last_now = ok (some ipHeader, staged.ip) ∧
    fictionet_layer_ip.icmp.Icmp.front (ipMem im) staged.ip.host.icmp = ok (some ipHeader) ∧
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      lm.mem entry.link plan.request = ok (.Now linkHeader, staged.link) ∧
    plan.request = ipHeader.requested ∧ plan.link_len = linkHeader.len ∧
    plan.total.val - plan.link_len.val = ipHeader.len.val
  linkFits : plan.link_len ≤ plan.total
  ipFits : plan.total ≤ plan.frame_len
  clock : staged.last_now = entry.last_now

private theorem nativeOwedSyncFrame {before after : stackOn! lm im}
    (run : Stack.sync_link_due lm.mem im.mem before = ok after) :
    after.link = before.link ∧ after.ip = before.ip ∧ after.last_now = before.last_now := by
  rw [StackEffect.sync_link_due_eq] at run
  split_ifs at run <;> (cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩)

private theorem nativePrepareIp_plan {entry staged : stackOn! lm im} {plan : tx.IpOnlyPlan}
    (run : tx.Stack.prepare_ip lm.mem im.mem entry = ok (some (.Emit plan), staged)) :
    NativeOwedPreparedPlan entry staged plan := by
  rw [StackEffect.Tx.prepare_ip_eq] at run
  obtain ⟨⟨unit, writtenIp⟩, ipPrepare, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases unit with
  | none => cases (Library.ok_pair_inj run).1
  | some ipHeader =>
    obtain ⟨⟨sending, writtenLink⟩, linkHeader, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨left, step⟩, branch, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨after, sync, run⟩ := Library.bind_ok_inv run
    obtain ⟨stepEq, stateEq⟩ := Library.ok_pair_inj run
    have stepEq := Option.some.inj stepEq
    subst after
    cases sending with
    | Later =>
      obtain ⟨⟨_, _⟩, _, branch⟩ := Library.bind_ok_inv branch
      simp only [Std.uncurry_apply_pair] at branch
      rw [stepEq] at branch
      cases (Library.ok_pair_inj branch).2
    | Never why =>
      obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
      rw [stepEq] at branch
      cases (Library.ok_pair_inj branch).2
    | Now linkHdr =>
      obtain ⟨total, add, branch⟩ := Library.bind_ok_inv branch
      obtain ⟨frameLen, length, branch⟩ := Library.bind_ok_inv branch
      rw [stepEq] at branch
      obtain ⟨rfl, stepEq⟩ := Library.ok_pair_inj branch
      cases stepEq
      obtain ⟨writtenLinkEq, writtenIpEq, clock⟩ := nativeOwedSyncFrame sync
      have sum : total.val = linkHdr.len.val + ipHeader.len.val := by
        change UScalar.add linkHdr.len ipHeader.len = ok total at add
        unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt at add
        split_ifs at add
        · simp [Result.ofOption] at add
          rw [← add]
          simp
        · simp [Result.ofOption] at add
      have padding : total ≤ frameLen := by
        by_cases short : total < linkHdr.least
        · rw [ite_eq_left short] at length
          cases Library.ok_inj length
          exact le_of_lt short
        · rw [ite_eq_right short] at length
          cases Library.ok_inj length
          exact le_refl _
      have front := ip_prepare_some_front ipPrepare
      refine ⟨⟨ipHeader, linkHdr, ?_, ?_, ?_, rfl, rfl, ?_⟩, ?_, padding, clock⟩
      · rw [writtenIpEq]
        exact ipPrepare
      · rw [writtenIpEq]
        exact front
      · rw [writtenLinkEq]
        exact linkHeader
      · change total.val - linkHdr.len.val = ipHeader.len.val
        omega
      · change linkHdr.len ≤ total
        scalar_tac

private theorem nativePrepareLowerIp_select {entry staged : stackOn! lm im} {plan : tx.IpOnlyPlan}
    (run : tx.Stack.prepare_lower_ip lm.mem im.mem entry = ok (some (.Ip plan), staged)) :
    tx.Stack.prepare_ip lm.mem im.mem entry = ok (some (.Emit plan), staged) := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨selection, next⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases selection with
  | none => cases (Library.ok_pair_inj run).1
  | some choice =>
    cases choice with
    | Emit selected =>
      cases Library.ok_inj run
      exact prepared
    | DrainLink retry =>
      obtain ⟨⟨selection, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases selection <;> cases (Library.ok_pair_inj run).1

private theorem nativeOwedIdleLink_keeps_ip {before entry : stackOn! lm im}
    (run : tx.Stack.prepare_link lm.mem im.mem before = ok (none, entry)) :
    entry.ip = before.ip ∧ entry.last_now = before.last_now := by
  unfold tx.Stack.prepare_link at run
  obtain ⟨⟨next, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, sync, run⟩ := Library.bind_ok_inv run
  cases next with
  | none =>
    cases (Library.ok_pair_inj run).2
    exact (nativeOwedSyncFrame sync).2
  | some _ =>
    dsimp only at run
    split at run <;> cases (Library.ok_pair_inj run).1

/-- Identify the real entry to IP preparation. The preceding Link call can
update Link but keeps the incoming IP state and call clock. -/
theorem native_prepare_lower_owed_plan_with_entry
    {before staged : stackOn! lm im} {plan : tx.IpOnlyPlan}
    (run : tx.Stack.prepare_lower lm.mem im.mem before = ok (some (.Ip plan), staged)) :
    ∃ entry, NativeOwedPreparedPlan entry staged plan ∧
      entry.ip = before.ip ∧ entry.last_now = before.last_now ∧
      tx.Stack.needs_ip_drain lm.mem im.mem entry = ok true ∧
      ((tx.Stack.needs_link_drain lm.mem im.mem before = ok true ∧ tx.Stack.prepare_link lm.mem im.mem before = ok (none, entry)) ∨
        (tx.Stack.needs_link_drain lm.mem im.mem before = ok false ∧
          ∃ link, fictionet_layer_link.Link.advance lm.mem before.link before.last_now = ok link ∧
            entry = { before with link := link })) := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨needsLink, linkDecision, run⟩ := Library.bind_ok_inv run
  cases needsLink with
  | true =>
    rw [ite_eq_left rfl] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨linkPlan, entry⟩, linkPrepared, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases linkPlan with
    | some _ => cases (Library.ok_pair_inj run).1
    | none =>
      obtain ⟨needsIp, ipDecision, run⟩ := Library.bind_ok_inv run
      cases needsIp with
      | true =>
        rw [ite_eq_left rfl] at run
        obtain ⟨ip, clock⟩ := nativeOwedIdleLink_keeps_ip linkPrepared
        exact ⟨entry, nativePrepareIp_plan (nativePrepareLowerIp_select run), ip, clock,
          ipDecision, .inl ⟨linkDecision, linkPrepared⟩⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).1
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at run
    obtain ⟨advanced, advance, run⟩ := Library.bind_ok_inv run
    obtain ⟨needsIp, ipDecision, run⟩ := Library.bind_ok_inv run
    cases needsIp with
    | true =>
      rw [ite_eq_left rfl] at run
      exact ⟨{ before with link := advanced }, nativePrepareIp_plan (nativePrepareLowerIp_select run),
        rfl, rfl, ipDecision, .inr ⟨linkDecision, advanced, advance, rfl⟩⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1

/-- When the actual lower scheduler selects an IP plan, its successful IP
preparation determines the actual staged FIFO head and Link header. -/
theorem native_prepare_lower_owed_plan {before staged : stackOn! lm im} {plan : tx.IpOnlyPlan}
    (run : tx.Stack.prepare_lower lm.mem im.mem before = ok (some (.Ip plan), staged)) :
    ∃ entry, NativeOwedPreparedPlan entry staged plan := by
  obtain ⟨entry, prepared, _⟩ := native_prepare_lower_owed_plan_with_entry run
  exact ⟨entry, prepared⟩

end StackGlue.Poll
