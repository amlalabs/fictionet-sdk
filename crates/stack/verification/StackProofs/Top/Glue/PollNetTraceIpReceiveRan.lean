import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.PollNetTraceIpFast

/-! # A frame and a pull make the calls listed for them

From the native equation of the step alone: the list exists, and its calls, one after the
other, take IP from where the step found it to where the step left it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {U : Type} {up : Upper U} {ip ip' : StackEffect.StackIp R MB} {u u' : U} {now : U64}

/-- Link's deadline is no part of IP. -/
theorem sync_link_due_ip {s s' : Stack R MB} (run : Stack.sync_link_due s = ok s') : s'.ip = s.ip := by
  rw [StackEffect.sync_link_due_eq] at run
  split at run <;> exact (Library.ok_inj run) ▸ rfl

theorem error_taken_calls (run : error_taken up ip u now = ok (ip', u')) :
    ∃ calls, errorTakenCalls up ip u now = ok calls ∧ IpCallsRan calls ip ip' := by
  unfold error_taken at run
  obtain ⟨⟨lesson, heard⟩, asked, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases lesson with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨[], by simp only [errorTakenCalls, asked, bind_ok, uncurry_apply_pair], .none _⟩
  | some lesson =>
    obtain ⟨told, learned, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine ⟨[⟨.pathTooBig lesson, now, ip, told⟩], ?_, .one (.pathTooBig learned)⟩
    simp only [errorTakenCalls, asked, bind_ok, uncurry_apply_pair]
    rw [show fictionet_layer_ip.Ip.path_too_big (StackEffect.Tx.ipMem R MB) ip now lesson = ok told from learned, bind_ok]

theorem deliver_ip_held_calls (run : deliver_ip_held up ip u now = ok (ip', u')) :
    ∃ calls, heldCalls up ip u now = ok calls ∧ IpCallsRan calls ip ip' := by
  unfold deliver_ip_held at run
  obtain ⟨record, held, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨asked, why⟩, answered, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨told, heard⟩, lesson, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨after, released, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨calls, made, ran⟩ := error_taken_calls lesson
  refine ⟨calls ++ [⟨.release why, now, told, after⟩], ?_, ran.trans (.one (.release released))⟩
  unfold heldCalls
  rw [show (StackDriven.Prepare.ipTakes R MB).held ip = ok record from held, bind_ok]
  refine (congrArg (Std.bind · _) (show _ = ok (asked, why) from answered)).trans ?_
  simp only [bind_ok, uncurry_apply_pair, made, lesson]
  exact (congrArg (Std.bind · _) (show _ = ok after from released)).trans (bind_ok _ _)

theorem deliver_ip_packet_calls {packet : fictionet_interface_packets.ToIp (Slice U8)}
    {refusal : Option fictionet_interface_packets.Taken}
    (run : deliver_ip_packet up ip u now packet = ok (refusal, ip', u')) :
    ∃ calls, packetCalls up ip u now packet = ok calls ∧ IpCallsRan calls ip ip' := by
  unfold deliver_ip_packet at run
  obtain ⟨_, told, run⟩ := StackEffect.RouteTold.of_run run
  obtain ⟨⟨answer, arrived⟩, arrives, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have arrives : (StackDriven.Prepare.ipTakes R MB).arrive ip now packet = ok (answer, arrived) := arrives
  unfold packetCalls
  rw [told.goes_on, arrives]
  simp only [bind_ok, uncurry_apply_pair]
  cases answer with
  | Done =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, _⟩ := run
    exact ⟨_, rfl, .one (.arrive arrives)⟩
  | Refused =>
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, _⟩ := run
    exact ⟨_, rfl, .one (.arrive arrives)⟩
  | Held =>
    obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl, _⟩ := run
    obtain ⟨calls, made, ran⟩ := deliver_ip_held_calls held
    exact ⟨_, by simp only [made, bind_ok], .call (.arrive arrives) ran⟩
  | Up handed =>
    obtain ⟨error, kind, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨why, heard⟩, upper, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨answered, replied, run⟩ := Library.bind_ok_inv run
    simp only [kind, upper, replied, bind_ok, uncurry_apply_pair]
    have refused : IpCallsRan (match why with
        | none => []
        | some why => [⟨.refused why, now, arrived, answered⟩]) arrived answered := by
      unfold answer_ip_refusal at replied
      cases why with
      | none => obtain rfl := Library.ok_inj replied; exact .none _
      | some why => exact .one (.refused replied)
    cases error with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl, _⟩ := run
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact ⟨_, rfl, .call (.arrive arrives) (by rw [List.append_nil]; exact refused)⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨⟨_, _⟩, lesson, run⟩ := Library.bind_ok_inv run
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl, _⟩ := run
      obtain ⟨calls, made, ran⟩ := error_taken_calls lesson
      simp only [↓reduceIte, made, bind_ok]
      exact ⟨_, rfl, .call (.arrive arrives) (refused.trans ran)⟩

/-- **A delivered frame makes the calls listed for it.** -/
theorem deliver_frame_calls {s s' : Stack R MB} {frame : Slice U8}
    (run : Stack.deliver_frame up s u frame = ok (s', u')) :
    ∃ calls, frameCalls up s u frame = ok calls ∧ IpCallsRan calls s.ip s'.ip := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨answer, link⟩, arrives, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨mid, _⟩, went, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨last, synced, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
  rw [sync_link_due_ip synced]
  unfold frameCalls
  rw [show StackDriven.Prepare.linkTakes.arrive s.link s.last_now { bytes := frame } = ok (answer, link) from arrives]
  simp only [bind_ok, uncurry_apply_pair]
  cases answer with
  | Done =>
    unfold Stack.link_took at went
    obtain ⟨after, told, went⟩ := Library.bind_ok_inv went
    obtain ⟨_, _, went⟩ := Library.bind_ok_inv went
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj went
    exact ⟨[⟨.unblocked, s.last_now, s.ip, after⟩], (congrArg (Std.bind · _) (show _ = ok after from told)).trans (bind_ok _ _),
      .one (.unblocked told)⟩
  | Held =>
    obtain ⟨_, _, went⟩ := Library.bind_ok_inv went
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj went
    exact ⟨[], rfl, .none _⟩
  | Refused =>
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj went
    exact ⟨[], rfl, .none _⟩
  | Up packet =>
    obtain ⟨⟨why, after, heard⟩, delivered, went⟩ := Library.bind_ok_inv went
    simp only [uncurry_apply_pair] at went
    obtain ⟨calls, made, ran⟩ := deliver_ip_packet_calls delivered
    have kept : mid.ip = after := by
      cases why with
      | none => obtain ⟨rfl, _⟩ := Library.ok_pair_inj went; rfl
      | some why =>
        unfold Stack.ip_refused at went
        obtain ⟨_, _, went⟩ := Library.bind_ok_inv went
        obtain ⟨_, _, went⟩ := Library.bind_ok_inv went
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj went
        rfl
    exact ⟨calls, made, kept ▸ ran⟩

/-- The same for the loop's own branch, on its medium. -/
theorem deliver_branch_calls {p : PublicProfile} {isIp acquiring : Bool} {s s' : Stack p.R p.MB} {set set' : p.Sockets}
    {frame : Slice U8}
    (medium : acquiring = false → (isIp = true → s.link.medium = .Ip) ∧ (isIp = false → s.link.medium = .Ethernet))
    (run : deliverForBranch isIp acquiring p.tcp p.udp s set frame = ok (s', set')) :
    ∃ calls, frameCalls (socketUpper p.tcp p.udp) s set frame = ok calls ∧ IpCallsRan calls s.ip s'.ip :=
  deliver_frame_calls ((deliver_branch_eq isIp acquiring p.tcp p.udp s set frame medium).symm.trans run)

theorem drain_calls {link : StackEffect.DrainLink} {out : StackEffect.DrainLink × StackEffect.StackIp R MB × U}
    (run : StackEffect.DrainRun up now link ip u out) :
    ∃ calls, DrainCalls up now link ip u calls ∧ IpCallsRan calls ip out.2.1 := by
  induction run with
  | stop pull => exact ⟨[], .stop pull, .none _⟩
  | taken pull told _ ih =>
    obtain ⟨calls, made, ran⟩ := ih
    exact ⟨calls, .taken pull told made, ran⟩
  | @up l _ i i₁ i₂ _ _ _ _ failure x pull done read handed told _ ih =>
    obtain ⟨calls, made, ran⟩ := ih
    have arrives : (StackDriven.Prepare.ipTakes R MB).arrive i now x = ok (.Done, i₁) := by
      unfold deliver_link_up_notice at done
      obtain ⟨⟨answer, _⟩, arrives, done⟩ := Library.bind_ok_inv done
      simp only [uncurry_apply_pair] at done
      cases answer <;> (obtain ⟨truth, rfl⟩ := Library.ok_pair_inj done; first | exact arrives | cases truth)
    have read : (StackDriven.Prepare.ipTakes R MB).LayerInst.take_failed_v6 i₁ = ok (failure, i₂) := read
    exact ⟨_, .notice pull arrives read handed told made, .call (.arrive arrives) (.call (.takeFailed6 read) ran)⟩

/-- **A pull makes the calls listed for it.** -/
theorem stack_pull_calls {s s' : Stack R MB} {linked : Bool} (run : Stack.pull up s u = ok (linked, s', u')) :
    ∃ calls, PullCalls up s u calls ∧ IpCallsRan calls s.ip s'.ip := by
  unfold Stack.pull at run
  obtain ⟨⟨mid, _⟩, drained, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨_, rfl, _⟩ := run
  unfold PullCalls
  by_cases due : ((s.link.owed_up_len > 0#usize) || (s.last_now >= s.link_due)) = true
  · simp only [ite_eq_left due] at drained ⊢
    unfold Stack.drain_link_up at drained
    obtain ⟨⟨link, after, _⟩, looped, drained⟩ := Library.bind_ok_inv drained
    simp only [uncurry_apply_pair] at drained
    obtain ⟨last, synced, drained⟩ := Library.bind_ok_inv drained
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj drained
    rw [sync_link_due_ip synced]
    exact drain_calls ((StackEffect.drain_link_up_loop_iff up _ _ _ _ _).1 looped)
  · simp only [ite_eq_right due] at drained ⊢
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj drained
    exact ⟨[], rfl, .none _⟩

#print axioms deliver_frame_calls
#print axioms deliver_branch_calls
#print axioms stack_pull_calls

end StackGlue.Poll
