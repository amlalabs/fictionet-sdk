import LinkLayer.Top.PreparedReady
import LinkLayer.Top.Written
import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollNetTraceWriteProducer
import StackProofs.Top.Glue.PollNativeLowerFrame
import StackProofs.Top.Glue.PollNativeOwedPreparedPlan
import StackProofs.Top.Glue.PollNativeOwedLinkPayload
import StackProofs.Top.Glue.PollRankLowerIp

/-! # The producer of a lower step's write -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D : Type} {driver : device.Device D} {now : fictionet_core.Time}

open private lent_recorded send_recorded from StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep

/-! ## The preparation writes nothing -/

private theorem ip_calls_quiet {s : stackOn! lm im} {calls : List (IpCallAt im)} (made : lowerIpCalls s = ok calls) :
    ipCallsWriting calls = [] := by
  unfold lowerIpCalls at made
  obtain ⟨⟨found, prepared⟩, _, made⟩ := Library.bind_ok_inv made
  simp only [uncurry_apply_pair] at made
  cases found with
  | none => cases Library.ok_inj made; rfl
  | some unit =>
    obtain ⟨⟨sending, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    cases sending with
    | Now _ => cases Library.ok_inj made; rfl
    | Never why =>
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made; rfl
    | Later =>
      obtain ⟨⟨step, _⟩, _, made⟩ := Library.bind_ok_inv made
      simp only [uncurry_apply_pair] at made
      rcases step with _ | (_ | (_ | retry))
      · cases Library.ok_inj made; rfl
      · cases Library.ok_inj made; rfl
      · cases Library.ok_inj made; rfl
      · obtain ⟨⟨_, _⟩, _, made⟩ := Library.bind_ok_inv made
        simp only [uncurry_apply_pair] at made
        obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
        cases Library.ok_inj made; rfl

private theorem rest_calls_quiet {s : stackOn! lm im} {calls : List (IpCallAt im)} (made : lowerRestCalls s = ok calls) :
    ipCallsWriting calls = [] := by
  unfold lowerRestCalls at made
  obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
  cases due with
  | true => exact ip_calls_quiet (by simpa using made)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    cases Library.ok_inj made; rfl

private theorem prepare_calls_quiet {s : stackOn! lm im} {calls : List (IpCallAt im)}
    (made : lowerPrepareCalls s = ok calls) : ipCallsWriting calls = [] := by
  unfold lowerPrepareCalls at made
  obtain ⟨due, _, made⟩ := Library.bind_ok_inv made
  cases due with
  | true =>
    simp only [↓reduceIte] at made
    obtain ⟨⟨plan, _⟩, _, made⟩ := Library.bind_ok_inv made
    simp only [uncurry_apply_pair] at made
    cases plan with
    | none => exact rest_calls_quiet made
    | some _ => cases Library.ok_inj made; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at made
    obtain ⟨_, _, made⟩ := Library.bind_ok_inv made
    exact rest_calls_quiet made

/-! ## The plan of a frame of Link -/

private theorem prepare_link_plan {s mid : stackOn! lm im} {plan : tx.LinkPlan}
    (run : tx.Stack.prepare_link lm.mem im.mem s = ok (some plan, mid)) : plan.frame_len = plan.len := by
  unfold tx.Stack.prepare_link at run
  obtain ⟨⟨next, _⟩, prepared, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases next with
  | none => cases (Library.ok_pair_inj run).1
  | some unit =>
    have least := LinkLayerTop.prepared_least_zero prepared
    have long : ¬ unit.len < unit.least := by rw [least]; scalar_tac
    simp only [long, ↓reduceIte] at run
    cases (Library.ok_pair_inj run).1; rfl

private theorem prepare_lower_ip_link_plan {s mid : stackOn! lm im} {plan : tx.LinkPlan}
    (run : tx.Stack.prepare_lower_ip lm.mem im.mem s = ok (some (.Link plan), mid)) : plan.frame_len = plan.len := by
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨step, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  rcases step with _ | (_ | retry)
  · cases (Library.ok_pair_inj run).1
  · cases (Library.ok_pair_inj run).1
  · obtain ⟨⟨next, _⟩, prepared, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases next with
    | none => cases (Library.ok_pair_inj run).1
    | some _ => cases (Library.ok_pair_inj run).1; exact prepare_link_plan prepared

private theorem prepare_lower_link_plan {s mid : stackOn! lm im} {plan : tx.LinkPlan}
    (run : tx.Stack.prepare_lower lm.mem im.mem s = ok (some (.Link plan), mid)) : plan.frame_len = plan.len := by
  unfold tx.Stack.prepare_lower at run
  obtain ⟨due, _, run⟩ := Library.bind_ok_inv run
  have rest {s : stackOn! lm im} {host : Result (StackDifftest.StackHost im)}
      {after : StackDifftest.StackHost im → stackOn! lm im} {due : Bool}
      (run : (if due then tx.Stack.prepare_lower_ip lm.mem im.mem s else do
        let h ← host
        ok (none, after h)) = ok (some (.Link plan), mid)) : plan.frame_len = plan.len := by
    cases due with
    | true => exact prepare_lower_ip_link_plan (by simpa using run)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
  cases due with
  | true =>
    simp only [↓reduceIte] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨next, _⟩, prepared, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases next with
    | some _ => cases (Library.ok_pair_inj run).1; exact prepare_link_plan prepared
    | none =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      exact rest run
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    exact rest run

private theorem lower_step_again {s ready : stackOn! lm im} {dev : D} {plan : Option tx.LowerStep}
    (prepared : tx.Stack.prepare_lower lm.mem im.mem s = ok (plan, ready)) (l : List (PublicDeviceEntry D)) :
    iface.egress.InterfaceOf.lower_step lm.mem im.mem (recordingDevice driver) s now (dev, l) = (match plan with
      | none => ok (.Nothing, ready, (dev, l))
      | some step => iface.egress.InterfaceOf.lower_send lm.mem im.mem (recordingDevice driver) ready now (dev, l) step) := by
  unfold iface.egress.InterfaceOf.lower_step
  simp only [prepared, Std.bind_ok, uncurry_apply_pair]
  cases plan <;> rfl

theorem lower_step_produced {s s' : stackOn! lm im} {dev dev' : D} {went : iface.Went} {calls : List (IpCallAt im)}
    (ran : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, s', dev'))
    (made : lowerStepCalls driver now s dev = ok calls) :
    ∃ entries device, PublicStepOrder driver now false dev went entries device dev' ∧
      (∀ l, iface.egress.InterfaceOf.lower_step lm.mem im.mem (recordingDevice driver) s now (dev, l) =
        ok (went, s', dev', l ++ entries)) ∧ LowerProduced s s' now calls went device := by
  unfold iface.egress.InterfaceOf.lower_step at ran
  obtain ⟨⟨plan, ready⟩, prepared, ran⟩ := Library.bind_ok_inv ran
  unfold lowerStepCalls at made
  obtain ⟨first, firstMade, made⟩ := Library.bind_ok_inv made
  have quiet := prepare_calls_quiet firstMade
  rw [prepared, Std.bind_ok, uncurry_apply_pair] at made
  simp only [uncurry_apply_pair] at ran
  have again (l : List (PublicDeviceEntry D)) :=
    lower_step_again (driver := driver) (now := now) (dev := dev) prepared l
  cases plan with
  | none =>
    cases Library.ok_inj ran
    cases Library.ok_inj made
    exact ⟨[], [], .idle (.inl rfl), fun l => by rw [again, List.append_nil], .unwritten nofun quiet⟩
  | some plan =>
    have clock : ready.last_now = s.last_now := prepare_lower_keeps_last_now prepared
    simp only [iface.egress.InterfaceOf.lower_send] at ran again
    obtain ⟨len, length, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨⟨_, _⟩, lent, ran⟩ := Library.bind_ok_inv ran
    simp only [length, Std.bind_ok] at again
    simp only [length, lent, Std.bind_ok, uncurry_apply_pair] at made
    rcases lent_recorded lent with ⟨raw, back, transmit, unavailable, rfl, rfl, over⟩ |
      ⟨buffer, back, transmit, enough, rfl, same, over⟩
    · cases Library.ok_inj ran
      cases Library.ok_inj made
      exact ⟨_, _, .full transmit unavailable,
        fun l => by rw [again]; simp only [over l, Std.bind_ok, uncurry_apply_pair], .unwritten nofun quiet⟩
    · simp only [uncurry_apply_pair] at ran
      obtain ⟨⟨next, bytes⟩, emit, ran⟩ := Library.bind_ok_inv ran
      simp only [uncurry_apply_pair, same] at ran
      obtain ⟨_, sent, ran⟩ := Library.bind_ok_inv ran
      cases Library.ok_inj ran
      obtain ⟨second, secondMade, made⟩ := Library.bind_ok_inv made
      cases Library.ok_inj made
      obtain ⟨emitted, emittedLen, _, filled⟩ := emit_lower_prefix_local length enough emit
      refine ⟨_, _, .sent transmit enough emittedLen filled sent, fun l => ?_, ?_⟩
      · rw [again]
        obtain ⟨back', lent', same'⟩ := over l
        simp only [lent', Std.bind_ok, uncurry_apply_pair, emit, same', send_recorded sent, List.append_assoc,
          List.cons_append, List.nil_append]
      have fits : len.val ≤ buffer.length := enough
      have size : emitted.val.length = len.val := congrArg UScalar.val emittedLen
      have front {body : List U8} {rest : List U8} (whole : bytes.val = body ++ rest) (same : body.length = len.val) :
          emitted.val = body := by
        have all := grantWriteback_val (buf := buffer) (emitted := emitted) (by change emitted.val.length ≤ _; omega)
        rw [← filled, whole] at all
        exact ((List.append_inj all (by omega)).1).symm
      have both : ipCallsWriting (first ++ second) = ipCallsWriting second := by
        rw [ipCallsWriting_append, quiet, List.nil_append]
      cases plan with
      | Link plan =>
        have equal := prepare_lower_link_plan prepared
        obtain ⟨n, m⟩ := plan
        obtain rfl : m = n := equal
        cases Library.ok_inj length
        obtain ⟨body, wire, used, wrote, progress, whole, _⟩ := emit_link_written fits emit
        have wireLen : wire.length = m.val := by
          have short : m.val ≤ buffer.val.length := fits
          rw [(LinkLayerTop.Written.emit wrote).length, Slice.length, used, List.length_take]
          exact Nat.min_eq_left short
        have one : second = [⟨.lowerProgress, ready.last_now, ready.ip, next.ip⟩] := by
          have guard : m ≤ Slice.len buffer := enough
          simp only [lowerEmitCalls, le_refl, guard, decide_true, Bool.and_self, ↓reduceIte] at secondMade
          obtain ⟨_, heard, secondMade⟩ := Library.bind_ok_inv secondMade
          cases Library.ok_inj (heard.symm.trans progress)
          exact (Library.ok_inj secondMade).symm
        rw [clock] at wrote one
        exact .link prepared (by rw [both, one]; rfl) progress used wrote ⟨rfl, rfl⟩ (front (whole wireLen) wireLen)
      | Ip plan =>
        cases Library.ok_inj length
        obtain ⟨entry, planned, _, _⟩ := native_prepare_lower_owed_plan_with_entry prepared
        obtain ⟨_, linkHeader, _, headed, _, linkLen, _⟩ := planned.headers
        have offset := native_link_header_payload_offset headed
        rw [← linkLen] at offset
        obtain ⟨body, packet, framed, wire, used, wrote, packetLen, behind, wrapped, whole, _⟩ :=
          emit_ip_written planned.linkFits planned.ipFits fits emit
        have framedLen : framed.length = plan.total.val := by
          have a : plan.link_len.val ≤ plan.total.val := planned.linkFits
          have b : plan.total.val ≤ plan.frame_len.val := planned.ipFits
          change packet.val.length = _ at packetLen
          change plan.frame_len.val ≤ buffer.val.length at fits
          rw [Slice.length, behind, List.length_append, List.length_take]; omega
        obtain ⟨wireLen, carried⟩ := native_link_wrap_keeps_payload offset
          (by rw [framedLen]; exact planned.linkFits) wrapped
        have one : second = [⟨.emit body packet, ready.last_now, ready.ip, next.ip⟩] := by
          have g₁ : plan.link_len ≤ plan.total := planned.linkFits
          have g₂ : plan.total ≤ plan.frame_len := planned.ipFits
          have g₃ : plan.frame_len ≤ Slice.len buffer := enough
          simp only [lowerEmitCalls, g₁, g₂, g₃, decide_true, Bool.and_self, ↓reduceIte] at secondMade
          obtain ⟨⟨part, _⟩, opened, secondMade⟩ := Library.bind_ok_inv secondMade
          simp only [uncurry_apply_pair] at secondMade
          obtain ⟨part', _, opened', partVal, _⟩ := Machines.Calls.index_range_mut buffer plan.link_len plan.total
            ⟨planned.linkFits, le_trans planned.ipFits enough⟩
          rw [Slice.index_mut_SliceIndexRangeUsizeSliceInst] at opened
          cases Library.ok_inj (opened.symm.trans opened')
          obtain rfl : part = body := Slice.ext _ _ (by rw [partVal, used, List.slice, List.drop_take])
          obtain ⟨⟨_, _⟩, again, secondMade⟩ := Library.bind_ok_inv secondMade
          cases Library.ok_inj (again.symm.trans wrote)
          exact (Library.ok_inj secondMade).symm
        rw [clock] at wrote one wrapped
        refine .ip prepared (by rw [both, one]; rfl) used (Nat.le_trans (m := plan.frame_len.val) planned.ipFits fits) wrote behind wrapped ?_ ?_ rfl ?_
        · rw [offset, linkRoom]; cases ready.link.medium <;> simp [isIpMediumBool, fictionet_layer_link.HEADER]
        · rw [carried, behind, List.drop_left']
          change plan.frame_len.val ≤ buffer.val.length at fits
          have a : plan.link_len.val ≤ plan.total.val := planned.linkFits
          have b : plan.total.val ≤ plan.frame_len.val := planned.ipFits
          rw [List.length_take]; omega
        · refine front (whole wireLen) ?_
          have b : plan.total.val ≤ plan.frame_len.val := planned.ipFits
          have c : wire.val.length = plan.total.val := wireLen.trans framedLen
          rw [List.length_append, List.length_replicate]; omega

#print axioms lower_step_produced

end StackGlue.Poll
