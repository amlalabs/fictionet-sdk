import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollBareIpLoopbackDevice

/-! # What a replay over the bare-IP loopback shows of the device

A call that takes no device shows none. Two polls, the first of an empty loopback that leaves one frame there and the
second of that loopback that leaves it empty, show that frame written and then read. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

theorem loopback_sent {now : fictionet_core.Time} {dev done : BareIpLoopbackState}
    {frames : List (GrantFrameOp BareIpLoopbackState)} (trace : TxGrantTrace bareIpLoopbackDevice now dev frames done) :
    done.queue = dev.queue ++ frames.map GrantFrameOp.emitted := by
  induction trace with
  | nil => simp
  | denied transmit unavailable _ ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj transmit)
    rw [ih]
  | @sent dev done sent len buf emitted written back frames transmit enough emittedLen writeback send _ ih =>
    have exact_ := bareIpLoopbackStorage.exactSlice dev now len buf back transmit
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj transmit)
    cases Library.ok_inj send
    have same_ : emitted.length = buf.length := by
      rw [exact_, grantUsedPrefix_length]; exact congrArg UScalar.val emittedLen
    rw [ih, writeback, grantWriteback_eq_self same_]
    simp

private theorem loopback_read {now : fictionet_core.Time} {dev done : BareIpLoopbackState} {frames : List (Slice U8)}
    (trace : RxDeviceTrace bareIpLoopbackDevice now dev frames done) : frames = dev.queue ∧ done.queue = [] := by
  induction trace with
  | @none d d₁ recvNone =>
    obtain ⟨empty, rfl⟩ := Prod.mk.inj (Library.ok_inj recvNone)
    exact ⟨(List.head?_eq_none_iff.mp empty).symm, List.head?_eq_none_iff.mp empty⟩
  | @frame d d₁ d₂ d₃ frame rest recvSome rel _ ih =>
    obtain ⟨head, rfl⟩ := Prod.mk.inj (Library.ok_inj recvSome)
    cases Library.ok_inj rel
    obtain ⟨tail, queued⟩ := List.head?_eq_some_iff.mp head
    exact ⟨by rw [ih.1, queued]; rfl, ih.2⟩

/-- The first poll finds the loopback empty and leaves one frame there; the second leaves it empty. -/
theorem loopback_frame_shown {now₁ now₂ : fictionet_core.Time} {pkt : Slice U8} {mid₁ mid₂ : BareIpLoopbackState}
    {frames₁ frames₂ : List (Slice U8)} {writes₁ writes₂ : List (DeviceTransmitFrame BareIpLoopbackState)}
    (read₁ : RxDeviceTrace bareIpLoopbackDevice now₁ ⟨[], none⟩ frames₁ mid₁)
    (sent₁ : TxGrantTrace bareIpLoopbackDevice now₁ mid₁ (writes₁.map DeviceTransmitFrame.operation) ⟨[pkt], none⟩)
    (read₂ : RxDeviceTrace bareIpLoopbackDevice now₂ ⟨[pkt], none⟩ frames₂ mid₂)
    (sent₂ : TxGrantTrace bareIpLoopbackDevice now₂ mid₂ (writes₂.map DeviceTransmitFrame.operation) ⟨[], none⟩) :
    ∃ write : DeviceTransmitFrame BareIpLoopbackState, write.operation.emitted = pkt ∧
      frames₁ = [] ∧ writes₁ = [write] ∧ frames₂ = [pkt] ∧ writes₂ = [] := by
  obtain ⟨none₁, empty₁⟩ := loopback_read read₁
  obtain ⟨one, empty₂⟩ := loopback_read read₂
  have wrote := loopback_sent sent₁
  have nothing := loopback_sent sent₂
  rw [empty₁, List.nil_append] at wrote
  rw [empty₂, List.nil_append] at nothing
  obtain ⟨_, ops, emitted⟩ := List.map_eq_singleton_iff.mp wrote.symm
  obtain ⟨write, rfl, rfl⟩ := List.map_eq_singleton_iff.mp ops
  exact ⟨write, emitted, none₁, rfl, one, List.map_eq_nil_iff.mp (List.map_eq_nil_iff.mp nothing.symm)⟩

variable {p : PublicProfile} {a b c : p.State} {start last : PublicModel p} {seen : List (PublicObservation p)}

theorem replay_cons {call : PublicCall p a b} {rest : PublicTrace p b c}
    (replay : PublicReplay p (.cons call rest) start last seen) :
    ∃ next head tail, call.Valid p start next head ∧ PublicReplay p rest next last tail ∧
      PublicObservation.device seen = PublicObservation.device head ++ PublicObservation.device tail := by
  cases replay with
  | cons step continued => exact ⟨_, _, _, step, continued, List.filterMap_append⟩

theorem replay_nil (replay : PublicReplay p (.nil a) start last seen) : PublicObservation.device seen = [] := by
  cases replay; rfl

/-- A call that takes no device adds nothing to what the device shows. -/
theorem replay_quiet {call : PublicCall p a b} {rest : PublicTrace p b c}
    (replay : PublicReplay p (.cons call rest) start last seen)
    (takesNone : ∀ events, call.DeviceCalls events = (events = [])) :
    ∃ next tail, PublicReplay p rest next last tail ∧
      PublicObservation.device seen = PublicObservation.device tail := by
  obtain ⟨next, _, tail, valid, continued, shown⟩ := replay_cons replay
  exact ⟨next, tail, continued, shown.trans (congrArg (· ++ _) ((takesNone _).mp valid.device))⟩

#print axioms loopback_frame_shown
#print axioms replay_quiet

end StackGlue.Poll
