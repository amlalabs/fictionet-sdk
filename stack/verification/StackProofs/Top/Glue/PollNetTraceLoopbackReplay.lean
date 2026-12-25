import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollBareIpLoopbackDevice

/-! # Bare-IP loopback device traces and replay helpers

Shared lemmas for bare-IP loopback transmit/receive traces and public call replays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- Frames transmitted to the bare-IP loopback appear behind what was already queued. -/
theorem loopback_sent {now : time.Instant} {dev done : BareIpLoopbackState}
    {frames : List (GrantFrameOp BareIpLoopbackState)} (trace : TxGrantTrace bareIpLoopbackDevice now dev frames done) :
    done.queue = dev.queue ++ frames.map GrantFrameOp.emitted := by
  induction trace with
  | nil => simp
  | denied transmit _ _ ih =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj transmit)
    rw [ih]
  | @sent dev _ _ len buf emitted _ back _ transmit _ emittedLen writeback send _ ih =>
    have exact_ := bareIpLoopbackStorage.exactSlice dev now len buf back transmit
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj transmit)
    cases Library.ok_inj send
    have same_ : emitted.length = buf.length := by
      rw [exact_, grantUsedPrefix_length]; exact congrArg UScalar.val emittedLen
    rw [ih, writeback, grantWriteback_eq_self same_]
    simp

/-- Receiving from the bare-IP loopback drains its whole queue in order. -/
theorem loopback_read {now : time.Instant} {dev done : BareIpLoopbackState} {frames : List (Slice U8)}
    (trace : RxDeviceTrace bareIpLoopbackDevice now dev frames done) : frames = dev.queue ∧ done.queue = [] := by
  induction trace with
  | @none _ _ recvNone =>
    obtain ⟨empty, rfl⟩ := Prod.mk.inj (Library.ok_inj recvNone)
    exact ⟨(List.head?_eq_none_iff.mp empty).symm, List.head?_eq_none_iff.mp empty⟩
  | @frame _ _ _ _ _ _ recvSome rel _ ih =>
    obtain ⟨head, rfl⟩ := Prod.mk.inj (Library.ok_inj recvSome)
    cases Library.ok_inj rel
    obtain ⟨tail, queued⟩ := List.head?_eq_some_iff.mp head
    exact ⟨by rw [ih.1, queued]; rfl, ih.2⟩

/-- Splitting one step off the front of a public replay. -/
theorem PublicReplay.cons_inv {p : PublicProfile} {a b c : p.State} {call : PublicCall p a b}
    {rest : PublicTrace p b c} {start last : PublicModel p} {seen : List (PublicObservation p)}
    (replay : PublicReplay p (.cons call rest) start last seen) :
    ∃ next head tail, call.Valid p start next head ∧ PublicReplay p rest next last tail ∧ seen = head ++ tail := by
  cases replay with
  | cons step continued => exact ⟨_, _, _, step, continued, rfl⟩

/-- An empty trace produces no observations. -/
theorem PublicReplay.nil_inv {p : PublicProfile} {a : p.State} {start last : PublicModel p}
    {seen : List (PublicObservation p)} (replay : PublicReplay p (.nil a) start last seen) : seen = [] := by
  cases replay; rfl

/-- Device events distribute over concatenated observation lists. -/
theorem PublicObservation.device_append {p : PublicProfile} (a b : List (PublicObservation p)) :
    PublicObservation.device (a ++ b) = PublicObservation.device a ++ PublicObservation.device b :=
  List.filterMap_append

/-- A call that takes no device shows none. -/
theorem PublicCall.Valid.quiet_device {p : PublicProfile} {a b : p.State} {call : PublicCall p a b}
    {start last : PublicModel p} {seen : List (PublicObservation p)} (valid : call.Valid p start last seen)
    (takesNone : ∀ events, call.DeviceCalls events = (events = [])) :
    PublicObservation.device seen = [] := (takesNone _).mp valid.device

end StackGlue.Poll
