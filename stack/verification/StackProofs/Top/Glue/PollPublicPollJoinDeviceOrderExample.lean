import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderStep

/-! # A refusal that leaves the device as it was

`fullDevice` never has room, and has no state at all. Two ends of it are always equal, so
a trace between them says nothing of the attempts. The list of the native step does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

private def fullDevice : device.Device Unit where
  capabilities _ := ok ⟨.Ip, 1500#usize, false⟩
  receive _ _ := ok (none, ())
  release _ := ok ()
  transmit _ _ _ := ok (none, fun _ => ())
  send _ := ok ()

/-- Between the same two ends there is a trace with no attempt, and one with an attempt. -/
example (now : time.Instant) (len : Usize) :
    TxGrantTrace fullDevice now () [] () ∧
      TxGrantTrace fullDevice now () [] () ∧
      PublicDeviceOrder fullDevice () [] [] () ∧
      PublicDeviceOrder fullDevice () [.asked now () len none none ()] [.noRoom now len] () :=
  ⟨.nil _, .denied (len := len) (raw := none) (back := fun _ => ()) rfl (.inl rfl) (.nil _), .done _,
    .noRoom (back := fun _ => ()) rfl (.inl rfl) (.done _)⟩

/-- A native step that found no room adds its one attempt, with the length it asked for.
Any other answer of a step on this device adds nothing. -/
example {R MB : Usize} {s s' : Stack R MB} {now : time.Instant} {went : iface.Went}
    (returned : iface.egress.InterfaceOf.lower_step fullDevice s now () = ok (went, s', ())) :
    (went = .Full ∧ ∃ len, ∀ l, iface.egress.InterfaceOf.lower_step (recordingDevice fullDevice) s now ((), l) =
        ok (.Full, s', (), l ++ [.asked now () len none none ()])) ∨
      (went ≠ .Full ∧ ∀ l, iface.egress.InterfaceOf.lower_step (recordingDevice fullDevice) s now ((), l) =
        ok (went, s', (), l)) := by
  obtain ⟨entries, calls, step, all⟩ := lower_step_recorded returned
  cases step with
  | idle none_ =>
    refine .inr ⟨?_, fun l => by simpa only [List.append_nil] using all l⟩
    rcases none_ with rfl | rfl <;> exact fun no => nomatch no
  | @full len raw back transmit _ =>
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj transmit)
    exact .inl ⟨rfl, len, all⟩
  | sent transmit => exact nomatch congrArg Prod.fst (Library.ok_inj transmit)

end StackGlue.Poll
