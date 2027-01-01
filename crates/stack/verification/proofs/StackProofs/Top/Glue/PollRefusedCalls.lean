import StackProofs.Top.Glue.PollPublicPollJoinDeviceOrderRecord

/-! # Whether the device was found without room

`PublicDeviceCall.NoneRefused calls` says no call of the list is `.noRoom`. In the list of
the recording device a refused ask is an ask with no send right after it, so whatever calls
are read from one list of entries, they agree on this. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {D : Type} {driver : device.Device D}

/-- No call among these found the device without room. -/
def PublicDeviceCall.NoneRefused (calls : List (PublicDeviceCall D)) : Prop :=
  ∀ now len, PublicDeviceCall.noRoom now len ∉ calls

/-- Whether an ask in the list was refused: an ask with no send right after it. -/
def PublicDeviceEntry.anyRefused : List (PublicDeviceEntry D) → Bool
  | .asked _ _ _ _ _ _ :: .sent _ _ :: rest => anyRefused rest
  | .asked _ _ _ _ _ _ :: _ => true
  | _ :: rest => anyRefused rest
  | [] => false

theorem PublicDeviceCall.NoneRefused.nil : PublicDeviceCall.NoneRefused ([] : List (PublicDeviceCall D)) :=
  fun _ _ here => (nomatch here)

theorem PublicDeviceCall.noneRefused_append {one two : List (PublicDeviceCall D)} :
    PublicDeviceCall.NoneRefused (one ++ two) ↔
      PublicDeviceCall.NoneRefused one ∧ PublicDeviceCall.NoneRefused two :=
  ⟨fun none_ => ⟨fun now len here => none_ now len (List.mem_append_left _ here),
      fun now len here => none_ now len (List.mem_append_right _ here)⟩,
    fun both now len here => (List.mem_append.mp here).elim (both.1 now len) (both.2 now len)⟩

theorem PublicDeviceCall.noneRefused_cons {call : PublicDeviceCall D} {calls : List (PublicDeviceCall D)}
    (other : ∀ now len, call ≠ .noRoom now len) :
    PublicDeviceCall.NoneRefused (call :: calls) ↔ PublicDeviceCall.NoneRefused calls :=
  ⟨fun none_ now len here => none_ now len (List.mem_cons_of_mem _ here),
    fun none_ now len here => (List.mem_cons.mp here).elim (fun same => other now len same.symm) (none_ now len)⟩

/-- No native call starts with a send. -/
theorem PublicDeviceOrder.not_sent {dev out a b : D} {entries : List (PublicDeviceEntry D)}
    {calls : List (PublicDeviceCall D)} (order : PublicDeviceOrder driver dev (.sent a b :: entries) calls out) :
    False := by
  cases order

/-- Whatever calls are read from the entries, one of them is `.noRoom` exactly when an ask
has no send after it. -/
theorem PublicDeviceOrder.noneRefused_iff {dev out : D} {entries : List (PublicDeviceEntry D)}
    {calls : List (PublicDeviceCall D)} (order : PublicDeviceOrder driver dev entries calls out) :
    PublicDeviceCall.NoneRefused calls ↔ PublicDeviceEntry.anyRefused entries = false := by
  induction order with
  | done => exact ⟨fun _ => rfl, fun _ => .nil⟩
  | nothing _ _ ih =>
    exact (PublicDeviceCall.noneRefused_cons (call := .nothing _) fun _ _ h => (nomatch h)).trans ih
  | received _ _ _ ih =>
    exact (PublicDeviceCall.noneRefused_cons (call := .received _ _ _) fun _ _ h => (nomatch h)).trans ih
  | @noRoom _ _ _ _ _ _ entries _ _ _ rest _ =>
    have refused (now : fictionet_core.Time) (before : D) (len : Usize) (answer back : Option (Slice U8)) (after : D) :
        PublicDeviceEntry.anyRefused (.asked now before len answer back after :: entries) = true := by
      cases entries with
      | nil => rfl
      | cons entry _ =>
        cases entry with
        | sent => exact rest.not_sent.elim
        | _ => rfl
    exact ⟨fun none_ => (none_ _ _ (List.mem_cons_self ..)).elim,
      fun no => (nomatch (refused _ _ _ _ _ _).symm.trans no)⟩
  | wrote _ _ _ _ _ _ _ ih =>
    exact (PublicDeviceCall.noneRefused_cons (call := .wrote _ _) fun _ _ h => (nomatch h)).trans ih

/-- Two readings of the same entries agree on whether the device was found without room. -/
theorem PublicDeviceOrder.noneRefused_same {dev out dev' out' : D} {entries : List (PublicDeviceEntry D)}
    {calls calls' : List (PublicDeviceCall D)} (one : PublicDeviceOrder driver dev entries calls out)
    (two : PublicDeviceOrder driver dev' entries calls' out') :
    PublicDeviceCall.NoneRefused calls ↔ PublicDeviceCall.NoneRefused calls' :=
  one.noneRefused_iff.trans two.noneRefused_iff.symm

#print axioms PublicDeviceOrder.noneRefused_iff
#print axioms PublicDeviceOrder.noneRefused_same

end StackGlue.Poll
