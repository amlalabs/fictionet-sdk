import StackProofs.Top.Glue.PollNativeIpAdmissionStages

/-! A ring holds one list of messages. So the message that a step of the owed book adds is the
one that its writer appended. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerQueue
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- One ring in one memory holds one list of messages. -/
theorem Owes.unique {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {first second : List StackBoundary.Frame} (one : Owes mem ring first) (two : Owes mem ring second) :
    first = second := by
  obtain ⟨ms, bs, held⟩ := one.slices
  obtain ⟨ms', bs', held'⟩ := two.slices
  cases Library.ok_inj (held.queue_ref.symm.trans held'.queue_ref)
  cases Library.ok_inj (held.bytes_ref.symm.trans held'.bytes_ref)
  refine List.ext_getElem (one.frames_len.trans two.frames_len.symm) fun i left right => ?_
  obtain ⟨_, found, _, is⟩ := held.slots i left
  obtain ⟨_, found', _, is'⟩ := held'.slots i right
  cases Option.some.inj (found.symm.trans found')
  exact is.trans is'.symm

variable {R MB : Usize} {host after : StackDifftest.StackHost R MB}

/-- The literal run of a writer fixes what it appended: two accounts of the same run, each with
the ring before and after, name the same message. -/
theorem IpOwedWriting.Ran.appends_one {writing : IpOwedWriting R MB} {after' : StackDifftest.StackHost R MB}
    (ran : writing.Ran host after) (again : writing.Ran host after') {owed owed' : List StackBoundary.Frame}
    {frame frame' : StackBoundary.Frame} (held : Owes (ipMem R MB) host.icmp owed)
    (held' : Owes (ipMem R MB) host.icmp owed') (appended : Owes (ipMem R MB) after.icmp (owed ++ [frame]))
    (appended' : Owes (ipMem R MB) after'.icmp (owed' ++ [frame'])) : after = after' ∧ frame = frame' := by
  have same : after = after' := by
    cases writing with
    | echo6 | igmpReport | igmpLeave | mldReport =>
      obtain ⟨_, ran⟩ := ran
      obtain ⟨_, again⟩ := again
      exact (Library.ok_pair_inj (ran.symm.trans again)).2
    | _ => exact Library.ok_inj (ran.symm.trans again)
  subst same
  cases Owes.unique held held'
  exact ⟨rfl, List.singleton_inj.mp (List.append_cancel_left (Owes.unique appended appended'))⟩

#print axioms Owes.unique
#print axioms IpOwedWriting.Ran.appends_one

end StackGlue.Poll
