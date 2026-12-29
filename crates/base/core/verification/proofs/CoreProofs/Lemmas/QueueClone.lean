module

public import CoreProofs.Lemmas.Copies
public import FictionetCore.Groups.queue_Queue_Insts_CoreCloneClone_clone
import Table
import all FictionetCore.Groups.clone_option
import all FictionetCore.Groups.queue_Queue
import all FictionetCore.Groups.queue_Queue_Insts_CoreCloneClone_clone

public section

/-! # Cloning a fixed queue -/

open Aeneas Aeneas.Std Result Machines.Storage fictionet_core
open TableProofs (ok_of_spec)

namespace QueueProofs

variable {T : Type} {N : Usize}

private theorem option_copies {c : core.clone.Clone T} (copy : Copies c)
    (value : Option T) : clone_option c value = ok value := by
  cases value with
  | none => rfl
  | some value => simp [clone_option, copy value]

/-- Cloning the items copies the queue with its slot positions and order. -/
theorem clone_copies {c : core.clone.Clone T} (copy : Copies c) :
    Copies (queue.Queue.Insts.CoreCloneClone N c) := by
  intro q
  change queue.Queue.Insts.CoreCloneClone.clone c q = ok q
  unfold queue.Queue.Insts.CoreCloneClone.clone
  have hs := core.array.from_fn.spec_stateless_getElem! N
    (queue.CloneQueue.clone.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption N c) q
    (fun i (v : Option T) => v = q.slots[i]!) (fun i hi => by
      have inside : i.val < q.slots.val.length := by simpa using hi
      obtain ⟨_, hread, rfl⟩ := ok_of_spec (Array.index_usize_spec q.slots i (by simpa using hi))
      simp [queue.CloneQueue.clone.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOption.call_mut,
        hread, option_copies copy, Array.getElem!_Nat_eq, List.getElem?_eq_getElem inside])
  obtain ⟨slots, hslots, same⟩ := ok_of_spec hs
  have eq : slots = q.slots := by
    apply Std.Array.ext
    apply List.ext_getElem
    · simp
    · intro i hi hq
      simpa [Array.getElem!_Nat_eq, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hq] using
        same i (by simpa using hi)
  simp [hslots, eq]

end QueueProofs
