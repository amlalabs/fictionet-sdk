import RfcFormTcpCalls.OldestTo
import TcpLayer.Top.Join.DebtsNamed

/-! # Where a segment that TCP hands down comes from

`sent_or_queued`: a segment that goes down to IP in a part of the log is one that the host's log of that part has, or a
reply that was queued before it. TCP logs a reply when it queues it, and hands it down later. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message : Type}

/-- The segments that go down to IP, each with the addresses it goes from and to. -/
def segmentsOf (down : List Down) : List (Address × Address × Bytes) :=
  down.filterMap fun
    | .conn source destination (.segment bytes ..) | .reply source destination _ bytes =>
      some (source, destination, bytes)
    | _ => none

/-- The segment of a queued reply, with the addresses it goes from and to. -/
def queuedSegment : QueuedReply → Address × Address × Bytes
  | .reply a _ _ bytes => (a.destination, a.source, bytes)
  | .conn source destination tx _ => (source, destination, tx.bytes)

/-- The replies that TCP owes, in its ring and on its rows. -/
def allOwed (owed : OwedState) : List QueuedReply := owed.replies ++ owed.aborts.map Prod.snd

/-- IP refused the segment, so it did not go. -/
def IsRefused : CallsEv Message → Prop
  | .unsentSeg .. | .pathLimited .. => True
  | _ => False

private theorem one_event {before after : OwedState} {e : CallsEv Message}
    (step : HostCalls.owedStep before e = some after) (s : Address × Address × Bytes) :
    (¬ IsRefused e → s ∈ segmentsOf e.down →
      s ∈ segmentsOf ((toHostLog [e]).flatMap HostEv.down) ∨ s ∈ (allOwed before).map queuedSegment) ∧
    (s ∈ (allOwed after).map queuedSegment →
      s ∈ segmentsOf ((toHostLog [e]).flatMap HostEv.down) ∨ s ∈ (allOwed before).map queuedSegment) := by
  cases e <;> simp only [HostCalls.owedStep] at step <;> (repeat' split at step) <;> cases step <;>
    simp [toHostLog, CallsEv.down, HostEv.down, Tagged.down, Ev.down, allOwed, segmentsOf, IsRefused, *] <;>
    grind [queuedSegment, mem_of_erased, → mem_of_takeOldestTo]

/-- **A segment that goes down in `log`** is in the host's log of it, or was owed before it. -/
theorem sent_or_queued {log : List (CallsEv Message)} {e : CallsEv Message} (whole : ¬ IsRefused e)
    {s : Address × Address × Bytes} (down : s ∈ segmentsOf e.down) : ∀ {before after : OwedState},
    owedFrom before log = some after → e ∈ log →
      s ∈ segmentsOf ((toHostLog log).flatMap HostEv.down) ∨ s ∈ (allOwed before).map queuedSegment := by
  induction log with
  | nil => intro _ _ _ no; cases no
  | cons first rest ih =>
    intro before after run inside
    unfold owedFrom at run
    split at run
    · rename_i mid step
      have both : segmentsOf ((toHostLog (first :: rest)).flatMap HostEv.down) =
          segmentsOf ((toHostLog [first]).flatMap HostEv.down) ++
            segmentsOf ((toHostLog rest).flatMap HostEv.down) := by
        rw [← List.singleton_append, toHostLog_append, List.flatMap_append]; exact List.filterMap_append
      rw [both, List.mem_append]
      rcases List.mem_cons.mp inside with rfl | later
      · exact ((one_event step s).1 whole down).imp_left .inl
      · exact (ih run later).elim (.inl ∘ .inr) fun owed => ((one_event step s).2 owed).imp_left .inl
    · cases run

#print axioms sent_or_queued

end TcpLayerTopJoin
