import StackProofs.Top.Accept.NoPermit
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.SizesHeld
import StackProofs.Top.Glue.PollUdpRefitsRead

/-! # The queues of UDP places change only as the statement says

`tellsQueues` proves `TellsQueues` for every public call. An open tells of the place it opened. A poll takes queues
only from places it leaves without any, and each socket of the program has some.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {g' : Program} {r' : Records}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {call : PublicCall p before after}

/-- A refit that a log shows is a question and its answer in that log. -/
theorem mem_refitsIn {refit : Refit} : ∀ {log : List UdpEv}, refit ∈ refitsIn log →
    (∃ size, size.octets = refit.octets ∧ .above (.call (.inl (.inr (.refit refit.slot size)))) ∈ log) ∧ .up (.answer (.inl (.inr (.refitted refit.done)))) ∈ log
  | [] => nofun
  | _ :: _ => fun here => by
    unfold refitsIn at here
    split at here
    · next is =>
      cases is
      rcases List.mem_cons.mp here with rfl | here
      · exact ⟨⟨_, rfl, .head _⟩, .tail _ (.head _)⟩
      · exact (mem_refitsIn here).imp (fun ⟨size, is, there⟩ => ⟨size, is, .tail _ <| .tail _ there⟩) (.tail _ <| .tail _ ·)
    · next is => cases is; exact (mem_refitsIn here).imp (fun ⟨size, is, there⟩ => ⟨size, is, .tail _ there⟩) (.tail _)
    · cases here

/-- The refits of UDP's run are the ones its log asks for. -/
private theorem refitted {state : p.State} (reached : PublicReached p state m) : UdpRefitted m.udp.ordinary m.udp.log.model :=
  let ⟨_, _, state, _⟩ := reached.udp.aligned
  .of_kept state.kept.toKept

theorem tellsQueues (saw : call.Saw m next seen) (follows : m.Follows seen next) (reached : PublicReached p before m)
    (then_ : PublicReached p after next) (program : ProgramOf o s after g' r')
    (held : SizesHeld s g' after) (records : RecordsOf n next r') (holds : StackAcceptJoin.HoldsSettings s next) :
    TellsQueues s (refitsIn (PublicObservation.udps seen).model) g' (shownBy call) := by
  intro refit here
  obtain ⟨⟨size, sizes, asks⟩, answered⟩ := mem_refitsIn here
  have asked := udpAsked_of_saw saw
  have done : refit.done = true := asked _ answered
  have open_ {gives : p.udp.AT_OPEN = ok true} : s.udpAtOpen = true := Library.ok_inj (held.atOpen.symm.trans gives)
  rcases asked _ asks with ⟨gives, ⟨none_, bare⟩ | ⟨h, ⟨buffers, is, sized⟩, at_⟩⟩ | ⟨polls, gives, none_⟩
  · refine ⟨open_ (gives := gives), .inl ⟨sizes ▸ none_, done, fun h mine at_ => ?_⟩⟩
    obtain ⟨e, nonzero, ⟨entries, read, there⟩, tag⟩ := (program.udps h).mp mine
    exact bare entries read e (at_ ▸ there) (program.udp h e ⟨nonzero, ⟨entries, read, there⟩, tag⟩).named
  · exact ⟨open_ (gives := gives), .inr ⟨buffers, _, is, sizes ▸ sized, fun _ => ⟨h, rfl, at_⟩⟩⟩
  · refine ⟨open_ (gives := gives), .inl ⟨sizes ▸ none_, done, fun h mine at_ => ?_⟩⟩
    have after_ := held.inForce then_ records holds program mine
    rw [UdpSizesInForce, records.udpRun, follows.udpRun, at_] at after_
    have refits := (refitted reached).since (follows.udpRun ▸ PublicUdpLog.model_append _ _ ▸ follows.udpLog ▸ refitted then_)
    refine (held.udpRoom h mine).2.ne' (refits.none_left (fun item inside slot octets is => ?_)
      (fun item inside is => ?_) asks rfl after_)
    · have told := asked item inside
      unfold refitAsked at is
      split at is <;> cases is
      rcases told with ⟨-, ⟨none_, -⟩ | ⟨_, ⟨_, is, -⟩, -⟩⟩ | ⟨-, -, none_⟩
      · exact none_
      · cases call <;> first | (cases polls; done) | cases is
      · exact none_
    · have told := asked item inside
      unfold refitAnswered at is
      split at is <;> cases is
      cases told

end StackAccept
