import DnsSockets.Datagrams

/-! # A reply that the stack accepted is on UDP's record

The whole-stack statement says of one accepted send that UDP's record gets one datagram, with its data and its addresses (`TellsUdp`). So all
the accepted sends of a program have a datagram each, in their order. -/

open Aeneas Aeneas.Std
open StackAccept (Offsets Settings Step Records Replay acceptedIn)

set_option autoImplicit false

namespace DnsSockets

variable {o : Offsets} {settings : Settings} {steps : List Step} {g : StackAccept.Program} {r : Records}

theorem accepted_on_record (service : Service) (replay : Replay o settings steps g r) :
    ∃ datagrams, datagrams.Sublist (acceptedIn r.udpLog) ∧ List.Forall₂ (fun sent datagram => datagram.to_ = sent.peer ∧ datagram.data = sent.data)
      ((steps.map (·.call)).filterMap (acceptedBy service)) datagrams := by
  induction replay with
  | nil => exact ⟨[], List.nil_sublist _, .nil⟩
  | next before step more told tcpNow hold shown tells does ih =>
    obtain ⟨datagrams, onRecord, are⟩ := ih
    have udp := tells.1.2.1
    suffices last : ∃ datagrams, datagrams.Sublist (acceptedIn more.udpLog) ∧ List.Forall₂
        (fun sent datagram => datagram.to_ = sent.peer ∧ datagram.data = sent.data) (acceptedBy service step.call).toList datagrams by
      obtain ⟨new, inMore, areNew⟩ := last
      refine ⟨datagrams ++ new, ?_, ?_⟩
      · simpa [acceptedIn, Records.and] using onRecord.append inMore
      · rw [List.map_append, List.filterMap_append]
        refine List.rel_append are ?_
        cases is : acceptedBy service step.call <;> simpa [is] using areNew
    cases is : acceptedBy service step.call with
    | none => exact ⟨[], List.nil_sublist _, .nil⟩
    | some sent =>
      unfold acceptedBy at is
      split at is
      · next call =>
        split at is <;> cases is
        rw [call] at udp
        obtain ⟨-, -, datagram, are, queued⟩ := udp
        exact ⟨[datagram], are ▸ List.Sublist.refl _, .cons ⟨queued.dest, queued.data⟩ .nil⟩
      · cases is

end DnsSockets
