import StackProofs.Top.Glue.SocketDispatch
import StackProofs.Top.Glue.SocketUdpNotes

/-! # What UDP's table does with what is handed to the sockets -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_stack

set_option autoImplicit false

namespace StackGlue

variable {TM UM TE UE B G C O U P D A : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P D A}

/-- What is handed to the sockets leaves UDP's table, or UDP takes it and a report is noted in the table's entries. -/
theorem socket_arrive_udp_ran {s after : sockets.SocketSet TM UM TE B G C O UE U P D A} {now : U64}
    {record : Up (Datagram (Slice U8)) (Errored (Slice U8))} {refusal}
    (run : sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp s now record = ok (refusal, after)) :
    after.udp = s.udp ∨ after.udp.count = s.udp.count ∧ ∃ answer,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
        udp.fictionet_layer_udpmemoryMemoryInst s.udp.udp now record = ok (answer, after.udp.udp) := by
  have cold (run : sockets.upper.SocketSet.arrive_udp_cold tcp udp s now record = ok (refusal, after)) :
      after.udp.count = s.udp.count ∧ ∃ answer,
        fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple.arrive
          udp.fictionet_layer_udpmemoryMemoryInst s.udp.udp now record = ok (answer, after.udp.udp) := by
    unfold sockets.upper.SocketSet.arrive_udp_cold at run
    obtain ⟨⟨answer, _⟩, took, run⟩ := Library.bind_ok_inv run
    cases answer with
    | Done | Held | Refused => cases (Library.ok_pair_inj run).2; exact ⟨rfl, _, took⟩
    | Up report =>
      cases report <;> try (cases (Library.ok_pair_inj run).2; exact ⟨rfl, _, took⟩)
      obtain ⟨_, noted, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).2
      dsimp only
      rw [note_error_fields noted]
      exact ⟨rfl, _, took⟩
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨answer, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases answer <;> (cases (Library.ok_pair_inj run).2; exact .inl rfl)
  · split at run
    · cases record with
      | ProbeDue => exact .inr (cold run)
      | Upward up =>
        cases up with
        | Error => exact .inr (cold run)
        | Transport _ d =>
          unfold sockets.upper.SocketSet.arrive_udp at run
          obtain ⟨⟨specific, acquiring⟩, chose, run⟩ := Library.bind_ok_inv run
          obtain rfl : d.specific = specific := by
            split at chose <;> (obtain ⟨rfl, -⟩ := Library.ok_pair_inj chose; first | rfl | assumption)
          cases acquiring with
          | true => exact .inr (cold run)
          | false =>
            obtain ⟨⟨answer, _⟩, took, run⟩ := Library.bind_ok_inv run
            cases answer <;> (cases (Library.ok_pair_inj run).2; exact .inr ⟨rfl, _, took⟩)
    · cases (Library.ok_pair_inj run).2; exact .inl rfl

#print axioms socket_arrive_udp_ran

end StackGlue
