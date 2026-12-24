import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.ProgramOfUdpOne
import StackProofs.Top.Accept.UdpCallItems
import StackProofs.Top.Glue.PollPublicUdpBindQueues
import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative

/-! # The step law for the bind of a UDP socket

A bind that is answered yes writes the port and the address of one row, and the ledger has them as the records do. A
refused one leaves the entries and the receive queues.

One of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {m next : PublicModel p}
  {seen : List (PublicObservation p)}

/-- A bind either showed nothing and left the table, or reached the layer. -/
theorem _root_.StackGlue.Poll.PublicCall.Saw.udp_bind {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError} {now : p.UdpTable}
    {ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle endpoint = ok (answer, now)}
    (saw : (PublicCall.bindUdp (p := p) (before := before) handle minted endpoint answer now ran).Saw m next seen) :
    (seen = [] ∧ now = before.sockets.udp ∧ ∃ why, answer = .Err why) ∨
      (PublicCall.bindUdp (p := p) (before := before) handle minted endpoint answer now ran).UdpMadeOf m next seen := by
  have unheard (none_ : ∀ slot row, ¬ UdpBindEnters p.udp before.sockets.udp handle slot row) :
      now = before.sockets.udp ∧ ∃ why, answer = .Err why := by
    cases udpSockets_checked_bind_of_run ran with
    | checked _ _ _ _ lookup read free => exact (none_ _ _ ⟨lookup, read, free⟩).elim
    | _ => exact ⟨rfl, _, rfl⟩
  rcases saw.cases rfl with ⟨free, _⟩ | ⟨_, _, named, _⟩ | ⟨record, ⟨rfl, none_⟩, _, rfl⟩ | set | made
  · cases free
  · exact (named : False).elim
  · exact .inl ⟨rfl, unheard none_⟩
  · exact (set : False).elim
  · exact .inr made

theorem keepsProgram_bindUdp (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (endpoint : sockets.ListenEndpoint) (answer : core.result.Result Unit sockets.udp.BindError) (now : p.UdpTable)
    (ran : sockets.udp_calls.UdpSockets.bind p.udp before.sockets.udp handle endpoint = ok (answer, now)) :
    KeepsProgram o s (PublicCall.bindUdp (p := p) (before := before) handle minted endpoint answer now ran) := by
  intro n m next seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  have told_ := tells.2.1
  rw [shown.said] at told_
  rcases saw.udp_bind with ⟨rfl, rfl, _, rfl⟩ | ⟨slot, row, outcome, table, enters, layer, _, _, _, _, rfl⟩
  · obtain rfl := no_items read rfl
    exact stands.keeps_udp_told_nothing saw shown rfl tells clock rfl (fun _ => rfl) told_.2.2.1 rfl
      (.of_same fun _ => rfl) (by simp)
  have queues := udpBindAt_queues p.storage.udpLayer layer
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj
    (ran.symm.trans (udpSockets_checked_bind_of_layer_run enters.1 enters.2.1 enters.2.2 layer)))
  obtain rfl := items_of_ran read
  cases outcome with
  | Refused why =>
    exact stands.keeps_udp_told_nothing saw shown rfl tells clock rfl (fun _ => rfl) (by cases why <;> exact told_.2.2.1)
      rfl queues fun _ => ⟨boundAt_append_call .., permittedAt_append_call ..⟩
  | Bound port =>
    obtain ⟨-, held, free, _, _, place, calls, -, address, -, rfl⟩ := told_
    cases (calls : [UdpCall.bound _ port slot] = _)
    have table := stands.program.udpTable.same_entries (set' := (before.withUdp _).sockets) rfl queues
    have old := table.at_ handle
    refine stands.keeps_udp saw shown rfl tells clock rfl (fun _ => rfl) { Program.SameTcp.refl g with }
      (table.at_handle held (fun h ne => by constructor <;> simp [put, ne]) rfl table.udpOnce (fun j ne => ?_)
        (by simp [Records.and])
        { old with
          socket := fun e named => { old.socket e named with
            slot := by simp only [put, ↓reduceIte]; rintro _ _ ⟨⟩; exact place }
          bound := fun _ j at_ => ?_
          unbound := by simp [put]
          permitted := fun _ j at_ => ?_
          drafted := old.drafted.trans (by simp [Records.and]) })
    · have ne : slot ≠ j := fun is => ne (is ▸ place)
      exact ⟨(boundAt_append_call ..).trans (if_neg ne), (permittedAt_append_call ..).trans (if_neg ne)⟩
    · have is : slot = j := UScalar.eq_of_val_eq (place.trans at_.symm)
      exact (boundAt_append_call ..).trans ((if_pos is).trans (by simp [put, address]))
    · have is : slot = j := UScalar.eq_of_val_eq (place.trans at_.symm)
      exact (old.unbound free).2.trans ((permittedAt_append_call ..).trans (if_pos is)).symm

#print axioms keepsProgram_bindUdp

end StackAccept
