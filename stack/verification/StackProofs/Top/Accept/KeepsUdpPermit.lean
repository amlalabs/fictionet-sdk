import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.ProgramOfUdpOne
import StackProofs.Top.Accept.UdpCallItems
import StackProofs.Top.Glue.PollNetTraceUdpPermission

/-! # The step law for the permission to send from 0.0.0.0

A permission writes the send queues and the permission of the rows. The entries and the receive queues stay, and the
ledger has the permission of the handle as the records do.

`end_ipv4_bootstrap` is not here: it takes the placed datagram back while the ledger keeps it (#1362).

One of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- A permission, given or refused, leaves TCP, the entries and the receive queues. -/
private theorem permit_kept {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.BootstrapError}
    {now : p.Sockets} (native : UdpPermitCall p.udp before.sockets handle answer now) :
    now.tcp = before.sockets.tcp ∧ now.udp.entries = before.sockets.udp.entries ∧
      UdpQueuesGrown before.sockets now := by
  cases native with
  | invalidHandle | refused => exact ⟨rfl, rfl, .of_same fun _ => rfl⟩
  | again _ _ _ rows _ frame => exact ⟨by rw [frame], by rw [frame], .of_same rows.rows⟩
  | fresh _ _ _ count revoke rows _ frame =>
    refine ⟨by rw [frame], by rw [frame], fun slot row read => ?_⟩
    obtain ⟨next, wrote, same, -⟩ := (udpRowsRechecked_of_fresh p.storage.udpLayer count revoke rows).1.row slot row read
    exact ⟨next, wrote, by rw [same]; exact .refl _⟩

theorem keepsProgram_permitBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.udp.BootstrapError) (now : p.Sockets)
    (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, now)) :
    KeepsProgram o s (PublicCall.permitBootstrap (p := p) (before := before) handle minted answer now ran) := by
  intro n m next seen g told r step items tcpNow stands saw valid reached ⟨shown, _⟩ read tells placed clock
  have told_ := tells.2.1
  rw [shown.said] at told_
  obtain ⟨tcp, entries, queues⟩ :=
    permit_kept (socketSet_permit_ipv4_bootstrap_call p.storage.udpLayer.rows ran)
  obtain ⟨record, named, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
  cases answer with
  | Err why =>
    cases why with
    | InvalidHandle =>
      obtain rfl := named
      obtain rfl := no_items read rfl
      exact stands.keeps_udp_told_nothing saw shown rfl tells clock tcp (fun _ => rfl) told_.2.2.1 entries queues
        (by simp)
    | Refused _ =>
      obtain ⟨_, _, rfl⟩ := named
      obtain rfl := items_of_ran read
      exact stands.keeps_udp_told_nothing saw shown rfl tells clock tcp (fun _ => rfl) told_.2.2.1 entries queues
        fun _ => ⟨boundAt_append_call .., permittedAt_append_call ..⟩
  | Ok _ =>
    obtain ⟨slot, _, selected, _, rfl⟩ := named
    obtain rfl := items_of_ran read
    obtain ⟨-, -, held, bound, rfl⟩ := told_
    obtain ⟨place, -⟩ := udp_selected selected
    have table := stands.program.udpTable.same_entries entries queues
    have old := table.at_ handle
    refine stands.keeps_udp saw shown rfl tells clock tcp (fun _ => rfl) { Program.SameTcp.refl g with }
      (table.at_handle held (fun h ne => by constructor <;> simp [put, ne]) rfl table.udpOnce (fun j ne => ?_)
        (by simp [Records.and])
        { old with
          socket := fun e named => { old.socket e named with }
          bound := fun held j at_ => (boundAt_append_call ..).trans (old.bound held j at_)
          unbound := fun free => by simp [show g.port handle = none from free] at bound
          permitted := fun _ j at_ => ?_
          drafted := old.drafted.trans (by simp [Records.and]) })
    · exact ⟨boundAt_append_call .., (permittedAt_append_call ..).trans (ite_eq_right fun is : slot = j => ne (is ▸ place))⟩
    · have is : slot = j := UScalar.eq_of_val_eq (place.trans at_.symm)
      refine (ite_eq_left rfl).trans (Eq.symm ?_)
      refine (permittedAt_append_call ..).trans ?_
      exact ite_eq_left is

#print axioms keepsProgram_permitBootstrap

end StackAccept
