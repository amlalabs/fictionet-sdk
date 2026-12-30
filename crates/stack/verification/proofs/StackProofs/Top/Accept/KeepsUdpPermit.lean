import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.ProgramOfUdpOne
import StackProofs.Top.Accept.UdpCallItems
import StackProofs.Top.Accept.UdpSocketThere
import StackProofs.Top.Glue.PollNetTraceUdpPermission

/-! # The step law for the permission to send from 0.0.0.0, and for its end

A permission writes the send queues and the permission of the rows, and its end the permission of one row. The
entries and the receive queues stay, and the ledger has the permission of the handle as the records do.

Two of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings}

/-- A permission, given or refused, leaves TCP and the receive queues. -/
private theorem permit_kept {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.BootstrapError}
    {now : p.Sockets} (native : UdpPermitCall p.udp before.sockets handle answer now) :
    now.tcp = before.sockets.tcp ∧ UdpQueuesGrown before.sockets now := by
  cases native with
  | invalidHandle | refused => exact ⟨rfl, .of_same fun _ => rfl⟩
  | again _ _ _ rows _ frame => exact ⟨by rw [frame], .of_same rows.rows⟩
  | fresh _ _ _ count revoke rows _ frame =>
    refine ⟨by rw [frame], fun slot row read => ?_⟩
    obtain ⟨next, wrote, same, -⟩ :=
      (udpRowsRechecked_of_fresh p.storage.udpLayer count revoke rows).1.row slot row read
    exact ⟨next, wrote, by rw [same]; exact .refl _⟩

/-- The table after a permission is given to a socket or ended: the last answer on record is of its slot. -/
private theorem UdpTableOf.permission {set : p.Sockets} {g : Program} {r r' : Records}
    {handle : sockets.UdpHandle} {slot : Usize} {on : Bool} (table : UdpTableOf set g r) (held : handle ∈ g.udps)
    (place : slot.val = handle.row.val) (bound : on = true → (g.port handle).isSome)
    (records : ∀ j, boundAt j (udpCalls (ordinaryIn r'.udpLog)) = boundAt j (udpCalls (ordinaryIn r.udpLog)) ∧
      permittedAt j (ordinaryIn r'.udpLog) false = if slot = j then on else permittedAt j (ordinaryIn r.udpLog) false)
    (ended : r.ended.length ≤ r'.ended.length) (stale : List Nat) :
    UdpTableOf set { g with permitted := put g.permitted handle on, stale } r' :=
  have old := table.at_ handle
  table.at_handle held (fun h ne => by constructor <;> simp [put, ne]) rfl table.udpOnce
    (fun j ne => ⟨(records j).1, (records j).2.trans (ite_eq_right fun is : slot = j => ne (is ▸ place))⟩) ended
    { old with
      socket := fun e named => { old.socket e named with }
      bound := fun held j at_ => (records j).1.trans (old.bound held j at_)
      unbound := fun free => ⟨(old.unbound free).1, by cases on <;> simp_all [put]⟩
      permitted := fun _ j at_ =>
        (ite_eq_left rfl).trans ((records j).2.trans (ite_eq_left (UScalar.eq_of_val_eq (place.trans at_.symm)))).symm
      drafted := old.drafted.trans ended }

theorem keepsProgram_permitBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.udp.BootstrapError) (now : p.Sockets)
    (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, now)) :
    KeepsProgram o s (PublicCall.permitBootstrap (p := p) (before := before) handle minted answer now ran) := by
  intro n m next seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  have told_ := tells.2.1
  rw [shown.said] at told_
  have native := socketSet_permit_ipv4_bootstrap_call p.storage.udpLayer.rows ran
  have entries := native.entries
  obtain ⟨tcp, queues⟩ := permit_kept native
  obtain ⟨record, named, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
  cases answer with
  | Err why =>
    cases why with
    | InvalidHandle =>
      obtain rfl := named
      obtain rfl := no_items read rfl
      exact stands.keeps_udp_told_nothing saw shown rfl tells clock tcp (fun _ _ => rfl) told_.2.2.1 entries queues
        (by simp)
    | Refused _ =>
      obtain ⟨_, _, rfl⟩ := named
      obtain rfl := items_of_ran read
      exact stands.keeps_udp_told_nothing saw shown rfl tells clock tcp (fun _ _ => rfl) told_.2.2.1 entries queues
        fun _ => ⟨boundAt_append_call .., permittedAt_append_call ..⟩
  | Ok _ =>
    obtain ⟨slot, _, selected, _, rfl⟩ := named
    obtain rfl := items_of_ran read
    obtain ⟨-, -, held, bound, rfl⟩ := told_
    obtain ⟨place, -⟩ := udp_selected selected
    exact stands.keeps_udp saw shown rfl tells clock tcp (fun _ _ => rfl) { Program.SameTcp.refl g with }
      ((stands.program.udpTable.same_entries entries queues).permission held place (fun _ => (bound rfl).1)
        (fun _ => ⟨boundAt_append_call .., permittedAt_append_call ..⟩) (by simp [Records.and]) _)

theorem keepsProgram_endBootstrap (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (now : p.Sockets)
    (ran : sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, now)) :
    KeepsProgram o s (PublicCall.endBootstrap (p := p) (before := before) handle minted answer now ran) := by
  intro n m next seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  have told_ := tells.2.1
  rw [shown.said] at told_
  obtain ⟨record, named, rfl⟩ := (saw.udp_record rfl rfl).resolve_right id
  cases socketSet_end_ipv4_bootstrap_call p.storage.udpLayer.rows p.storage.udpEntries ran with
  | invalidHandle refused =>
    obtain ⟨-, rfl⟩ | ⟨_, selected, -⟩ := named
    · obtain rfl := no_items read rfl
      exact stands.keeps_udp_told_nothing saw shown rfl tells clock rfl (fun _ _ => rfl) told_.2.2.1 rfl
        (.of_same fun _ => rfl) (by simp)
    · cases Library.ok_inj (refused.symm.trans selected)
  | noRow selected missing => exact (udp_row_there stands.reached stands.holds selected.selected missing).elim
  | ended selected rows frame =>
    obtain ⟨refused, -⟩ | ⟨slot, named, ⟨missing, -⟩ | ⟨_, -, rfl⟩⟩ := named
    · cases Library.ok_inj (refused.symm.trans selected.selected)
    · exact (udp_row_there stands.reached stands.holds named missing).elim
    obtain rfl := items_of_ran read
    obtain ⟨-, -, held, -, rfl⟩ := told_
    exact stands.keeps_udp saw shown rfl tells clock (by rw [frame]) (fun _ _ => rfl) { Program.SameTcp.refl g with }
      ((stands.program.udpTable.same_entries (by rw [frame]) (.of_row rows.read rows.wrote rfl rows.other)).permission
        (on := false) held (udp_selected named).1 nofun (fun _ => ⟨boundAt_append_call .., permittedAt_append_call ..⟩)
        (by simp [Records.and]) _)

#print axioms keepsProgram_permitBootstrap
#print axioms keepsProgram_endBootstrap

end StackAccept
