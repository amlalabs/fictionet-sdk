import StackProofs.Top.Glue.PollNetTraceUdpPermission
import StackProofs.Top.Glue.PollNetTraceSocketSteps

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `permitBootstrap` moves a reached state to a reached state. It shows no step of Link, none of
IP, and of UDP none that copies the configuration. -/
theorem PublicCall.permitBootstrap_socket_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.udp.BootstrapError} {next : p.Sockets}
      (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.permitBootstrap (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withSockets next)).SocketSteps model := by
  have storage := p.storage.udpLayer
  have call := socketSet_permit_ipv4_bootstrap_call storage.rows ran
  let out : Slice U8 := Array.to_slice (Array.repeat 0#usize 0#u8)
  obtain ⟨⟨⟨_, q₀, tagged₀, st₀⟩, _, _, _⟩, _⟩ := reached.udp
  have views : ∀ i row, (udpRowsOf p.udp).row before.sockets.udp.udp.rows i = ok (some row) →
      ∃ es met pay, UdpTxView p.udp.fictionet_layer_udpmemoryMemoryInst row.tx es met pay := by
    intro i row read
    have inside : i.val < model.base.udpRows.val := by
      by_contra past
      cases Library.ok_inj (read.symm.trans (storage.rows.2.2.1 _ _ i st₀.body.count (Nat.le_of_not_lt past)))
    obtain ⟨es, met, pay, tx⟩ := (st₀.body.fifo i row inside read).tx
    exact ⟨es, met, pay, tx.view⟩
  obtain ⟨table, rooms, facade, slots⟩ := call.facade storage reached.udp.carrier.table views reached.udp.rooms
  rcases st₀.permit storage call out with ⟨_, rfl⟩ | ⟨slot, named, ⟨why, _, rfl, same_, _⟩ | ⟨row, _, rfl, may, _⟩⟩
  · exact .quiet rfl reached
  · -- Refused: the model's host answers so, and nothing is written.
    subst same_
    obtain ⟨host, _, passes, _⟩ := udpPermissionItems_host slot out .Refused
    obtain ⟨after, valid, there⟩ := reached.udpRanShown (next := before.sockets.udp) host table rooms ⟨rfl, rfl⟩
      (fun q tagged st => by
        rcases st.permit storage call out with ⟨no, _⟩ | ⟨slot', named', ⟨_, q', _, _, next⟩ | ⟨_, _, no, _⟩⟩
        · cases no
        · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named.symm.trans named'))
          exact ⟨q', next⟩
        · cases no) passes
    exact .ofUdpRan (valid _ rfl rfl) (.pull _) there
  · obtain ⟨gen, shape⟩ := call.generation
    obtain ⟨host, _, passes, _⟩ := udpPermissionItems_host slot out .Permitted
    let g : PublicSourceEntry → PublicSourceEntry :=
      match row.bootstrap with | .Acquiring => id | .Off => .permittedOn row.port
    have keeps : ∀ e, (g e).occ = e.occ ∧ (g e).pos = e.pos := by
      intro e
      have moved := publicSource_permittedOn_rewrite row.port
      cases flag : row.bootstrap <;> simp only [g, flag]
      · exact ⟨moved.occ e, moved.pos e⟩
      · exact ⟨rfl, rfl⟩
    obtain ⟨after, valid, there⟩ := reached.udpRewrittenShown (next := next.udp) host g keeps table rooms slots
      (fun q tagged st => by
        rcases st.permit storage call out with ⟨no, _⟩ | ⟨slot', named', ⟨_, _, no, _⟩ | ⟨row', q', _, may', next⟩⟩
        · cases no
        · cases no
        · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named.symm.trans named'))
          obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans may'.read))
          exact ⟨q', next⟩) passes
    refine .ofUdpRan (valid _ rfl rfl) (.pull _) ?_
    rw [shape]
    exact there.withAuxGen gen

#print axioms PublicCall.permitBootstrap_socket_steps

end StackGlue.Poll
