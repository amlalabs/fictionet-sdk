import StackProofs.Top.Glue.PollNetTraceUdpSaw

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `permitBootstrap` moves a reached state to a reached state. -/
theorem PublicCall.permitBootstrap_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.udp.BootstrapError} {next : p.Sockets}
      (ran : sockets.SocketSet.permit_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.permitBootstrap (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withSockets next)).StepsSaw model := by
  have storage := p.storage.udpLayer
  have call := socketSet_permit_ipv4_bootstrap_call storage.rows ran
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
  rcases st₀.permit storage call udpNoOctets with
    ⟨rfl, rfl⟩ | ⟨slot, named, ⟨why, _, rfl, same_, _⟩ | ⟨row, _, rfl, may, _⟩⟩
  · exact .udpStays rfl reached rfl
  · -- Refused: the model's host answers so, and nothing is written.
    subst same_
    obtain ⟨host, _, passes, _⟩ := udpPermissionItems_host slot udpNoOctets .Refused
    obtain ⟨valid, there⟩ := reached.udpRan (next := before.sockets.udp) host table rooms ⟨rfl, rfl⟩
      (fun q tagged st => by
        rcases st.permit storage call udpNoOctets with ⟨no, _⟩ | ⟨slot', named', ⟨_, q', _, _, next⟩ | ⟨_, _, no, _⟩⟩
        · cases no
        · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named.symm.trans named'))
          exact ⟨q', next⟩
        · cases no) passes
    exact ⟨_, _, .udp _ model (.ran (udpPermitRefusedRun model.udp.log.model slot)
      (udpPermitItems slot .Refused udpNoOctets)) ⟨slot, named, rfl⟩, valid _ rfl rfl, there⟩
  · obtain ⟨gen, shape⟩ := call.generation
    obtain ⟨host, _, passes, _⟩ := udpPermissionItems_host slot udpNoOctets .Permitted
    have keeps : ∀ e, (udpPermitRewrite row e).occ = e.occ ∧ (udpPermitRewrite row e).pos = e.pos := by
      intro e
      have moved := publicSource_permittedOn_rewrite row.port
      cases flag : row.bootstrap <;> simp only [udpPermitRewrite, flag]
      · exact ⟨moved.occ e, moved.pos e⟩
      · exact ⟨rfl, rfl⟩
    have keepsBoot : KeepsBootstraps (udpPermitRewrite row) := by
      cases flag : row.bootstrap <;> simp only [udpPermitRewrite, flag]
      · exact .permittedOn row.port
      · exact fun _ t is_ => ⟨t, is_, rfl, .inl rfl⟩
    obtain ⟨valid, there⟩ := reached.udpRewritten (next := next.udp) host (udpPermitRewrite row) keeps keepsBoot
      table rooms slots
      (fun q tagged st => by
        rcases st.permit storage call udpNoOctets with ⟨no, _⟩ | ⟨slot', named', ⟨_, _, no, _⟩ | ⟨row', q', _, may',
          next⟩⟩
        · cases no
        · cases no
        · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (named.symm.trans named'))
          obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans may'.read))
          exact ⟨q', next⟩) passes
    refine ⟨_, _, .udp _ model (.rewritten (udpPermittedRun model.udp.log.model slot)
      (udpPermitItems slot .Permitted udpNoOctets) (udpPermitRewrite row)) ⟨slot, row, named, may.read, rfl⟩,
      valid _ rfl rfl, ?_⟩
    rw [shape]
    exact there.withAuxGen gen

#print axioms PublicCall.permitBootstrap_steps

end StackGlue.Poll
