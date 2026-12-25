import StackProofs.Top.Glue.PollNetTraceUdpSaw

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

/-- `endBootstrap` moves a reached state to a reached state. -/
theorem PublicCall.endBootstrap_steps {p : PublicProfile} {before : p.State} {model : PublicModel p}
    (reached : PublicReached p before model)
    {handle : sockets.UdpHandle} {minted : handle.tag ≠ 0#u64} {answer : core.result.Result Unit
      sockets.InvalidHandle} {next : p.Sockets}
      (ran : sockets.SocketSet.end_ipv4_bootstrap p.tcp p.udp before.sockets handle = ok (answer, next)) :
    (PublicCall.endBootstrap (p := p) (before := before) handle minted answer next ran : PublicCall p before
    (before.withSockets next)).StepsSaw model := by
  have call := socketSet_end_ipv4_bootstrap_call p.storage.udpLayer.rows p.storage.udpEntries ran
  have table := call.occupied reached.udp.carrier.table minted
  have rooms := call.rooms_made reached.udp.rooms
  have same_ : next = { before.sockets with udp := next.udp } := by
    cases call with
    | invalidHandle => rfl
    | noRow _ _ _ frame | ended _ _ _ frame => rw [frame]
  cases call with
  | invalidHandle refused => exact .udpStays rfl reached (Or.inl ⟨refused, rfl⟩)
  | noRow selected missing _ frame =>
    have rows : next.udp.udp = before.sockets.udp.udp := by rw [frame]
    obtain ⟨valid, there⟩ := reached.udpRanExact (next := next.udp) (run := []) (items := [])
      (fun _ here => nomatch here) table rooms (by rw [frame]; exact ⟨rfl, rfl, rfl⟩)
      (fun q _ st => ⟨q, by simpa [rows] using st⟩)
    refine ⟨_, _, .udp _ model (.ran [] []) (Or.inr ⟨_, selected.selected, Or.inl ⟨missing, rfl⟩⟩),
      valid _ rfl rfl, ?_⟩
    rw [same_]; exact there
  | @ended _ slot _ row selected rows _ frame =>
    obtain ⟨_, host, _, passes⟩ := udpPermissionItems_host slot udpNoOctets .Ended
    obtain ⟨valid, there⟩ := reached.udpRanExact (next := next.udp) host table rooms
      (by rw [frame]; exact ⟨rfl, rfl, rfl⟩) (fun _ _ st => st.end_permission (slot := slot) p.storage.udpLayer rows.count
        rows.read rows.wrote rows.other (by rw [frame]) udpNoOctets) passes
    refine ⟨_, _, .udp _ model (.ran (udpEndRun model.udp.log.model slot) (udpEndItems slot udpNoOctets))
      (Or.inr ⟨slot, selected.selected, Or.inr ⟨row, rows.read, rfl⟩⟩), valid _ rfl rfl, ?_⟩
    rw [same_]; exact there

#print axioms PublicCall.endBootstrap_steps

end StackGlue.Poll
