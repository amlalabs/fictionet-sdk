import StackProofs.Top.Glue.PollNetTraceUdpPermission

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
    (before.withSockets next)).Steps model := by
  have call := socketSet_end_ipv4_bootstrap_call p.storage.udpLayer.rows p.storage.udpEntries ran
  have table := call.occupied reached.udp.carrier.table minted
  have rooms := call.rooms_made reached.udp.rooms
  have same_ : next = { before.sockets with udp := next.udp } := by
    cases call with
    | invalidHandle => rfl
    | noRow _ _ _ frame | ended _ _ _ frame => rw [frame]
  cases call with
  | invalidHandle => exact .quiet rfl reached
  | noRow _ _ _ frame =>
    have there : PublicReached p (before.withSockets next) model := by
      rw [same_]; exact reached.udpFacade (next := next.udp) (by rw [frame]) table rooms
    exact .quiet rfl there
  | @ended _ slot _ row _ rows _ frame =>
    let out : Slice U8 := Array.to_slice (Array.repeat 0#usize 0#u8)
    obtain ⟨_, host, _, passes⟩ := udpPermissionItems_host slot out .Ended
    obtain ⟨after, seen, valid, there⟩ := reached.udpRan (next := next.udp) host table rooms
      (by rw [frame]; exact ⟨rfl, rfl⟩) (fun _ _ st => st.end_permission (slot := slot) p.storage.udpLayer rows.count
        rows.read rows.wrote rows.other (by rw [frame]) out) passes
    refine ⟨after, seen, valid _ rfl rfl, ?_⟩
    rw [same_]; exact there

#print axioms PublicCall.endBootstrap_steps

end StackGlue.Poll
