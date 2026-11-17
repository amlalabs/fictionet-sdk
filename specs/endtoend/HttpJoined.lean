import HttpControlWiring
import HttpInterleaving

namespace EndToEnd.Http.Control
open Composition Transport HttpSpec.Interface

private def boundary (p : Fifo.Cursor) (sockets : Side → Nat → SocketView) : BoundaryState :=
  ⟨⟨p.queues, fun ep id => (sockets ep id).codec⟩,p.hosts,fun ep id => (sockets ep id).http⟩

private theorem next_tcp {hosts : Side → TcpSpec.Host} {c : Call}
    (one : match tcpObs ep c with | none => t = hosts ep | some a => TcpCalled (iss ep) (hosts ep) a t) :
    (Fifo.nextHosts hosts c) ep = t := by
  cases c <;> try exact one.symm
  rename_i side a
  by_cases eq : side = ep
  · subst side
    simpa [Fifo.nextHosts] using (Fifo.nextHost_exact (by simpa [tcpObs] using one) :
      Fifo.nextHost ep (hosts ep) a = t)
  · simpa [Fifo.nextHosts,Function.update_of_ne (Ne.symm eq)] using (show t = hosts ep by
      simpa [tcpObs,eq] using one).symm

/-- Interleave each socket's actual transitions with the physical FIFO path.
The projections share the same event and agree on the TCP host reached by it. -/
theorem join_paths {p last : Fifo.Cursor} {h : List Event} (phy : Path Fifo.PhysicalStep p h last)
    (sockets : Side → Nat → SocketView)
    (tcp : ∀ ep, ∃ t, Path (TcpCalled (iss ep)) (p.hosts ep) (project h (tcpObs ep)) t)
    (apps : ∀ ep id, ∃ t, Path (SocketStep (codec ep) (hc ep) (facts ep) (sf ep) ep id)
      (sockets ep id) (project h (socketObs ep id)) t) :
    ∃ t, Path (Joined iss codec hc facts sf) (boundary p sockets) h t := by
  induction phy generalizing sockets with
  | nil => exact ⟨_,.nil⟩
  | @cons p e q rest last step tail ih =>
    have onTcp (ep : Side) := projected_head (tcp ep)
    choose hosts hostStep hostRest using onTcp
    have same (ep : Side) : q.hosts ep = hosts ep := by
      rw [step.1]
      apply next_tcp (ep := ep) (hosts := p.hosts) (c := e.call)
      cases obs : tcpObs ep e.call <;> simpa only [obs] using hostStep ep
    have onSocket (ep : Side) (id : Nat) := projected_head (apps ep id)
    choose next slotStep slotRest using onSocket
    obtain ⟨finish,path⟩ := ih next (fun ep => by rw [same ep]; exact hostRest ep) slotRest
    refine ⟨finish, .cons (t := boundary q next) ?_ path⟩
    have law (ep : Side) (id : Nat) : SocketLaws (codec ep) (hc ep) (facts ep) (sf ep)
        ep id (sockets ep id) e.call (next ep id) := by
      apply socket_laws
      cases obs : socketObs ep id e.call <;> simpa only [obs] using slotStep ep id
    refine ⟨⟨step.2,fun ep id => ⟨(law ep id).1,(law ep id).2.1,(law ep id).2.2.1⟩⟩,fun ep => ⟨?_,fun id => (law ep id).2.2.2⟩⟩
    change match tcpObs ep e.call with
      | none => q.hosts ep = p.hosts ep | some c => TcpCalled (iss ep) (p.hosts ep) c (q.hosts ep)
    rw [same ep]
    cases obs : tcpObs ep e.call <;> simpa only [obs] using hostStep ep

theorem control_join
    (laws : ∀ ep, Http1Spec.Interface.CodecObligations Http1Spec.Ref.refDec (codec ep)
      (ep == .server) Http1Spec.Ref.refEnc)
    (apps : ∀ ep id, ∃ t, Path
      (SocketStep (codec ep) demoCfg demoFacts demoSf ep id)
      ⟨HttpSpec.initial (ep == .server),{}⟩ (project history (socketObs ep id)) t) :
    Coupled iss codec (fun _ => demoCfg) (fun _ => demoFacts) history := by
  obtain ⟨last, physical⟩ := Fifo.control_fifos
  let start (ep : Side) (_ : Nat) : SocketView := ⟨HttpSpec.initial (ep == .server),{}⟩
  obtain ⟨finish,path⟩ := join_paths physical start (fun ep => ⟨_,run.2.valid ep⟩) apps
  exact ⟨laws,fun _ => demoSf,_,finish,rfl,fun ep => ⟨rfl,rfl,rfl,rfl,rfl,source_sound ep,.inl rfl⟩,
    fun _ _ => rfl,path⟩

end EndToEnd.Http.Control
