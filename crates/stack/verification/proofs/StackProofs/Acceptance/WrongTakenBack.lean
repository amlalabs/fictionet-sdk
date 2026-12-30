import StackProofs.Acceptance.WrongRuns

/-! # A dial given up at a time limit that the program took back

The program sets a user timeout on its dial and takes it back while the connection is still open. A host that ends the
connection at the old limit all the same, and sends no SYN any more, has no reason for it. This is on what the program knows after its
call, not on a whole run: `going` says that the connection was open then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackGlue.Poll.TcpLoopback

theorem given_up_at_the_old_limit_refuted {o : Offsets} {s : Settings} {r later : Records} {g told : Program} {step : Step}
    {calls : List UserCall} {asked : sockets.tcp.TcpOptions} {d : Dial} {noRoom : Prop} {addressing : iface.Addressing} {clock : Int}
    (tells : TellsTcp o s r step calls g told (.tcpOptions d.handle asked (.Ok ()))) (back : asked.timeout = none)
    (nm : g.nm d.handle = some d.nm) (going : ¬ Over o s r d.nm) (bare : OnBareIp s) (took : ¬ noRoom)
    (held : heldBy addressing false = [(3221225985, 24)]) (remote : d.remote = there) (source4 : isV6 d.source = false)
    (source : valueOf d.source = 3221225985) (got : g.got.length = d.got)
    (outside : ¬ WentInside s later d (ComesBack · d.toFlow)) (soon : clock < d.now + 180000000) :
    ¬ NoSyn o s later told noRoom addressing clock d := by
  obtain ⟨-, rfl, -⟩ := tells
  refine no_excuse bare took held remote source4 source got outside soon ?_
  simp [put, nm, going, back]

end StackAccept

#print axioms StackAccept.given_up_at_the_old_limit_refuted
