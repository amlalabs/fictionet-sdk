import NetProofs.Lemmas.Calls.Base

/-! # `Net::poll` and `Net::poll_at` are the stack's calls

A network here is any value of the type `Net`. That `Builder::build` and
`Builder::build_in` make one the stack's theorems start from is in
`NetProofs/Top/Calls/Build.lean`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- `Net::poll` runs the stack's poll and nothing else. -/
theorem poll_eq {p : PublicProfile} (n : NetOf p) (now : time.Instant) (dev : p.D) :
    fictionet_net.net.Net.poll p.tcp p.udp p.link.mem p.ip.mem p.driver n now dev = (do
      let r ← iface.InterfaceOf.poll p.link.mem p.ip.mem p.driver p.tcp p.udp n.iface.core now dev n.sockets
      ok (r.1, { iface := { core := r.2.1 }, sockets := r.2.2.2 }, r.2.2.1)) := by
  simp only [fictionet_net.net.Net.poll, fictionet_net.iface.InterfaceOf.poll, Std.bind_assoc]
  congr 1
  funext ⟨_, _, _, _⟩
  simp

/-- `Net::poll` is the stack's poll, and gives the user its answer. -/
theorem poll {p : PublicProfile} {n n' : NetOf p} {now : time.Instant} {dev dev' : p.D} {answer : iface.PollResult}
    (ran : fictionet_net.net.Net.poll p.tcp p.udp p.link.mem p.ip.mem p.driver n now dev = ok (answer, n', dev')) :
    ∃ next below, Leaves (before := stateOf n dev) (one (.poll now answer next below)) (stateOf n' dev') := by
  rw [poll_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  exact ⟨⟨_, _, _⟩, run, rfl⟩

/-- `Net::poll_at` runs the stack's `poll_at` and nothing else. -/
theorem poll_at_eq {p : PublicProfile} (n : NetOf p) (now : time.Instant) :
    fictionet_net.net.Net.poll_at p.tcp p.udp p.link.mem p.ip.mem n now = (do
      let r ← iface.InterfaceOf.poll_at p.link.mem p.ip.mem p.tcp p.udp n.iface.core now n.sockets
      ok (r.1, { n with iface := { core := r.2 } })) := by
  simp only [fictionet_net.net.Net.poll_at, fictionet_net.iface.InterfaceOf.poll_at, Std.bind_assoc]
  congr 1
  funext ⟨_, _⟩
  simp

/-- `Net::poll_at` is the stack's `poll_at`, and gives the user its answer. -/
theorem poll_at {p : PublicProfile} {n n' : NetOf p} {now : time.Instant} {dev : p.D} {answer : Option time.Instant}
    (ran : fictionet_net.net.Net.poll_at p.tcp p.udp p.link.mem p.ip.mem n now = ok (answer, n')) :
    ∃ next below, Leaves (before := stateOf n dev) (one (.pollAt now answer next below)) (stateOf n' dev) := by
  rw [poll_at_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.2, run, rfl⟩

end NetCalls
