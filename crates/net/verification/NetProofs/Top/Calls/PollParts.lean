import NetProofs.Lemmas.Calls.Base

/-! # `Net::poll_ingress_single`, `Net::poll_egress`, `Net::poll_delay` and `Net::poll_maintenance` are the stack's calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetCalls

/-- `Net::poll_ingress_single` runs the stack's `poll_ingress_single` and nothing else. -/
theorem poll_ingress_single_eq {p : PublicProfile} (n : NetOf p) (now : time.Instant) (dev : p.D) :
    fictionet_net.net.Net.poll_ingress_single p.tcp p.udp p.driver n now dev = (do
      let r ← iface.ingress.InterfaceOf.poll_ingress_single p.driver p.tcp p.udp n.iface.core now dev n.sockets
      ok (r.1, { iface := { core := r.2.1 }, sockets := r.2.2.2 }, r.2.2.1)) := by
  simp only [fictionet_net.net.Net.poll_ingress_single, fictionet_net.iface.InterfaceOf.poll_ingress_single, Std.bind_assoc]
  congr 1
  funext ⟨_, _, _, _⟩
  simp

/-- `Net::poll_ingress_single` is the stack's `poll_ingress_single`, and gives the user its answer. -/
theorem poll_ingress_single {p : PublicProfile} {n n' : NetOf p} {now : time.Instant} {dev dev' : p.D} {answer : iface.PollIngressSingleResult}
    (ran : fictionet_net.net.Net.poll_ingress_single p.tcp p.udp p.driver n now dev = ok (answer, n', dev')) :
    ∃ next below, Leaves (before := stateOf n dev) (one (.pollIngressSingle now answer next below)) (stateOf n' dev') := by
  rw [poll_ingress_single_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  exact ⟨⟨_, _, _⟩, run, rfl⟩

/-- `Net::poll_egress` runs the stack's `poll_egress` and nothing else. -/
theorem poll_egress_eq {p : PublicProfile} (n : NetOf p) (now : time.Instant) (dev : p.D) :
    fictionet_net.net.Net.poll_egress p.tcp p.udp p.driver n now dev = (do
      let r ← iface.egress.InterfaceOf.poll_egress p.driver p.tcp p.udp n.iface.core now dev n.sockets
      ok (r.1, { iface := { core := r.2.1 }, sockets := r.2.2.2 }, r.2.2.1)) := by
  simp only [fictionet_net.net.Net.poll_egress, fictionet_net.iface.InterfaceOf.poll_egress, Std.bind_assoc]
  congr 1
  funext ⟨_, _, _, _⟩
  simp

/-- `Net::poll_egress` is the stack's `poll_egress`, and gives the user its answer. -/
theorem poll_egress {p : PublicProfile} {n n' : NetOf p} {now : time.Instant} {dev dev' : p.D} {answer : iface.PollResult}
    (ran : fictionet_net.net.Net.poll_egress p.tcp p.udp p.driver n now dev = ok (answer, n', dev')) :
    ∃ next below, Leaves (before := stateOf n dev) (one (.pollEgress now answer next below)) (stateOf n' dev') := by
  rw [poll_egress_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl, rfl⟩ := rest
  exact ⟨⟨_, _, _⟩, run, rfl⟩

/-- `Net::poll_delay` runs the stack's `poll_delay` and nothing else. -/
theorem poll_delay_eq {p : PublicProfile} (n : NetOf p) (now : time.Instant) :
    fictionet_net.net.Net.poll_delay p.tcp p.udp n now = (do
      let r ← iface.InterfaceOf.poll_delay p.tcp p.udp n.iface.core now n.sockets
      ok (r.1, { n with iface := { core := r.2 } })) := by
  simp only [fictionet_net.net.Net.poll_delay, fictionet_net.iface.InterfaceOf.poll_delay, Std.bind_assoc]
  congr 1
  funext ⟨_, _⟩
  simp

/-- `Net::poll_delay` is the stack's `poll_delay`, and gives the user its answer. -/
theorem poll_delay {p : PublicProfile} {n n' : NetOf p} {now : time.Instant} {dev : p.D} {answer : Option time.Duration}
    (ran : fictionet_net.net.Net.poll_delay p.tcp p.udp n now = ok (answer, n')) :
    ∃ next below, Leaves (before := stateOf n dev) (one (.pollDelay now answer next below)) (stateOf n' dev) := by
  rw [poll_delay_eq] at ran
  obtain ⟨r, run, rest⟩ := Counted.bind_ok_inv ran
  simp only [ok.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨r.2, run, rfl⟩

/-- `Net::poll_maintenance` runs the stack's `poll_maintenance` and nothing else. -/
theorem poll_maintenance_eq {p : PublicProfile} (n : NetOf p) (now : time.Instant) :
    fictionet_net.net.Net.poll_maintenance p.tcp p.udp n now = (do
      let r ← iface.InterfaceOf.poll_maintenance p.tcp p.udp n.iface.core now n.sockets
      ok { iface := { core := r.1 }, sockets := r.2 }) := by
  simp only [fictionet_net.net.Net.poll_maintenance, fictionet_net.iface.InterfaceOf.poll_maintenance, Std.bind_assoc]
  congr 1
  funext ⟨_, _⟩
  simp

end NetCalls
