import StackProofs.Acceptance.ProgramTrace
import StackProofs.Top.Glue.PollReturnsEvery

/-! # Moving a reached state across devices, and one induction over `ProgramTrace`

Neither `PublicReached` nor `PublicTablesKept` reads the device (`reached_on`, `kept_on`). So a
program trace whose every call takes a device of its own type carries a reached model and a kept
TCP table across every call with no condition on any device (`ProgramTrace.along`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The model of the same network on another device. No field holds a device. -/
def modelOn {p : PublicProfile} (m : PublicModel p) {D : Type} (driver : device.Device D) :
    PublicModel (p.on driver) where
  base := { m.base with }
  applied := m.applied
  linkTarget := m.linkTarget
  linkLog := m.linkLog
  linkEvents := m.linkEvents
  ipLog := m.ipLog
  ipEvents := m.ipEvents
  tcpLog := m.tcpLog
  tcpEvents := m.tcpEvents
  udpRows := m.udpRows
  udp := m.udp
  accepted := m.accepted
  ended := m.ended
  owed := m.owed

/-- The model of the same network back on the original profile's device type. -/
def modelBack {p : PublicProfile} {D : Type} {driver : device.Device D} (m : PublicModel (p.on driver)) :
    PublicModel p where
  base := { m.base with }
  applied := m.applied
  linkTarget := m.linkTarget
  linkLog := m.linkLog
  linkEvents := m.linkEvents
  ipLog := m.ipLog
  ipEvents := m.ipEvents
  tcpLog := m.tcpLog
  tcpEvents := m.tcpEvents
  udpRows := m.udpRows
  udp := m.udp
  accepted := m.accepted
  ended := m.ended
  owed := m.owed

/-- What is reached does not read the device: it moves to any device of any type. -/
theorem reached_on {p : PublicProfile} {state : p.State} {m : PublicModel p}
    (reached : PublicReached p state m) {D : Type} (driver : device.Device D) (device : D) :
    PublicReached (p.on driver) ⟨state.ifaceState, device, state.sockets⟩ (modelOn m driver) where
  lower := { reached.lower with owed := ⟨reached.lower.owed.layer⟩ }
  tcp := reached.tcp
  udp := { reached.udp with }
  crossed := { reached.crossed with }
  synced := reached.synced
  linkLeft := reached.linkLeft

/-- What is reached on another device moves back to the original profile's device type. -/
theorem reached_back {p : PublicProfile} {D : Type} {driver : device.Device D}
    {state : (p.on driver).State} {m : PublicModel (p.on driver)}
    (reached : PublicReached (p.on driver) state m) (device : p.D) :
    PublicReached p ⟨state.ifaceState, device, state.sockets⟩ (modelBack m) where
  lower := { reached.lower with owed := ⟨reached.lower.owed.layer⟩ }
  tcp := reached.tcp
  udp := { reached.udp with }
  crossed := { reached.crossed with }
  synced := reached.synced
  linkLeft := reached.linkLeft

/-- What is reached on one device moves directly to any other device of any type. -/
theorem reached_between {p : PublicProfile} {D₁ D₂ : Type} {driver₁ : device.Device D₁}
    {state : (p.on driver₁).State} {m : PublicModel (p.on driver₁)}
    (reached : PublicReached (p.on driver₁) state m) (driver₂ : device.Device D₂) (device₂ : D₂) :
    PublicReached (p.on driver₂) ⟨state.ifaceState, device₂, state.sockets⟩
      (modelOn (modelBack m) driver₂) where
  lower := { reached.lower with owed := ⟨reached.lower.owed.layer⟩ }
  tcp := reached.tcp
  udp := { reached.udp with }
  crossed := { reached.crossed with }
  synced := reached.synced
  linkLeft := reached.linkLeft

/-- What the tables hold does not read the device: it moves to any device of any type. -/
theorem kept_on {p : PublicProfile} {state : p.State} (kept : PublicTablesKept p state) {D : Type}
    (driver : device.Device D) (device : D) :
    PublicTablesKept (p.on driver) ⟨state.ifaceState, device, state.sockets⟩ :=
  ⟨{ kept.tcp with }, kept.link⟩

/-- What the TCP table holds does not read the device. -/
theorem tcpTableKept_on {p : PublicProfile} {t : p.TcpTable} (kept : PublicTcpTableKept p t) {D : Type}
    (driver : device.Device D) : PublicTcpTableKept (p.on driver) t :=
  { kept with }

/-- What the TCP table holds moves back to the original profile. -/
theorem tcpTableKept_back {p : PublicProfile} {D : Type} {driver : device.Device D}
    {t : (p.on driver).TcpTable} (kept : PublicTcpTableKept (p.on driver) t) : PublicTcpTableKept p t :=
  { kept with }

/-- One induction over `ProgramTrace`: carries `PublicReached`, `PublicTcpTableKept` and an invariant
`Inv` across every call, moving the reached state across each call's own device and driver with no
condition on any device. -/
theorem ProgramTrace.along {p : PublicProfile} {A : Type*}
    {Inv : p.Iface → p.Sockets → PublicModel p → A → Prop}
    {Goal : ∀ {iface last : p.Iface} {sockets final : p.Sockets},
      ProgramTrace p iface sockets last final → PublicModel p → A → Prop}
    (onNil : ∀ {iface sockets} {dev : p.D} {m : PublicModel p} {a : A},
      PublicReached p ⟨iface, dev, sockets⟩ m → PublicTcpTableKept p sockets.tcp →
      Inv iface sockets m a → Goal (.nil iface sockets) m a)
    (onCons : ∀ {iface iface' last sockets sockets' final} {D : Type} {driver : device.Device D}
      {device left : D} {call : PublicCall (p.on driver) ⟨iface, device, sockets⟩ ⟨iface', left, sockets'⟩}
      {rest : ProgramTrace p iface' sockets' last final} {m : PublicModel p} {a : A},
      PublicReached (p.on driver) ⟨iface, device, sockets⟩ (modelOn m driver) →
      PublicTcpTableKept (p.on driver) sockets.tcp →
      Inv iface sockets m a →
      (∀ {next : PublicModel (p.on driver)} {a' : A},
        PublicReached (p.on driver) ⟨iface', left, sockets'⟩ next →
        PublicTcpTableKept (p.on driver) sockets'.tcp →
        Inv iface' sockets' (modelBack next) a' →
        Goal rest (modelBack next) a') →
      Goal (.cons driver call rest) m a)
    {iface last : p.Iface} {sockets final : p.Sockets}
    (calls : ProgramTrace p iface sockets last final) :
    ∀ {dev : p.D} {m : PublicModel p} {a : A},
      PublicReached p ⟨iface, dev, sockets⟩ m → PublicTcpTableKept p sockets.tcp →
      Inv iface sockets m a → Goal calls m a := by
  induction calls with
  | nil iface sockets =>
    intro dev m a reached table inv
    exact onNil reached table inv
  | @cons iface iface' last sockets sockets' final D driver device left call rest ih =>
    intro dev m a reached table inv
    refine onCons (reached_on reached driver device) (tcpTableKept_on table driver) inv ?_
    intro next a' there table' inv'
    exact ih (reached_back there dev) (tcpTableKept_back (driver := driver) table') inv'

#print axioms reached_on
#print axioms kept_on
#print axioms ProgramTrace.along

end StackAccept
