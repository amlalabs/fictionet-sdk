import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.UdpNamesHeld
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollNetTraceStart
import UdpLayer.Top.NewRowsUnbound

/-! # The names of UDP's rows when the network is made, and on another device

When the network is made the rows of UDP are bound to what the program knows: nothing. The names do
not read the device. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {g : Program}

/-- **When the network is made** no row is bound and the program holds no socket. -/
theorem UdpNamesHeld.start {initial : p.State} (start : PublicNetStart p initial) (none_ : g.udps = [])
    (unbound : ∀ h, g.port h = none) : UdpNamesHeld initial g where
  held := by simp [none_]
  free := by
    intro slot _
    have made := (socket_set_new_fields start.socketsNew).udpLayerEq
    obtain ⟨o, _, read, _⟩ := p.storage.udpLayer.rows.1 initial.sockets.udp.udp.rows slot
    cases o with
    | none => simp [udpNameAt, read]
    | some row =>
      obtain ⟨port, address⟩ := UdpLayerTop.udp_new_rows_unbound _ p.storage.udpLayer.rows start.udpNew
        (by rw [← made]; exact read)
      simp [udpNameAt, read, port, address]
  nonzero := by intro h slot port bound; rw [unbound h] at bound; cases bound

theorem UdpNamesHeld.on {state : p.State} (names : UdpNamesHeld state g) {D : Type} (driver : device.Device D)
    (device : D) : UdpNamesHeld (p := p.on driver) ⟨state.ifaceState, device, state.sockets⟩ g :=
  { names with }

theorem UdpNamesHeld.back {D : Type} {driver : device.Device D} {state : (p.on driver).State}
    (names : UdpNamesHeld state g) (device : p.D) :
    UdpNamesHeld (p := p) ⟨state.ifaceState, device, state.sockets⟩ g :=
  { names with }

#print axioms UdpNamesHeld.start
#print axioms UdpNamesHeld.on
#print axioms UdpNamesHeld.back

end StackAccept
