import StackProofs.Acceptance.NextHop6
import StackProofs.Top.Accept.StationsFront
import StackProofs.Top.Accept.StationsSettings

/-! # No frame of IPv6 that a lower step writes is one of TCP or UDP

On Ethernet a lower step writes a frame of Link's own or one of a message that IP owes (`LowerProduced.sent`). Neither carries
TCP or UDP (`PublicReached.lower_neither6`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerOwedSource (carried6)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {turn : p.TransportTurn} {dev : p.D} {m : PublicModel p}

/-- **A lower step writes no frame of IPv6 that carries TCP or UDP.** -/
theorem _root_.StackGlue.Poll.PublicReached.lower_neither6 (reached : PublicReached p ⟨turn.iface, dev, turn.sockets⟩ m)
    (ethernet : turn.iface.stack.link.medium = .Ethernet) (clear : turn.iface.changed = false) {now at_ : time.Instant}
    {calls : List (IpCallAt p.ip)} {went : iface.Went} {write : DeviceTransmitFrame p.D} (writes : ipCallsWriting calls ≠ [])
    (made : LowerProduced turn.iface.stack turn.nextIface.stack now calls went [.wrote at_ write])
    (ipv6 : word write.operation.emitted.val 12 = 0x86dd) :
    upperOf write.operation.emitted.val ≠ 6 ∧ upperOf write.operation.emitted.val ≠ 17 := by
  obtain ⟨⟨-, next⟩, -⟩ | ⟨_, f, -, ⟨own, neither, -⟩, reads, -, carries⟩ := LowerProduced.sent made writes
    reached.lower.called ethernet (reached.lower.hasSettings clear).broadcasts
    (fun _ member _ => List.mem_map_of_mem (f := fun row => (row.address.val, row.link.val)) member) reached.front
  · rcases next ipv6 with is | is <;> simp [upperOf, is]
  · have six := (own.resolve_left fun four => absurd (ipv6.symm.trans (carries four.hop four.long).1.typed) (by decide)).1.2
    have same : upperOf write.operation.emitted.val = carried6 f.bytes := by
      unfold upperOf
      rw [show 20 = 14 + 6 from rfl, show 54 = 14 + 40 from rfl, reads, reads]; rfl
    rw [same]
    exact (neither.resolve_right fun four => by have := four.1.2; omega).2

#print axioms PublicReached.lower_neither6

end StackAccept
