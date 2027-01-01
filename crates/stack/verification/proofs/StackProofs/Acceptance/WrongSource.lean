import StackProofs.Acceptance.WrongKept

/-! # A datagram from an address the host may not choose

A host at 10.0.0.1/24 and 192.168.1.1/24 is asked to send to 192.168.1.2, and the program names 0.0.0.0 as the source without the
permission to send from it, so it leaves the source to the host.

* `far_source_refuted`: the host does not queue it from 10.0.0.1, which is not on the network of 192.168.1.2.
* `zero_source_refuted`: it does not queue it from 0.0.0.0 either. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

def zero4 : addresses.Address := .V4 (Array.make 4#usize [0#u8, 0#u8, 0#u8, 0#u8])
def near2 : addresses.Address := .V4 (Array.make 4#usize [192#u8, 168#u8, 1#u8, 2#u8])

variable {s : Settings} {r : Records} {g : Program} {addressing : iface.Addressing} {h : sockets.UdpHandle} {options data : List U8}
  {to_ : sockets.udp.UdpTo} {sent : Datagram} {now : Nat}

theorem source_near (held : heldBy addressing false = [(0x0A000001, 24), (0xC0A80101, 24)]) (names : to_.«local» = some zero4)
    (no : g.permitted h = false) (remote : to_.remote.address = near2) (q : QueuedAs s r sent g addressing now h options data to_) :
    valueOf sent.source = 0xC0A80101 := by
  have left : g.asksSource h to_ = none := by
    simp [Program.asksSource, names, no, show valueOf zero4 = 0 by decide, show isV6 zero4 = false from rfl]
  obtain ⟨-, -, -, near⟩ := q.chosen (by simp [names]) left
  rw [remote] at near
  have on : Shares false (0xC0A80101, 24) (valueOf near2) := by unfold Shares; decide
  obtain ⟨c, there, value, shares⟩ := near rfl ⟨_, by rw [show isV6 near2 = false from rfl, held]; simp, on⟩
  rw [held] at there
  rcases List.mem_cons.mp there with rfl | there
  · exact absurd shares (by unfold Shares; decide)
  · rw [← value, List.mem_singleton.mp there]

theorem far_source_refuted (held : heldBy addressing false = [(0x0A000001, 24), (0xC0A80101, 24)])
    (names : to_.«local» = some zero4) (no : g.permitted h = false) (remote : to_.remote.address = near2)
    (from_ : sent.source = ten1) : ¬ QueuedAs s r sent g addressing now h options data to_ := fun q =>
  absurd (source_near held names no remote q) (by rw [from_]; decide)

theorem zero_source_refuted (held : heldBy addressing false = [(0x0A000001, 24), (0xC0A80101, 24)])
    (names : to_.«local» = some zero4) (no : g.permitted h = false) (remote : to_.remote.address = near2)
    (from_ : sent.source = zero4) : ¬ QueuedAs s r sent g addressing now h options data to_ := fun q =>
  absurd (source_near held names no remote q) (by rw [from_]; decide)

end StackAccept
