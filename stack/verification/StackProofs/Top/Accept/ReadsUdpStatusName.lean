import StackProofs.Top.Accept.UdpNamesHeld
import StackProofs.Top.Glue.PollReturnsUdpReceive

/-! # The status of a UDP socket: what it is bound to

The fields `endpoint` and `isOpen` of `UdpStatusOf`, each in the text of the field, of a state in which the
rows are bound to what the program knows (`UdpNamesHeld`).

`queued` is in ReadsUdpStatusQueued.lean, `readable` and half of `ready` in ReadsUdpStatusReady.lean. NOT proved: the
other half of `ready`, and `canSend` and `capacity`, which wait for #1334. So the arm `udpStatus` of `ReadsTrue` is not proved for
a socket the program has. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {status : sockets.udp.UdpStatus}

/-- The slot of a bound socket is the row that the handle selects. -/
theorem ProgramOf.udp_slot (program : ProgramOf o s before g r) (minted : handle.tag ≠ 0#u64) {at_row slot : Usize}
    {port : U16} {entry : sockets.UdpEntry} {row : fictionet_layer_udp.Socket p.U p.P}
    (at_ : UdpSocketAt p.udp before.sockets.udp handle at_row entry row) (bound : g.port handle = some (slot, port)) :
    at_row = slot := by
  obtain ⟨entries, read, here⟩ := at_.entryAt
  have row := (program.udp handle entry ⟨minted, ⟨entries, read, by rw [← at_.place]; exact here⟩, at_.tag⟩).slot
    slot port bound
  exact UScalar.eq_of_val_eq (at_.place.trans row.symm)

theorem udpStatusOf_endpoint (reached : PublicReached p before m) (program : ProgramOf o s before g r)
    (names : UdpNamesHeld before g) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.endpoint = { address := g.bound handle, port := (g.port handle).elim 0#u16 Prod.snd } := by
  have known : ∀ {slot : Usize}, sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot) →
      udpNames before slot = ok (g.bound handle, (g.port handle).elim 0#u16 Prod.snd) := by
    intro slot selected
    obtain ⟨_, _, read, _⟩ := p.storage.udpEntries before.sockets.udp.entries
    obtain ⟨e, at_⟩ := udpSplitEntryAt_of_row_of read selected
    obtain ⟨entries, read, here⟩ := at_.read
    exact names.held handle ((program.udps handle).mpr
      ⟨e, minted, ⟨entries, read, by rw [← at_.row]; exact here⟩, at_.tag⟩) slot at_.row
  cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran with
  | missing slot selected noRow =>
    have bound := known selected
    simp only [udpNames, udpNameAt, noRow, Std.bind_ok, Option.elim_none, ok.injEq, Prod.mk.injEq] at bound
    rw [← bound.1, ← bound.2]
  | socket slot _ row _ _ _ _ _ _ _ _ at_ =>
    have bound := known at_.selected
    simp only [udpNames, udpNameAt, at_.rowAt, Std.bind_ok, Option.elim_some, ok.injEq, Prod.mk.injEq] at bound
    rw [← bound.1, ← bound.2]

theorem udpStatusOf_isOpen (reached : PublicReached p before m) (program : ProgramOf o s before g r)
    (names : UdpNamesHeld before g) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.status p.udp before.sockets.udp handle = ok (.Ok status)) :
    status.is_open = (g.port handle).isSome := by
  have port := congrArg (·.port) (udpStatusOf_endpoint reached program names minted ran)
  have opened : status.is_open = (status.endpoint.port != 0#u16) := by
    cases UdpStatusObserved.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran <;> rfl
  rw [opened, port]
  cases known : g.port handle with
  | none => rfl
  | some at_ => simpa using names.nonzero handle at_.1 at_.2 known

#print axioms udpStatusOf_endpoint
#print axioms udpStatusOf_isOpen

end StackAccept
