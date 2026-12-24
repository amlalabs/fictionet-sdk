import StackProofs.Top.Accept.ProgramOf

/-! # `ProgramOf` reads the records of TCP and UDP alone

Records that differ only in what Link and IP have keep `ProgramOf`:
it reads TCP's log and what crossed its sides, UDP's run, UDP's items and how the datagrams ended.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The frame of `ProgramOf` over its records: TCP's are the same, and what `ProgramOf` says of UDP's holds of the
new ones. -/
theorem ProgramOf.with_udp_records {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r r' : Records}
    (before : ProgramOf o s state g r) (tcpLog : r'.tcpLog = r.tcpLog) (tcpEvents : r'.tcpEvents = r.tcpEvents)
    (bound : ∀ h ∈ g.udps, ∀ slot : Usize, slot.val = h.row.val →
      boundAt slot (udpCalls (ordinaryIn r'.udpLog)) = (g.port h).map fun at_ => (g.bound h, at_.2))
    (permitted : ∀ h ∈ g.udps, ∀ slot : Usize, slot.val = h.row.val →
      g.permitted h = permittedAt slot (ordinaryIn r'.udpLog) false)
    (next : ∀ h octets from_, g.next h = some (octets, from_) → ∃ slot port, g.port h = some (slot, port) ∧
      ReceivableDatagram s r' slot octets from_)
    (drafted : ∀ h, g.drafted h ≤ r'.ended.length) : ProgramOf o s state g r' := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := r
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := r'
  simp only at tcpLog tcpEvents
  subst tcpLog tcpEvents
  exact { before with bound, permitted, next, drafted }

theorem ProgramOf.same_transports {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r r' : Records}
    (before : ProgramOf o s state g r) (tcpLog : r'.tcpLog = r.tcpLog) (tcpEvents : r'.tcpEvents = r.tcpEvents)
    (udpRun : r'.udpRun = r.udpRun)
    (udpLog : r'.udpLog = r.udpLog) (ended : r'.ended = r.ended) : ProgramOf o s state g r' :=
  before.with_udp_records tcpLog tcpEvents (by rw [udpLog]; exact before.bound) (by rw [udpLog]; exact before.permitted)
    (by simpa only [ReceivableDatagram, udpRun, udpLog] using before.next) (by rw [ended]; exact before.drafted)

end StackAccept
