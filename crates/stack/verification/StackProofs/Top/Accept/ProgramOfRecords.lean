import StackProofs.Top.Accept.ProgramOfUdpTable

/-! # `ProgramOf` reads the records of TCP and UDP alone

Records that differ only in what Link and IP have keep `ProgramOf`:
it reads TCP's log and what crossed its sides, UDP's items and how the datagrams ended.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

/-- The frame of `ProgramOf` over its records: TCP's are the same, and UDP's say of every slot what they said. -/
theorem ProgramOf.with_udp_records {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r r' : Records}
    (before : ProgramOf o s state g r) (tcpLog : r'.tcpLog = r.tcpLog) (tcpEvents : r'.tcpEvents = r.tcpEvents)
    (records : ∀ slot,
      boundAt slot (udpCalls (ordinaryIn r'.udpLog)) = boundAt slot (udpCalls (ordinaryIn r.udpLog)) ∧
        permittedAt slot (ordinaryIn r'.udpLog) false = permittedAt slot (ordinaryIn r.udpLog) false)
    (ended : r.ended.length ≤ r'.ended.length) : ProgramOf o s state g r' :=
  { before.tcpTable.same_records tcpLog tcpEvents, before.udpTable.same_records records ended, before with }

theorem ProgramOf.same_transports {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r r' : Records}
    (before : ProgramOf o s state g r) (tcpLog : r'.tcpLog = r.tcpLog) (tcpEvents : r'.tcpEvents = r.tcpEvents)
    (udpLog : r'.udpLog = r.udpLog) (ended : r'.ended = r.ended) : ProgramOf o s state g r' :=
  before.with_udp_records tcpLog tcpEvents (fun _ => by rw [udpLog]; exact ⟨rfl, rfl⟩) (by rw [ended])

/-- The ledger over records that grew where nothing passed the sides of either transport, as at a sync. -/
theorem ProgramOf.and_silent {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r more : Records}
    (before : ProgramOf o s state g r) (tcpLog : more.tcpLog = []) (tcpEvents : more.tcpEvents = [])
    (udpLog : more.udpLog = []) : ProgramOf o s state g (r.and more) :=
  before.with_udp_records (by simp [Records.and, tcpLog]) (by simp [Records.and, tcpEvents])
    (fun _ => by simp [Records.and, udpLog]) (by simp [Records.and])

end StackAccept
