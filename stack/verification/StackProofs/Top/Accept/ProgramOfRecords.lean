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

theorem ProgramOf.same_transports {o : Offsets} {s : Settings} {state : p.State} {g : Program} {r r' : Records}
    (before : ProgramOf o s state g r) (tcpLog : r'.tcpLog = r.tcpLog) (tcpEvents : r'.tcpEvents = r.tcpEvents)
    (udpRun : r'.udpRun = r.udpRun)
    (udpLog : r'.udpLog = r.udpLog) (ended : r'.ended = r.ended) : ProgramOf o s state g r' := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := r
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := r'
  simp only at tcpLog tcpEvents udpRun udpLog ended
  subst tcpLog tcpEvents udpRun udpLog ended
  exact
    { tcps := before.tcps, tcpOnce := before.tcpOnce, unheld := before.unheld, tcpPlaces := before.tcpPlaces, tcp := before.tcp, leaving := before.leaving
      tcpRows := before.tcpRows, over := before.over, shown := before.shown, runs := before.runs, udps := before.udps
      udpOnce := before.udpOnce, udp := before.udp, udpRows := before.udpRows, udpWaits := before.udpWaits
      bound := before.bound, unbound := before.unbound, permitted := before.permitted, next := before.next
      drafted := before.drafted, limit := before.limit, anyIp := before.anyIp, now := before.now
      addrs := before.addrs, given := before.given, tcpNow := before.tcpNow, settled := before.settled }

end StackAccept
