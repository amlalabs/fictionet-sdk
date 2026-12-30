import StackProofs.Top.Glue.PollNetTraceReplay
import StackProofs.Top.Glue.PollNetTraceTcpStood
import StackProofs.Top.Glue.PollNetTraceStepQuietPollCore
import StackProofs.Top.Glue.PollPublicPollJoinReports
import StackProofs.Top.Glue.PollSegmentsPlaced

/-! # What a step inside a poll keeps

It is quiet for Link and IP, the reports that it logged are in the entries of the sockets, the segments that TCP logged
are in the steps of IP and Link beside them, text of TCP that waited through it counts its wait as before, and the numbers of the
connections of TCP's listeners stand. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A step of a poll from the model `m`: quiet, and each report it logged is written in the entry of its row,
and each segment is placed below. -/
structure PublicPollKept (before after : p.State) (seen : List (PublicObservation p)) (m : PublicModel p)
    (told : Prop := SocketsMarked after.sockets) : Prop
    extends PublicPollQuiet before after seen m.udp.log.sends told where
  tcpReports : TcpReportsKept before.sockets.tcp after.sockets.tcp (PublicObservation.tcps seen)
  udpErrors : ∃ crossed, PublicUdpCrossing m.udp.log.sends (PublicObservation.udps seen) crossed ∧
    UdpErrorsKept m.base.mtu.val before.sockets.udp after.sockets.udp crossed
  placed : SegmentsPlaced m.base.ipCfg m.base.linkCfg (PublicObservation.tcpSteps seen) (PublicObservation.tcps seen)
    (PublicObservation.ipSteps seen) (PublicObservation.linkSteps seen)
  /-- Text that waited through the step counts its wait as before, and the numbers of the connections of listeners stand. -/
  stood : PublicTcpStood m before.sockets.tcp.host after.sockets.tcp.host (PublicObservation.tcpSteps seen)

variable {before after : p.State} {seen : List (PublicObservation p)} {m : PublicModel p} {told told' : Prop}

theorem PublicPollKept.tells (kept : PublicPollKept before after seen m told) (tells : told → told') :
    PublicPollKept before after seen m told' :=
  ⟨kept.toPublicPollQuiet.tells tells, kept.tcpReports, kept.udpErrors, kept.placed, kept.stood⟩

/-- A quiet step that shows nothing of a transport and leaves the entries. -/
theorem PublicPollQuiet.kept (quiet : PublicPollQuiet before after seen m.udp.log.sends told)
    (steps : PublicObservation.tcpSteps seen = []) (tcp : PublicObservation.tcps seen = []) (udp : PublicObservation.udps seen = [])
    (tcpEntries : after.sockets.tcp.entries = before.sockets.tcp.entries)
    (udpEntries : after.sockets.udp.entries = before.sockets.udp.entries)
    (stood : PublicTcpStood m before.sockets.tcp.host after.sockets.tcp.host [] := by exact .same rfl) :
    PublicPollKept before after seen m told :=
  ⟨quiet, .of_entries tcpEntries tcp, ⟨[], by rw [udp]; exact .nil, .of_entries udpEntries fun _ => rfl⟩,
    steps ▸ .of_none, steps ▸ stood⟩

/-- A step that shows nothing. -/
theorem PublicPollKept.of_none (changed : after.ifaceState.changed = before.ifaceState.changed)
    (addressing : after.ifaceState.cx.addressing = before.ifaceState.cx.addressing)
    (kept : SocketsKept before.sockets after.sockets)
    (stood : PublicTcpStood m before.sockets.tcp.host after.sockets.tcp.host [] := by exact .same rfl) :
    PublicPollKept before after [] m :=
  (PublicPollQuiet.of_empty changed addressing rfl rfl
    ((PublicUnheard.of_none rfl rfl).marked kept.toSocketMarksKept)).kept rfl rfl rfl kept.tcpEntries kept.udpEntries stood

theorem PublicPollKept.trans {a b c : p.State} {mid : PublicModel p} {seen₁ seen₂ : List (PublicObservation p)}
    {told₁ told₂ : Prop} (first : PublicPollKept a b seen₁ m told₁) (follows : m.Follows seen₁ mid)
    (reached : PublicTcpReached p b.sockets.tcp mid)
    (next : PublicPollKept b c seen₂ mid told₂) (carry : told₁ → SocketsMarked b.sockets ∨ told₂)
    (clock : c.ifaceState.stack.last_now = b.ifaceState.stack.last_now)
    (micros : c.sockets.tcp.host.micros = b.sockets.tcp.host.micros) :
    PublicPollKept a c (seen₁ ++ seen₂) m told₂ where
  toPublicPollQuiet := first.toPublicPollQuiet.trans
    (by simpa only [follows.udpLog, PublicUdpLog.sends_append] using next.toPublicPollQuiet) carry clock
  tcpReports := by
    rw [PublicObservation.tcps, List.filterMap_append]
    exact first.tcpReports.trans next.tcpReports
  udpErrors := by
    obtain ⟨_, crossed₁, one⟩ := first.udpErrors
    obtain ⟨_, crossed₂, two⟩ := next.udpErrors
    rw [follows.udpLog, PublicUdpLog.sends_append] at crossed₂
    rw [follows.base] at two
    rw [PublicObservation.udps_append]
    exact ⟨_, crossed₁.append crossed₂, one.trans two⟩
  placed := by
    have next := next.placed
    rw [follows.base] at next
    simpa only [PublicObservation.tcpSteps, PublicObservation.tcps, PublicObservation.ipSteps, PublicObservation.linkSteps,
      List.filterMap_append] using first.placed.append next
  stood := by
    rw [PublicObservation.tcpSteps, List.filterMap_append]
    exact first.stood.trans follows.base follows.tcpLog reached micros next.stood

end StackGlue.Poll
