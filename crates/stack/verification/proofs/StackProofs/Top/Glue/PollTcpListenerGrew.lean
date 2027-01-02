import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollTcpGrewRan
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanSettings

/-! # The host calls of a call on a listener

Each of its steps makes the host calls of a call on one socket (`ListenerStep.grew`). So it keeps the names of TCP's log
(`ListenerSteps.nameKept`), and gives no number to a dial (`ListenerSteps.unnumbered`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (LayerEvSettle TcpSettleEv named_append project)
open TcpProtoSpec.HostCalls (TcpHostConfig tcpNameId toHostLog)
open TcpProtoSpec
open TcpProtoSpec.HostForm (names)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {ss after : p.Sockets} {known : sockets.TcpHandle → Prop} {mtu : U32}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem ListenerStep.grew (step : ListenerStep p.tcp p.udp known ss after) :
    ∃ calls, TcpGrewRan p.tcp mtu (fun _ => True) ss.tcp calls after.tcp := by
  have rows := p.storage.tcpLayer.rows
  have memory := p.storage.tcpMemory
  cases step with
  | next _ run => rw [set_next_only run]; exact ⟨[], TcpTableRanCalls.grew p.storage.tcpLayer ⟨.nil _, .inl rfl, rfl⟩⟩
  | add run =>
    obtain ⟨_, _, _, _, grown, -, -, -, ran⟩ := public_tcp_add_calls p.storage.tcpLayer memory p.storage.tcpEntries run
    exact ⟨_, _, _, grown, ran⟩
  | setOptions _ run => exact (public_tcp_set_options_calls run).imp fun _ ran => ran.2.grew p.storage.tcpLayer
  | listen _ run => exact (public_tcp_listen_calls rows (fun _ _ => trivial) run).imp fun _ ran => ran.2.grew p.storage.tcpLayer
  | release _ run => exact (public_tcp_release_calls rows memory run).imp fun _ ran => ran.2.grew p.storage.tcpLayer
  | remove _ run => exact (public_tcp_remove_calls rows memory run).imp fun _ ran => ran.2.grew p.storage.tcpLayer

section Steps

variable {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {log : List TcpSettleEv}
  {events : List LayerEvSettle} {nm : fictionet_interface_streams.tcp.TcpName} (steps : ListenerSteps p.tcp p.udp known ss after)
  (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer config key cookieKey mtu
    (tcpAtMtu ss.tcp.host mtu) log events)
include steps rel

/-- What every step keeps of the host and its log holds after all of them. -/
theorem ListenerSteps.along {I : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O → List TcpSettleEv → Prop}
    (keeps : ∀ {one two : p.TcpTable} {calls log events more},
      TcpGrewRan p.tcp mtu (fun _ => True) one calls two →
      TcpTop.TcpRel Mem p.storage.tcpLayer config key cookieKey mtu (tcpAtMtu one.host mtu) log events →
      I (tcpAtMtu one.host mtu) log → I (tcpAtMtu two.host mtu) (log ++ more))
    (start : I (tcpAtMtu ss.tcp.host mtu) log) : ∃ log, I (tcpAtMtu after.tcp.host mtu) log := by
  suffices ∃ log events, TcpTop.TcpRel Mem p.storage.tcpLayer config key cookieKey mtu (tcpAtMtu after.tcp.host mtu) log
      events ∧ I (tcpAtMtu after.tcp.host mtu) log from this.imp fun _ ⟨_, _, held⟩ => held
  induction steps with
  | refl => exact ⟨log, events, rel, start⟩
  | tail _ step ih =>
    obtain ⟨_, _, rel, held⟩ := ih
    obtain ⟨_, grew⟩ := step.grew (mtu := mtu)
    obtain ⟨_, _, grown, ran⟩ := id grew
    obtain ⟨_, there, _⟩ := ran.1.stepped (grown.related rel)
    exact ⟨_, _, there, keeps grew rel held⟩

theorem ListenerSteps.nameKept (named : tcpNameId nm ∈ names (toHostLog (project log))) :
    TcpTop.NameKept Mem ss.tcp.host after.tcp.host nm :=
  have ⟨_, _, kept⟩ := steps.along rel
    (I := fun host log => tcpNameId nm ∈ names (toHostLog (project log)) ∧ TcpTop.NameKept Mem ss.tcp.host host nm)
    (fun grew rel ⟨named, kept⟩ => ⟨named_append named, kept.trans (grew.nameKept rel named)⟩) ⟨named, .refl _⟩
  kept

/-- A dial without a number has none after them. -/
theorem ListenerSteps.unnumbered (marked : TcpTop.DialsMarked Mem (tcpAtMtu ss.tcp.host mtu))
    {pair : Lookup.Pair AddressesRoutes.Address} (on : TcpTop.DialTo log nm pair)
    (clock : TcpTop.DialClock Mem (tcpAtMtu ss.tcp.host mtu) nm none) :
    TcpTop.DialClock Mem (tcpAtMtu after.tcp.host mtu) nm none :=
  have ⟨_, _, _, clock⟩ := steps.along rel
    (I := fun host log => TcpTop.DialsMarked Mem host ∧ TcpTop.DialTo log nm pair ∧ TcpTop.DialClock Mem host nm none)
    (fun grew rel ⟨marked, on, clock⟩ => ⟨grew.marked rel marked, on.append, grew.unnumbered rel marked on clock⟩)
    ⟨marked, on, clock⟩
  clock

end Steps

end StackGlue.Poll
