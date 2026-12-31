import StackProofs.Top.Glue.PollTcpHostRanNames
import StackProofs.Top.Glue.PollTcpListenerGrew
import TcpLayer.Top.Calls.ListenersGrown

/-! # The numbers of the connections of listeners through a call on a listener

A row that such a call adds is closed, and its host calls take no SYN. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (LayerEvSettle TcpSettleEv)
open TcpProtoSpec.HostCalls (TcpHostConfig)
open TcpProtoSpec
open TcpTop (ListenersNumbered TcpRel)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {ss after : p.Sockets} {known : sockets.TcpHandle → Prop} {mtu : U32} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {log : List TcpSettleEv} {events : List LayerEvSettle}
  {micros : Nat → U64}

local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

/-- `log` is that before the call. -/
theorem ListenerSteps.numbered (steps : ListenerSteps p.tcp p.udp known ss after)
    (rel : TcpRel Mem p.storage.tcpLayer config key cookieKey mtu (tcpAtMtu ss.tcp.host mtu) log events)
    (numbered : ListenersNumbered Mem config key cookieKey mtu micros (tcpAtMtu ss.tcp.host mtu) log) :
    ListenersNumbered Mem config key cookieKey mtu micros (tcpAtMtu after.tcp.host mtu) log := by
  refine (steps.along rel (I := fun host _ => ListenersNumbered Mem config key cookieKey mtu micros host log)
    ?_ numbered).choose_spec
  rintro one two _ _ _ _ ⟨_, _, grown, ran⟩ rel numbered
  have later := grown.related rel
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  have numbered := numbered.grown p.storage.tcpLayer (TcpTop.rows_counted rel) longer without
  rw [grown.host] at later
  rw [TcpTableRanCalls, grown.host] at ran
  exact numbered.kept (ran.1.listenersKept later)

end StackGlue.Poll
