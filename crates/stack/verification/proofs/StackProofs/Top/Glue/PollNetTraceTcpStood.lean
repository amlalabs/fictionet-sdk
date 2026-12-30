import StackProofs.Top.Glue.PollNetTraceTextStood
import TcpLayer.Top.Calls.ListenersStood

/-! # What stands of TCP through a step of a poll

`PublicTcpStood m host next steps`: the TCP host went from `host` at the model `m` to `next` while its log grew by `steps`. Text that
waited all along counts its wait as before (`PublicTextStood`), and what `TcpTop.ListenersNumbered` says of the numbers of the
connections of listeners goes on (`TcpTop.ListenersStood`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

structure PublicTcpStood (m : PublicModel p) (host next : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O)
    (steps : List TcpLayerTopJoin.TcpSettleEv) : Prop where
  texts : PublicTextStood m host next steps
  listeners : TcpTop.ListenersStood p.tcp.fictionet_layer_tcpmemoryMemoryInst m.base.tcpCfg m.base.tcpKey m.base.cookieKey m.base.mtu
    host m.tcpLog next (m.tcpLog ++ steps)

variable {m mid : PublicModel p} {host next : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
  {steps more : List TcpLayerTopJoin.TcpSettleEv}

/-- The TCP host stays as it was. -/
theorem PublicTcpStood.same (same : next = host) : PublicTcpStood m host next [] :=
  ⟨.same same, by subst same; rw [List.append_nil]; exact fun _ _ _ => id⟩

/-- The TCP host is given another time in microseconds. -/
theorem PublicTcpStood.clocked (micros : U64) : PublicTcpStood m host { host with micros } [] :=
  ⟨.clocked micros, by rw [List.append_nil]; exact fun _ _ _ numbered => ⟨numbered.rows, numbered.sent⟩⟩

/-- From a host at the interface's device MTU to one that has it. -/
theorem PublicTcpStood.since (mtu : next.device_mtu = m.base.mtu)
    (texts : TcpTop.TextStood p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu (tcpAtMtu host m.base.mtu) m.tcpLog next (m.tcpLog ++ steps))
    {events : List TcpLayerTopJoin.LayerEvSettle}
    (listeners : TcpTop.ListenersStand p.tcp.fictionet_layer_tcpmemoryMemoryInst m.base.tcpCfg m.base.tcpKey m.base.cookieKey
      m.base.mtu (tcpAtMtu host m.base.mtu) m.tcpLog next (m.tcpLog ++ steps) events) : PublicTcpStood m host next steps :=
  ⟨by rwa [PublicTextStood, tcpAtMtu_self mtu], fun plain micros shown numbered =>
    listeners.stood plain micros shown ⟨numbered.rows, numbered.sent⟩⟩

/-- Two steps, the second at the clock that the first left. -/
theorem PublicTcpStood.trans {table : p.TcpTable} (first : PublicTcpStood m host table.host steps)
    (base : mid.base = m.base) (log : mid.tcpLog = m.tcpLog ++ steps) (reached : PublicTcpReached p table mid)
    (micros : next.micros = table.host.micros) (last : PublicTcpStood mid table.host next more) :
    PublicTcpStood m host next (steps ++ more) := by
  refine ⟨first.texts.trans base log reached last.texts, ?_⟩
  have last := last.listeners
  rw [base, log] at last
  rw [← List.append_assoc]
  exact first.listeners.trans micros last

end StackGlue.Poll
