import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Wake.TextStood

/-! # Text that waited through a step of the model

`PublicTextStood m host next steps`: the TCP host went from `host` at the model `m` to `next` while its log grew by
`steps`, and text that waited all along still counts its wait from where it did (`TcpTop.TextStood`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem tcpAtMtu_self {TM B G C O : Type} {host : fictionet_layer_tcp.Tcp TM B G C O} {mtu : U32}
    (has : host.device_mtu = mtu) : tcpAtMtu host mtu = host := by rw [tcpAtMtu, ← has]

theorem PublicSynced.tcp_at_mtu {state : p.State} {m : PublicModel p} (synced : PublicSynced p state m) :
    tcpAtMtu state.sockets.tcp.host m.base.mtu = state.sockets.tcp.host := tcpAtMtu_self synced.1

abbrev PublicTextStood (m : PublicModel p) (host next : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O)
    (steps : List TcpLayerTopJoin.TcpSettleEv) : Prop :=
  TcpTop.TextStood p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
    m.base.cookieKey m.base.mtu (tcpAtMtu host m.base.mtu) m.tcpLog (tcpAtMtu next m.base.mtu) (m.tcpLog ++ steps)

variable {m mid : PublicModel p} {host next : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O}
  {steps more : List TcpLayerTopJoin.TcpSettleEv}

/-- The TCP host stays as it was. -/
theorem PublicTextStood.same (same : next = host) : PublicTextStood m host next steps := by
  subst same
  exact .later .refl steps

/-- The TCP host is given another time in microseconds. -/
theorem PublicTextStood.clocked (micros : U64) : PublicTextStood m host { host with micros } [] := by
  rw [PublicTextStood, List.append_nil]
  exact .of_call (fun _ timed => timed) fun _ _ from_ => from_

/-- Between two hosts that have the interface's device MTU. -/
theorem PublicTextStood.of_synced {state : p.State} (synced : PublicSynced p state m)
    (mtu : next.device_mtu = m.base.mtu)
    (stood : TcpTop.TextStood p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey
      m.base.cookieKey m.base.mtu state.sockets.tcp.host m.tcpLog next (m.tcpLog ++ steps)) :
    PublicTextStood m state.sockets.tcp.host next steps := by
  rwa [PublicTextStood, synced.tcp_at_mtu, tcpAtMtu_self mtu]

theorem PublicTextStood.trans {table : p.TcpTable} (first : PublicTextStood m host table.host steps)
    (base : mid.base = m.base) (log : mid.tcpLog = m.tcpLog ++ steps) (reached : PublicTcpReached p table mid)
    (last : PublicTextStood mid table.host next more) : PublicTextStood m host next (steps ++ more) := by
  unfold PublicTcpReached at reached
  unfold PublicTextStood at last
  rw [base, log] at reached last
  rw [PublicTextStood, ← List.append_assoc]
  exact TcpTop.TextStood.trans first reached.1 last

end StackGlue.Poll
