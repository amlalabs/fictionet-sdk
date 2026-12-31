import StackProofs.Top.Glue.PollNetTraceFrame
import StackProofs.Top.Glue.PollNetTraceTextStood
import StackProofs.Top.Glue.PollTcpTableGrown
import TcpLayer.Top.Calls.DialsGrown
import TcpLayer.Top.Wake.TextGrown

/-! # A reached state after its TCP table grew -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (TcpTableGrown)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {larger : p.TcpTable} {more : Bool}

theorem PublicTcpReached.grown (reached : PublicTcpReached p before.sockets.tcp m)
    (grown : TcpTableGrown p.tcp before.sockets.tcp larger more) : PublicTcpReached p larger m := by
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  unfold PublicTcpReached at reached ⊢
  rw [grown.host]
  exact ⟨reached.1.grown (s := tcpAtMtu before.sockets.tcp.host m.base.mtu) longer without, reached.2.1, reached.2.2.1,
    reached.2.2.2.grown (s := tcpAtMtu before.sockets.tcp.host m.base.mtu) longer without reached.1⟩

theorem PublicReached.grown (reached : PublicReached p before m)
    (grown : TcpTableGrown p.tcp before.sockets.tcp larger more) : PublicReached p (before.withTcp larger) m where
  lower := reached.lower
  tcp := reached.tcp.grown grown
  udp := reached.udp.withTcp larger
  crossed := reached.crossed
  synced := reached.synced.imp_left (·.withTcp (congrArg (·.device_mtu) grown.host))
  linkLeft := reached.linkLeft

theorem PublicReached.grown_texts (reached : PublicReached p before m)
    (grown : TcpTableGrown p.tcp before.sockets.tcp larger more) :
    PublicTextStood m before.sockets.tcp.host larger.host [] := by
  obtain ⟨_, -, longer, without⟩ := grown.storage.rows
  rw [PublicTextStood, List.append_nil, grown.host]
  exact .grown (s := tcpAtMtu before.sockets.tcp.host m.base.mtu) reached.tcp.1 longer without

end StackGlue.Poll
