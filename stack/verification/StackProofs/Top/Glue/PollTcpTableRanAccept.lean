import StackProofs.Top.Glue.PollTcpTableRanOpen
import StackProofs.Top.Glue.PollTcpTableRanClose
import StackProofs.Top.Glue.PollPublicNetAcceptCases

/-! # `accept` as host calls

`accept` changes the TCP table alone. Its reads (`status`, and `peek` on a CLOSED row) change
nothing; a second `listen` on the row, or a fresh row (`add_tcp`, `set_options`, `listen`, and
`remove_tcp` after a refusal), are the host calls of those calls. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {mtu : U32}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Two calls that each change the TCP table alone change it alone. -/
theorem socks_tcp_only_trans {a b c : Socks} (ab : b = { a with tcp := b.tcp })
    (bc : c = { b with tcp := c.tcp }) : c = { a with tcp := c.tcp } := by
  rw [bc]; rw [ab]

/-- A run of `listen_fresh` is host calls on the TCP table, and changes it alone. -/
theorem ListenFreshRun.ran {laws : _} (law : RowsLawful TcpRows) {ss ss' : Socks}
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {result : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    (arm : ListenFreshRun tcp udp ss endpoint options result ss') :
    TcpTableRan tcp laws mtu (fun _ => True) ss.tcp ss'.tcp ∧ ss' = { ss with tcp := ss'.tcp } := by
  cases arm with
  | full add => exact ⟨public_tcp_add_ran add, tcp_add_only add⟩
  | listening add set listen =>
    exact ⟨((public_tcp_add_ran add).trans (public_tcp_set_options_ran set)).trans
      (public_tcp_listen_ran law (fun _ _ => trivial) listen), socks_tcp_only_trans (tcp_add_only add) rfl⟩
  | listenRefused add set listen _ remove =>
    exact ⟨(((public_tcp_add_ran add).trans (public_tcp_set_options_ran set)).trans
      (public_tcp_listen_ran law (fun _ _ => trivial) listen)).trans (public_tcp_remove_ran law remove),
      socks_tcp_only_trans (socks_tcp_only_trans (tcp_add_only add) rfl) (tcp_remove_only remove)⟩
  | optionsRefused add set _ remove =>
    exact ⟨((public_tcp_add_ran add).trans (public_tcp_set_options_ran set)).trans
      (public_tcp_remove_ran law remove),
      socks_tcp_only_trans (socks_tcp_only_trans (tcp_add_only add) rfl) (tcp_remove_only remove)⟩

/-- `listen_fresh` is host calls on the TCP table, and changes it alone. -/
theorem tcp_listen_fresh_ran {laws : _} (law : RowsLawful TcpRows) {ss ss' : Socks}
    {endpoint : sockets.ListenEndpoint} {options : sockets.tcp.TcpOptions}
    {result : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    (run : sockets.listener.SocketSet.listen_fresh tcp udp ss endpoint options = ok (result, ss')) :
    TcpTableRan tcp laws mtu (fun _ => True) ss.tcp ss'.tcp ∧ ss' = { ss with tcp := ss'.tcp } :=
  (listen_fresh_run run).ran law

/-- `accept` is host calls on the TCP table, and changes it alone. -/
theorem public_tcp_accept_ran {laws : _} (law : RowsLawful TcpRows) {ss ss' : Socks}
    {listener kept : sockets.listener.Listening}
    {answer : core.result.Result (Option sockets.TcpHandle) sockets.listener.AcceptError}
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, ss', kept)) :
    TcpTableRan tcp laws mtu (fun _ => True) ss.tcp ss'.tcp ∧ ss' = { ss with tcp := ss'.tcp } := by
  cases accept_run run with
  | unarmed _ arm => exact arm.ran law
  | unarmedRefused _ arm => exact arm.ran law
  | stale => exact ⟨.refl _, rfl⟩
  | pending => exact ⟨.refl _, rfl⟩
  | relisten _ _ _ _ listen => exact ⟨public_tcp_listen_ran law (fun _ _ => trivial) listen, rfl⟩
  | relistenRefused _ _ _ _ listen _ => exact ⟨public_tcp_listen_ran law (fun _ _ => trivial) listen, rfl⟩
  | handover _ _ _ _ arm => exact arm.ran law

#print axioms tcp_listen_fresh_ran
#print axioms public_tcp_accept_ran

end StackGlue.Poll
