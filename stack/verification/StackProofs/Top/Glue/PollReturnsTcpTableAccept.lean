import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpNamed
import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollPublicNetAcceptCases

/-! # `accept` keeps the TCP table ready

Each arm of `accept` is `add_tcp`, `set_options`, `listen` and `remove_tcp` on the fresh row, or
`listen` on the listener's own row, or nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
  tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
variable (tcpRows : RowsLawful
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
include tcpEntries tcpRows

/-- A fresh row keeps the TCP table ready. -/
theorem TcpTableReady.listen_fresh {ss after : Socks} {endpoint options result}
    (ready : TcpTableReady tcp ss.tcp) (arm : ListenFreshRun tcp udp ss endpoint options result after) :
    TcpTableReady tcp after.tcp := by
  cases arm with
  | full add => exact ready.add_tcp tcpEntries add
  | listening add set listen =>
    have tag := StackEffect.add_tcp_tagged tcpEntries add
    exact ((ready.add_tcp tcpEntries add).call tag (tcp_set_options_kept tcpEntries set)).call tag
      (tcp_listen_kept tcpEntries listen)
  | listenRefused add set listen _ remove =>
    have tag := StackEffect.add_tcp_tagged tcpEntries add
    exact TcpTableReady.remove_tcp tcpEntries tcpRows
      (((ready.add_tcp tcpEntries add).call tag (tcp_set_options_kept tcpEntries set)).call tag
        (tcp_listen_kept tcpEntries listen)) tag remove
  | optionsRefused add set _ remove =>
    have tag := StackEffect.add_tcp_tagged tcpEntries add
    exact TcpTableReady.remove_tcp tcpEntries tcpRows
      ((ready.add_tcp tcpEntries add).call tag (tcp_set_options_kept tcpEntries set)) tag remove

/-- `accept` with a listener whose row, if any, has a tag other than 0 keeps the TCP table ready. -/
theorem TcpTableReady.accept {ss after : Socks} {listener : sockets.listener.Listening} {answer kept}
    (ready : TcpTableReady tcp ss.tcp) (minted : ∀ h, listener.row = some h → h.tag ≠ 0#u64)
    (run : sockets.listener.SocketSet.accept tcp udp ss listener = ok (answer, after, kept)) :
    TcpTableReady tcp after.tcp := by
  cases accept_run run with
  | unarmed _ arm => exact ready.listen_fresh tcpEntries tcpRows arm
  | unarmedRefused _ arm => exact ready.listen_fresh tcpEntries tcpRows arm
  | stale => exact ready
  | pending => exact ready
  | relisten row _ _ _ listen => exact ready.call (minted _ row) (tcp_listen_kept tcpEntries listen)
  | relistenRefused row _ _ _ listen _ => exact ready.call (minted _ row) (tcp_listen_kept tcpEntries listen)
  | handover _ _ _ _ arm => exact ready.listen_fresh tcpEntries tcpRows arm

#print axioms TcpTableReady.accept

end StackGlue.Poll
