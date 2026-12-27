import FictionetLayerTcp.Groups.user_invalid_remote
import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Effect.User.Release
import FictionetLayerTcp.Groups.Tcp_host_call
import FictionetLayerTcp.Groups.Tcp_host_open_active

/-! # `Tcp::host_call`, the one place proofs read it

Every call of the application on the host (RFC 9293 sections 3.9.1.1 to
3.9.1.6 and per-connection settings). SEND and RECEIVE are made in place:
the caller writes the octets it sends into `send_room` and reads the octets
it receives in `readable`, then says how many. The calls that move data stay
inline; the others go out of line.

`Tcp.host_call_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.host_call`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::host_call` as the translation writes it. -/
theorem Tcp.host_call_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (now : Std.U64) (call : fictionet_interface_streams.tcp.TcpHostCall) :
    fictionet_layer_tcp.Tcp.host_call memoryMemoryInst self now call =
      ((do
      let (now1, self1) ← Tcp.step_clock memoryMemoryInst self now
      match call with
      | fictionet_interface_streams.tcp.TcpHostCall.OpenActive row local_address
        local_port remote_address remote_port =>
        Tcp.host_open_active memoryMemoryInst self1 now1 row (local_address, local_port)
          (remote_address, remote_port) self.device_mtu
      | fictionet_interface_streams.tcp.TcpHostCall.OpenPassive row local_port
        bound =>
        Tcp.host_open_passive memoryMemoryInst self1 row local_port bound
      | fictionet_interface_streams.tcp.TcpHostCall.SendWritten «name» count
        urgent =>
        Tcp.host_send memoryMemoryInst self1 now1 «name» count urgent
      | fictionet_interface_streams.tcp.TcpHostCall.ReceiveRead «name» count =>
        Tcp.host_receive memoryMemoryInst self1 now1 «name» count
      | fictionet_interface_streams.tcp.TcpHostCall.Close «name» =>
        Tcp.host_close memoryMemoryInst self1 now1 «name»
      | fictionet_interface_streams.tcp.TcpHostCall.Release «name» =>
        Tcp.host_release memoryMemoryInst self1 now1 «name»
      | fictionet_interface_streams.tcp.TcpHostCall.Abort «name» =>
        Tcp.host_abort memoryMemoryInst self1 now1 «name»
      | fictionet_interface_streams.tcp.TcpHostCall.Status «name» =>
        let tha ← Tcp.host_status memoryMemoryInst self1 «name»
        ok (tha, self1)
      | fictionet_interface_streams.tcp.TcpHostCall.Set «name» setting =>
        Tcp.host_set memoryMemoryInst self1 now1 «name» setting
      ) : Result (fictionet_interface_streams.tcp.TcpHostAnswer × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

/-- Application release looks up the owned name before updating its row. -/
theorem Tcp.host_release_eq
    {M B E R O : Type} (mem : memory.Memory M B E R O) (tcp : Tcp M B E R O)
    (now : U64) (slot : fictionet_interface_streams.tcp.TcpName) :
    fictionet_layer_tcp.Tcp.host_release mem tcp now slot = (do
      let (row, restore) ← stream.Tcp.named_mut mem tcp slot
      match row with
      | none => ok (.Refused .ConnectionDoesNotExist, restore none)
      | some row =>
        let closed ← user.Conn.release_application mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row now
        let next := restore (some closed)
        ok (.Taken, { next with reports_owed := next.reports_owed || closed.reports.pending })) := rfl

/-- The accepted release uses the row and result of the ordinary CLOSE. -/
theorem Tcp.host_release_of_close
    {M B E R O : Type} {mem : memory.Memory M B E R O} {tcp : Tcp M B E R O}
    {now : U64} {slot : fictionet_interface_streams.tcp.TcpName}
    {row closed : conn.Conn B E} {back : Option (conn.Conn B E) → Tcp M B E R O} {answer}
    (named : stream.Tcp.named_mut mem tcp slot = ok (some row, back))
    (close : user.Conn.close mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      { row with now := if now > row.now then now else row.now } = ok (answer, closed)) :
    fictionet_layer_tcp.Tcp.host_release mem tcp now slot =
      let released := releasedRow closed
      let next := back (some released)
      ok (.Taken, { next with reports_owed := next.reports_owed || released.reports.pending }) := by
  have owned := (named_mut_live named).2.2
  rw [Tcp.host_release_eq, named, bind_ok, uncurry_apply_pair]
  simp only [release_application_of_close _ _ _ _ owned close, bind_ok]

end TcpEffect
