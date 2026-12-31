import StackProofs.Effect.AddTcp
import StackProofs.Top.Glue.PollPublicNetListenerHandles

/-! # A row that is taken again

The handle of the socket that had the row is stale once `add_tcp` gave the row to a new one: the new tag is made of the
next generation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the empty entry holds: no connection, no listening address, no report, no room, no socket
that follows, and the settings of a new socket. -/
theorem tcpEntry_empty_fields :
    sockets.TcpEntry.EMPTY.opened = none ∧
    sockets.TcpEntry.EMPTY.listen = { address := none, port := 0#u16 } ∧
    sockets.TcpEntry.EMPTY.icmp = none ∧ sockets.TcpEntry.EMPTY.abandoned = 0#u64 ∧
    sockets.TcpEntry.EMPTY.room = 0#usize ∧ sockets.TcpEntry.EMPTY.next = none ∧
    sockets.TcpEntry.EMPTY.settings.ack_delay_ms = 10#u64 ∧
    sockets.TcpEntry.EMPTY.settings.timestamps = false ∧ sockets.TcpEntry.EMPTY.settings.nagle = true ∧
    sockets.TcpEntry.EMPTY.settings.hop_limit = none ∧ sockets.TcpEntry.EMPTY.settings.tos = 0#u8 ∧
    sockets.TcpEntry.EMPTY.settings.algorithm = .Reno ∧
    sockets.TcpEntry.EMPTY.settings.user_timeout_us.val = U64.max ∧
    sockets.TcpEntry.EMPTY.settings.keep_alive_ms.val = U64.max := by
  unfold sockets.TcpEntry.EMPTY sockets.tcp.Settings.NEW sockets.tcp.Settings.OPENED
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    (simp only [sockets.tcp.FAR]; simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl)

/-- `old` names no row after `h` took the one it had. -/
theorem _root_.StackEffect.TcpRowTaken.fresh {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {before after : sockets.tcp.TcpSockets TM TE B G C O} {h old : sockets.TcpHandle} {entries final was generation}
    (taken : StackEffect.TcpRowTaken tcp before after h entries final was generation)
    (oldTag : sockets.tag_of after.set was.generation = ok old.tag) (same : h.row = old.row) :
    h.tag ≠ old.tag ∧ sockets.tcp.TcpSockets.row_of tcp after h = ok (.Ok (UScalar.cast .Usize h.row)) ∧
      sockets.tcp.TcpSockets.row_of tcp after old = ok (.Err ()) ∧
      sockets.tcp.TcpSockets.status tcp after old = ok (.Err ()) := by
  have tag : h.tag ≠ old.tag := tag_of_inj taken.tagged oldTag fun is => by
    have := taken.grown
    rw [is] at this
    omega
  have stale : sockets.tcp.TcpSockets.row_of tcp after old = ok (.Err ()) :=
    tcpSockets_row_of_err_of_ne taken.left fun _ here => by
      cases (same ▸ taken.now).symm.trans here
      exact tag
  exact ⟨tag, tcpSockets_row_of_ok_iff.mpr ⟨final, _, taken.left, rfl, taken.now, rfl⟩, stale,
    tcpSockets_status_err_of_row_of_err stale⟩

end StackGlue.Poll
