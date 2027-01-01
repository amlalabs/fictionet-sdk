import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import FictionetLayerTcp.Groups.stream_Tcp_row_takes_send

/-! # `Tcp::row_takes_send`: whether a place takes a SEND now

RFC 9293 3.10.2: a SEND in SYN-SENT and SYN-RECEIVED is queued until the connection is established,
one in ESTABLISHED and CLOSE-WAIT goes out, and one after the CLOSE or in any other state is refused.
No other proof unfolds the call. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws bufLaw)

set_option autoImplicit false

namespace TcpTop

/-- The row takes a SEND: it is open or opening, its user made no CLOSE, and there is a sequence
number for every octet its buffer can hold. -/
structure TakesSend {B E : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful bR bM) (row : conn.Conn B E) : Prop where
  state : row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived ∨
    row.incarnation.state = .Established ∨ row.incarnation.state = .CloseWait
  fin : row.incarnation.send.fin = .None
  sequence : row.incarnation.send.una.val + row.send_buffer.size.val + 4 + seq.CYCLE.val <
    seq.LIMIT.val

/-- The call returns, and says yes exactly of a place with a row that takes a SEND. -/
theorem row_takes_send_iff {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {slot : Usize} {found : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows slot = ok found) :
    ∃ takes, stream.Tcp.row_takes_send mem s slot = ok takes ∧
      (takes = true ↔ ∃ row, found = some row ∧ TakesSend (bufLaw laws) row) := by
  unfold stream.Tcp.row_takes_send
  rw [read, Std.bind_ok]
  cases found with
  | none => exact ⟨false, rfl, by simp⟩
  | some row =>
    obtain ⟨refusal, refused, accepts, -⟩ := TcpLayerTopDataUser.user_send_refusal_spec row
    obtain ⟨past, limit, within⟩ := TcpLayerTopDataUser.user_send_past_limit_spec (bR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (bM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
    have both : TakesSend (bufLaw laws) row ↔ refusal = none ∧ past = false := by
      rw [accepts, within]
      exact ⟨fun ⟨state, fin, sequence⟩ => ⟨⟨fin, state⟩, sequence⟩,
        fun ⟨⟨fin, state⟩, sequence⟩ => ⟨state, fin, sequence⟩⟩
    simp only [refused, limit, Std.bind_ok]
    exact ⟨_, rfl, by cases refusal <;> cases past <;> simp [both, core.option.Option.is_none]⟩

end TcpTop
