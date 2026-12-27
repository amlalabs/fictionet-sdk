import TcpLayer.Top.Join.ResolutionHost.ConnWaiter
import TcpLayer.Top.Join.RowsKept

/-! # The row after a RECEIVE took octets from it -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- The row is held as it was, and the start of its receive ring moved up by no more than was taken. -/
theorem HeldStill.of_consume {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {old row : conn.Conn B E} {count : Usize} (consumed : user.Conn.consume iR iM eR eM old count = ok row) :
    HeldStill old row ∧ row.recv_buffer.start.val ≤ old.recv_buffer.start.val + count.val := by
  obtain ⟨_, moved, kept⟩ := TcpEffect.consume_keeps_waiter consumed
  have same := SameHolder.of_waiter kept
  exact ⟨{ same with }, same.front.trans moved⟩

end TcpLayerTopJoin
