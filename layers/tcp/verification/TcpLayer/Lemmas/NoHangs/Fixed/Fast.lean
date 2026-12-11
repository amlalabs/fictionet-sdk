import TcpLayer.Lemmas.NoHangs.Fixed.Frame
import TcpLayer.Effect.Tcp.TakeFast
import TcpLayer.Effect.Tcp.TakeFastAckState
import TcpLayer.Effect.SendStore.Arrive.AckOfSyn
import TcpLayer.Effect.SendStore.Arrive.AdvanceUna
import TcpLayer.Effect.SendStore.Arrive.AfterAck
import TcpLayer.Effect.SendStore.Arrive.TakeWindow
import TcpLayer.Effect.SendStore.Arrive.TextTaken
import TcpLayer.Effect.SendStore.Arrive.UpdateWindowScaled

/-! # The header-predicted path keeps the arena counts

`take_fast` and `take_fast_ack_state` read one row through `row_mut` and
write it back, or nothing where they read nothing; they write no owed
arena. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

theorem take_fast_ack_state_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at' : Usize} {bytes : Slice U8} {now : U64} {o : Option Arrived}
    (h : Tcp.take_fast_ack_state mem s at' bytes now = ok (o, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.take_fast_ack_state_eq] at h
  fixed_walk

theorem take_fast_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {bytes : Slice U8} {seq_wire ack_wire w3 w4 : U32} {data_offset header_len : Usize}
    {flags : U8} {window : U16} {now : U64} {o : Option Arrived}
    (h : Tcp.take_fast mem s at' bytes seq_wire ack_wire w3 w4 data_offset header_len flags window
      now = ok (o, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.take_fast_eq] at h
  fixed_walk_with (refine take_fast_ack_state_fixed laws h ?_; fixed_close)

end TcpLayerNoHangs
