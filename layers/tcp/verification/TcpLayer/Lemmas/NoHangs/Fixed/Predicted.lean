import TcpLayer.Lemmas.NoHangs.Fixed.Frame
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.RowKept.Arrive.AckOfSyn
import TcpLayer.Effect.RowKept.Arrive.AdvanceUna
import TcpLayer.Effect.RowKept.Arrive.AfterAck
import TcpLayer.Effect.RowKept.Arrive.TakeWindow
import TcpLayer.Effect.RowKept.Arrive.TextTaken
import TcpLayer.Effect.RowKept.Arrive.UpdateWindowScaled

/-! # The header-predicted path keeps the arena counts

`take_predicted` and `take_predicted_state_ack` read one row through `row_mut` and
write it back, or nothing where they read nothing; they write no owed
arena. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

theorem take_predicted_state_ack_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at' : Usize} {bytes : Slice U8} {now : U64} {o : Option Arrived}
    (h : Tcp.take_predicted_state_ack mem s at' bytes now = ok (o, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  have kept : ∀ {row X : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at' =
        ok (some row, back) → X.send_buffer.storage = row.send_buffer.storage →
      Fixed mem s₁ (TcpEffect.predictedHost s back X) := by
    intro row X back row_some hs
    unfold TcpEffect.predictedHost
    split <;> exact hq.of_frame (count_some laws row_some _) rfl (ticks_some laws row_some hs)
  have opened : ∀ {rowNow row1 : conn.Conn Bf Rn} {seqWire : U32} {window : U16} {ack : U64},
      TcpEffect.PredictedOpened mem rowNow seqWire window ack row1 →
      row1.send_buffer.storage = rowNow.send_buffer.storage := by
    intro _ _ _ _ _ o
    cases o with
    | ackOfSyn _ _ run => exact (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.ack_of_syn» run).storage
    | kept _ => rfl
  cases (TcpEffect.Tcp.take_predicted_state_ack_effect mem s at' bytes now _).mp h with
  | short _ => exact hq
  | no_row _ _ row_none =>
    exact hq.of_frame (count_none laws row_none) rfl (ticks_none laws row_none)
  | declined _ _ row_some =>
    exact hq.of_frame (count_some laws row_some _) rfl (ticks_some laws row_some rfl)
  | options_bad _ _ row_some =>
    exact hq.of_frame (count_some laws row_some _) rfl (ticks_some laws row_some rfl)
  | ack_outside _ _ row_some =>
    exact hq.of_frame (count_some laws row_some _) rfl (ticks_some laws row_some rfl)
  | bad_sum _ _ row_some =>
    exact hq.of_frame (count_some laws row_some _) rfl (ticks_some laws row_some rfl)
  | taken_go _ _ row_some _ _ _ _ _ _ _ _ _ _ o _ advance_ok window_ok after_ok =>
    refine kept row_some ?_
    have h4 := (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.after_ack» after_ok).storage
    have h3 := (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.take_window» window_ok).storage
    have h2 := (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.advance_una» advance_ok).storage
    have h1 := opened o
    unfold TcpLayerTopDataGeneralPredictedAckState.owedAfter TcpLayerTopDataGeneralPredictedSpec.tsAfter
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      exact h4.trans (h3.trans (h2.trans h1))
  | taken_other _ _ row_some _ _ _ _ _ _ _ _ _ _ o _ advance_ok window_ok after_ok =>
    refine kept row_some ?_
    have h4 := (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.after_ack» after_ok).storage
    have h3 := (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.take_window» window_ok).storage
    have h2 := (TcpRowKept.«fictionet_layer_tcp.arrive.Conn.advance_una» advance_ok).storage
    have h1 := opened o
    exact h4.trans (h3.trans (h2.trans h1))

theorem take_predicted_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {bytes : Slice U8} {seq_wire ack_wire w3 w4 : U32} {data_offset header_len : Usize}
    {flags : U8} {window : U16} {now : U64} {o : Option Arrived}
    (h : Tcp.take_predicted mem s at' bytes seq_wire ack_wire w3 w4 data_offset header_len flags window
      now = ok (o, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.take_predicted_eq] at h
  fixed_walk_with (refine take_predicted_state_ack_fixed laws h ?_; fixed_close)

end TcpLayerNoHangs
