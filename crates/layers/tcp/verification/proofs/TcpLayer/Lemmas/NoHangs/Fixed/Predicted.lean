import TcpLayer.Lemmas.NoHangs.Fixed.HostKept
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedDeclined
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

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {s₁ : Tcp M Bf Rn Rw Ow}

/-- The options leave the terms agreed. -/
private theorem options_agreed {row : conn.Conn Bf Rn} {bytes : Slice U8} {offset : Usize} {flags : U8} {a : conn.Agreed}
    {pass : Bool} {sum : U64} {stamps : Option (U32 × U32)}
    (options : TcpEffect.PredictedOptions mem row bytes offset flags a pass sum stamps) : a = row.incarnation.agreed := by
  cases options <;> rfl

theorem take_predicted_state_ack_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at' : Usize} {bytes : Slice U8} {now : U64} {o : Option Arrived}
    (h : Tcp.take_predicted_state_ack mem s at' bytes now = ok (o, s')) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  have kept : ∀ {row X : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at' =
        ok (some row, back) → TcpRowKept.RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst (callSeat scope s₁ s) X row →
      HostKept mem scope s₁ (TcpEffect.predictedHost s back X) := by
    intro row X back row_some hs
    unfold TcpEffect.predictedHost
    split <;> exact hq.of_frame (.some laws row_some hs)
  have opened : ∀ {rowNow row1 : conn.Conn Bf Rn} {seqWire : U32} {window : U16} {ack : U64},
      TcpEffect.PredictedOpened mem rowNow seqWire window ack row1 →
      TcpRowKept.RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst (callSeat scope s₁ s) row1 rowNow ∧
        row1.incarnation.send.una = rowNow.incarnation.send.una := by
    intro _ _ _ _ _ o
    cases o with
    | ackOfSyn _ _ run =>
      refine ⟨TcpRowKept.«fictionet_layer_tcp.arrive.Conn.ack_of_syn» run, ?_⟩
      cases (TcpEffect.ack_of_syn_effect _ _ _ _ _ _ _ _ _).mp run <;> rename_i refreshed <;>
        obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ refreshed <;> rfl
    | kept _ => exact ⟨.same rfl rfl rfl, rfl⟩
  cases (TcpEffect.Tcp.take_predicted_state_ack_effect mem s at' bytes now _).mp h with
  | short _ => exact hq
  | no_row _ _ row_none =>
    exact hq.of_frame (.none laws row_none)
  | declined _ _ row_some =>
    exact hq.of_frame (.some laws row_some (.same rfl rfl rfl))
  | options_bad _ _ row_some _ _ _ options =>
    obtain rfl := options_agreed options
    exact hq.of_frame (.some laws row_some (.same rfl rfl rfl))
  | ack_outside _ _ row_some _ _ _ options =>
    obtain rfl := options_agreed options
    exact hq.of_frame (.some laws row_some (.same rfl rfl rfl))
  | bad_sum _ _ row_some _ _ _ options =>
    obtain rfl := options_agreed options
    exact hq.of_frame (.some laws row_some (.same rfl rfl rfl))
  | taken_go _ _ row_some _ _ _ options _ inside _ _ _ _ o _ advance_ok window_ok after_ok =>
    obtain rfl := options_agreed options
    refine kept row_some ?_
    have h4 := TcpRowKept.«fictionet_layer_tcp.arrive.Conn.after_ack» (seat := callSeat scope s₁ s) after_ok
    have h3 := TcpRowKept.«fictionet_layer_tcp.arrive.Conn.take_window» (seat := callSeat scope s₁ s) window_ok
    have h2 := TcpRowKept.«fictionet_layer_tcp.arrive.Conn.advance_una» (seat := callSeat scope s₁ s) advance_ok
      ((opened o).2 ▸ inside.1)
    have all := h4.trans (h3.trans (h2.trans ((opened o).1.written rfl rfl rfl)))
    unfold TcpLayerTopDataGeneralPredictedAckState.owedAfter TcpLayerTopDataGeneralPredictedSpec.tsAfter
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      (refine .written (all.from_written ?_ ?_ ?_) ?_ ?_ ?_ <;> rfl)
  | taken_other _ _ row_some _ _ _ options _ inside _ _ _ _ o _ advance_ok window_ok after_ok =>
    obtain rfl := options_agreed options
    refine kept row_some ?_
    have h4 := TcpRowKept.«fictionet_layer_tcp.arrive.Conn.after_ack» (seat := callSeat scope s₁ s) after_ok
    have h3 := TcpRowKept.«fictionet_layer_tcp.arrive.Conn.take_window» (seat := callSeat scope s₁ s) window_ok
    have h2 := TcpRowKept.«fictionet_layer_tcp.arrive.Conn.advance_una» (seat := callSeat scope s₁ s) advance_ok
      ((opened o).2 ▸ inside.1)
    have all := h4.trans (h3.trans (h2.trans ((opened o).1.written rfl rfl rfl)))
    refine .written (all.from_written ?_ ?_ ?_) ?_ ?_ ?_ <;> rfl

theorem take_predicted_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {bytes : Slice U8} {seq_wire ack_wire w3 w4 : U32} {data_offset header_len : Usize}
    {flags : U8} {window : U16} {now : U64} {o : Option Arrived}
    (h : Tcp.take_predicted mem s at' bytes seq_wire ack_wire w3 w4 data_offset header_len flags window
      now = ok (o, s')) (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  cases o with
  | none =>
    obtain ⟨_, _, read, rfl | ⟨_, _, _, rfl, again, rfl⟩⟩ :=
      TcpLayerTakePredictedDeclined.take_predicted_declined mem _ _ _ _ _ _ _ _ _ _ _ _ _ h
    · exact hq.of_frame (.unwritten laws read)
    · exact hq.of_frame ((TableKept.unwritten laws read).trans (.unwritten laws again))
  | some _ =>
  rw [TcpEffect.Tcp.take_predicted_eq] at h
  obtain ⟨⟨_ | row, back⟩, _, h⟩ := Library.bind_ok_inv h
  · cases (Library.ok_pair_inj h).1
  -- What the row is read for is written back as it was.
  obtain ⟨⟨state, _⟩, read, h⟩ := Library.bind_ok_inv h
  obtain rfl : row.incarnation.state = state := by
    split at read <;> obtain ⟨rfl, -⟩ := Library.ok_pair_inj read <;> assumption
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨fin, _⟩, read, h⟩ := Library.bind_ok_inv h
  obtain rfl : row.incarnation.send.fin = fin := by
    split at read <;> obtain ⟨rfl, -⟩ := Library.ok_pair_inj read <;> first | rfl | assumption
  obtain ⟨⟨idle, _⟩, read, h⟩ := Library.bind_ok_inv h
  obtain rfl : row.incarnation.idle = idle := by
    split at read <;> obtain ⟨rfl, -⟩ := Library.ok_pair_inj read <;> assumption
  host_walk_with
    first
    | with_reducible (have declined := (Library.ok_pair_inj h).1; contradiction)
    | (refine take_predicted_state_ack_kept laws h ?_; host_close)
    | -- an ACK is taken only if it is new
      with_reducible (have hi := TcpLayerWalk.ite_cases h; rcases hi with ⟨_, h⟩ | ⟨_, h⟩)
    | -- the options leave the terms agreed
      (have hb := Library.bind_ok_inv h; obtain ⟨⟨agreed, _, _, _⟩, options, h⟩ := hb
       split at options <;>
        (repeat (first
          | (with_reducible (have ho := Library.bind_ok_inv options; obtain ⟨_, -, options⟩ := ho); split_pairs)
          | simp only [Aeneas.Std.uncurry_apply_pair] at options)
         obtain rfl : (_ : conn.Agreed) = agreed := (Prod.mk.inj (Library.ok_inj options)).1))

end TcpLayerNoHangs
