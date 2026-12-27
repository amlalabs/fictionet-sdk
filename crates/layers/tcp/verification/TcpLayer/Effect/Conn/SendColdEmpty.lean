module

public import FictionetLayerTcp.Groups.conn_SendCold_EMPTY
import all FictionetLayerTcp.Groups.conn_SendCold_EMPTY

/-! # `SendCold::EMPTY`, the one place proofs read it

Empty cold send state.

`EMPTY_eq` states what the translation computes, exactly. It is the only
proof that unfolds `conn.SendCold.EMPTY`; every other proof rewrites with
it.
-/

open Aeneas Aeneas.Std Result ControlFlow Error

set_option autoImplicit false

@[expose] public section

namespace fictionet_layer_tcp

/-- The effect lemma of `SendCold::EMPTY`. -/
theorem conn.SendCold.EMPTY_eq
   :
  conn.SendCold.EMPTY = (
  {
    urgent := seq.CYCLE,
    urgent_active := false,
    rxt := 0#u64,
    room := 0#u64,
    prev_loss_start := 0#u64,
    prev_loss_end := 0#u64,
    loss_flight := 0#u64,
    sack_resent := 0#u64,
    ep_seg_budget := 0#u64,
    ep_seg_sent := 0#u64,
    limited_sent := 0#u64,
    limited_credit := 0#u8,
    sack_dups := 0#u8,
    iw_sent := 0#u64,
    ep_last_seq := 0#u64,
    ep_min_until := 0#u64,
    ep_round_until := 0#u64,
    timer_resent := assemble.Run.EMPTY,
    ep_partial := conn.PartialAck.NotYet,
    path_mss := seq.FAR,
    largest_flight_segment := 0#u64,
    ts_bytes_at := 0#u64,
    ts_bytes := 0#u32,
    ts_offset := 0#u32,
    active_ts_offer := conn.SynTimestampOffer.Current,
    crossing := conn.Crossing.Settled,
    first_syn_ack := conn.FirstSynAck.Gone
  }) := by
  unfold conn.SendCold.EMPTY; rfl

end fictionet_layer_tcp

end
