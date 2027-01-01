import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec

/-! # The row after the SACK step of `Conn::accept_ack`

The step writes the scoreboard, the count of the recovery round, SND.NXT and the cold mask on the row
`accept_ack` starts with. A proof about any other field ends with `rfl`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (ColdMaskSound)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveAckSpec

/-- What the SACK step writes, with the scoreboard and the cold mask kept sound. -/
theorem sack_step_row {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) {c sacked : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {len : U8} {ack offered : U64} {new : Bool}
    (step : TcpEffect.AcceptAckSack iR iM eR eM c sack len ack offered sacked new)
    (board : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (limit : c.send.una.val < seq.LIMIT.val) :
    ∃ runs segments mask next,
      sacked = { TcpEffect.acceptAckStart c offered with
        sacked := runs, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := mask,
        incarnation.send.next := next } ∧
      TcpLayerSackInv.RunsInv lwE runs (c.send.una.val + 1) c.send.max.val ∧
      (ColdMaskSound c → ColdMaskSound sacked) := by
  cases step with
  | ingest _ _ run =>
    obtain ⟨_, runs, segments, mask, next, total, kept, -, -, sound, -⟩ :=
      ingest_sack_blocks_total_spec iR iM eR eM lwE (TcpEffect.acceptAckStart c offered) sack len _ ack board limit
    rw [total] at run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact ⟨runs, segments, mask, next, rfl, kept, fun _ => sound⟩
  | skip => exact ⟨c.sacked, c.send_cold.ep_seg_sent, c.cold_mask, c.send.next, rfl, board, id⟩

end TcpLayerTopCloseArriveAckSpec
