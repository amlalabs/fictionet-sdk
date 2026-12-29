import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Effect.Assemble.RunsAdd
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Effect.Seq.Max64

/-! # The scoreboard after the SACK blocks of a segment -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp TcpEffect

set_option autoImplicit false

namespace TcpLayerSackInv

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM}

section
variable {sndUna sndMax last una : U64} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {inspect : Bool}
  {limit i : Usize} {before after : assemble.Runs E × Bool × Bool}

theorem ingest_step_board (step : IngestSackStep eR eM sndUna sndMax sack inspect last una i before after)
    (board : RunsInv lw before.1 (una.val + 1) sndMax.val) :
    RunsInv lw after.1 (una.val + 1) sndMax.val ∧
      (lw.view after.1.rows).length = (lw.view before.1.rows).length := by
  cases step with
  | skip => exact ⟨board, rfl⟩
  | add_plain _ _ _ above _ within _ add | add_inspect _ _ _ above _ within _ _ _ add =>
    obtain ⟨addAt⟩ := (runs_add_effect eR eM _ _ _ _).mp add
    exact runs_add_at_inv lw _ _ _ _ _ _ _ board above within addAt

/-- The blocks of one segment keep the scoreboard ordered, above the new SND.UNA and within SND.MAX. -/
theorem ingest_fold_board
    (fold : Loop.LoopFold limit (IngestSackStep eR eM sndUna sndMax sack inspect last una) i before after)
    (board : RunsInv lw before.1 (una.val + 1) sndMax.val) :
    RunsInv lw after.1 (una.val + 1) sndMax.val ∧
      (lw.view after.1.rows).length = (lw.view before.1.rows).length := by
  induction fold with
  | done => exact ⟨board, rfl⟩
  | step _ st _ _ ih =>
    obtain ⟨board, size⟩ := ingest_step_board st board
    exact (ih board).imp_right (·.trans size)

end

/-- The scoreboard after the ACK's new SND.UNA and the blocks of its segment. -/
theorem ingest_sack_board {row : conn.Conn B E} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {inspect covered learned : Bool} {newUna last : U64} {limit : Usize} {pruned blocks : assemble.Runs E}
    (prune : assemble.Runs.prune_below eR eM row.sacked (greater row.incarnation.send.una newUna) = ok pruned)
    (fold : Loop.LoopFold limit (IngestSackStep eR eM row.incarnation.send.una row.incarnation.send.max sack inspect
      last (greater row.incarnation.send.una newUna)) 0#usize (pruned, false, false) (blocks, covered, learned))
    (board : SackBoardInv lw row) :
    SackBoardInv lw (ingestSackRound row blocks covered) ∧
      (lw.view blocks.rows).length = (lw.view row.sacked.rows).length := by
  obtain ⟨segments, -, shape⟩ := ingestSackRound_shape row blocks covered
  have above := greater_val row.incarnation.send.una newUna
  obtain ⟨kept, size⟩ := runs_prune_below_inv_above lw _ _ _ _ _ board prune
  rw [Nat.max_eq_right (by omega)] at kept
  obtain ⟨grown, size'⟩ := ingest_fold_board fold kept
  rw [shape]
  exact ⟨⟨grown.len_le, grown.apart, fun run member => (grown.within run member).imp_left fun low =>
    show row.incarnation.send.una.val + 1 ≤ run.1 by omega⟩, size'.trans size⟩

end TcpLayerSackInv
