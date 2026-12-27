import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksLearned

/-! # The scoreboard once the ACK's SACK option is read

`blocks` are the valid blocks of the option, none if the option is not read. The scoreboard then
matches the history with these blocks added, and `learned` tells whether one of them is new. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopCloseArriveAckSyncSpec (SackRead)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopRowSackMerge (seqOff)
open TcpLayerTopRowSackNative (HistOk LearnedOrHidden specValid)

set_option autoImplicit false

namespace TcpLayerTopAckStageSackCount

variable {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The scoreboard of `prepared` is that of `before` with `blocks` read. -/
structure BoardRead (lwE : PoolProofs.Lawful eR eM) (before prepared : conn.Conn B E) (ack : U64)
    (history blocks : List SackBlock) (learned : Bool) : Prop where
  ordered : RunsInv lwE prepared.sacked (before.send.una.val + 1) before.send.max.val
  history : HistOk before.send.una.val before.send.max.val prepared.sacked.dropped.val
    (boardOf (lwE.view prepared.sacked.rows) prepared.sacked.len) (history ++ blocks)
  covered : ∀ p, inBoard (boardOf (lwE.view prepared.sacked.rows) prepared.sacked.len) p →
    inBoard (boardOf (lwE.view before.sacked.rows) before.sacked.len) p ∨
      ∃ block ∈ blocks, before.send.una.val + seqOff before.send.una.val block.left ≤ p ∧
        p < before.send.una.val + seqOff before.send.una.val block.right
  marker : before.sacked.dropped.val ≤ prepared.sacked.dropped.val
  inspected : learned = true → TcpEffect.acceptAckInspectNew before ack = true
  /-- What is learned is an octet above the ACK that the scoreboard did not hold. -/
  found : learned = true → ∃ block ∈ blocks, ∃ p, before.sacked.dropped.val ≤ p ∧
    before.send.una.val + seqOff before.send.una.val block.left ≤ p ∧
    p < before.send.una.val + seqOff before.send.una.val block.right ∧
    ¬ inBoard (boardOf (lwE.view before.sacked.rows) before.sacked.len) p ∧
    ack.val < before.send.una.val + seqOff before.send.una.val block.left
  /-- Such an octet is learned, unless the scoreboard hides it. -/
  learns : TcpEffect.acceptAckInspectNew before ack = true → ∀ block ∈ blocks, ∀ p, ack.val < p →
    before.send.una.val + seqOff before.send.una.val block.left ≤ p →
    p < before.send.una.val + seqOff before.send.una.val block.right →
    ¬ inBoard (boardOf (lwE.view before.sacked.rows) before.sacked.len) p →
    LearnedOrHidden lwE ack.val learned prepared.sacked

theorem board_read {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {lwE : PoolProofs.Lawful eR eM} {before prepared : conn.Conn B E} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {hasSack learned : Bool} {history blocks : List SackBlock}
    (read : SackRead iR iM eR eM before prepared ack sack sack_len hasSack learned)
    (blocksRead : blocks = if hasSack then ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
      (specValid before.send.una.val before.send.max.val) else [])
    (four : sack_len.val ≤ 4)
    (ordered : RunsInv lwE before.sacked (before.send.una.val + 1) before.send.max.val)
    (cycle : 4294967296 ≤ before.send.una.val) (limit : before.send.una.val < seq.LIMIT.val)
    (inOrder : before.send.una.val ≤ before.send.max.val)
    (span : before.send.max.val - before.send.una.val < 2147483648)
    (old : HistOk before.send.una.val before.send.max.val before.sacked.dropped.val
      (boardOf (lwE.view before.sacked.rows) before.sacked.len) history) :
    BoardRead lwE before prepared ack history blocks learned := by
  subst blocksRead
  rcases read with ⟨rfl, rfl, same⟩ | ⟨rfl, seed, ingested, seedBoard, seedUna, seedMax, run, same⟩
  · exact {
      ordered := by rw [same]; exact ordered
      history := by rw [same]; simpa using old
      covered := fun p held => .inl (by rwa [same] at held)
      marker := by rw [same]
      inspected := fun none => nomatch none
      found := fun none => nomatch none
      learns := fun _ _ none => by simp at none }
  · rw [← seedBoard, ← seedUna, ← seedMax] at ordered old
    rw [← seedUna] at cycle limit
    rw [← seedUna, ← seedMax] at inOrder span
    obtain ⟨-, ordered1, history1, covered, found⟩ := TcpLayerTopRowSackNative.ingest_sack_blocks_hist
      iR iM lwE seed ingested sack sack_len _ ack run four ordered cycle limit inOrder span old
    have kept := TcpLayerTopRowSackNative.ingest_sack_blocks_kept iR iM run
    have learns (inspect : TcpEffect.acceptAckInspectNew before ack = true) := by
      rw [inspect] at run
      exact fun block p => TcpLayerTopRowSackNative.ingest_sack_blocks_learned iR iM lwE run ordered cycle
        limit inOrder span (block := block) (p := p)
    rw [seedUna, seedMax] at ordered1 history1 covered found learns
    rw [seedBoard] at covered found kept learns
    rw [← same] at ordered1 history1 covered kept learns
    exact ⟨ordered1, history1, covered, kept.1, kept.2, found,
      fun inspect block member p => learns inspect block p member⟩

end TcpLayerTopAckStageSackCount
