import FictionetLayerTcp

/-! # SND.NXT after an ACK

An ACK of new data moves SND.NXT up to it, and the blocks of its SACK option move SND.NXT past the text they report
(RFC 2018 section 5). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopCloseArriveAckSyncSpec

/-- SND.NXT from `before` to `after` an ACK; `blocks` says that its SACK blocks were read. -/
structure NextAcked (before after : conn.Sending) (blocks : Prop) : Prop where
  from_ : before.next.val ≤ after.next.val
  reaches : before.una.val < after.una.val → after.una.val ≤ after.next.val
  within : after.next.val ≤ max before.next.val after.max.val
  /-- Without blocks, or with SND.NXT not past SND.UNA, only the ACK itself moves SND.NXT. -/
  quiet : (blocks → before.next.val ≤ before.una.val) →
    after.next.val ≤ before.next.val ∨ before.una.val < after.una.val ∧ after.next.val ≤ after.una.val

/-- SND.NXT at SND.MAX stays there. -/
theorem NextAcked.at_max {before after : conn.Sending} {blocks : Prop} (next : NextAcked before after blocks)
    (max : after.max = before.max) (at_max : before.next = before.max) : after.next = before.max := by
  have low := next.from_
  have high := next.within
  rw [max] at high
  rw [at_max] at low high
  exact UScalar.eq_of_val_eq (by omega)

/-- The blocks are read first; then an ACK of new data moves SND.UNA, and SND.NXT up to it. -/
theorem NextAcked.advanced {before read after : conn.Sending} {blocks : Prop} {ack : U64}
    (next : NextAcked before read blocks) (kept : read.una = before.una) (sent : ack.val ≤ read.max.val)
    (una : after.una = if before.una.val < ack.val then ack else before.una) (max : after.max = read.max)
    (moved : after.next = if before.una.val < ack.val then (if read.next < ack then ack else read.next) else read.next) :
    NextAcked before after blocks := by
  obtain ⟨from_, -, within, quiet⟩ := next
  rw [kept] at quiet
  have compare : read.next < ack ↔ read.next.val < ack.val := Iff.rfl
  refine ⟨?_, ?_, ?_, fun low => ?_⟩
  all_goals
    try have quiet := quiet low
    rw [moved]
    try rw [una]
    try rw [max]
    simp only [compare]
    split_ifs <;> omega

end TcpLayerTopCloseArriveAckSyncSpec
