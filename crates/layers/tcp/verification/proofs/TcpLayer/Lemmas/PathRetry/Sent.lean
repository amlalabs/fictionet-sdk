import TcpLayer.Inv.PathRetry.Frame
import TcpLayer.Lemmas.NoHangs.Unsent.RetryLe

/-! # The path retry across a sent segment

A segment adds no position to those the planner may select, and none of the
positions it carried stays selectable (`SentKeeps`, a fact about the native
table), and each packet with a send time still went once. So the reduction that armed the retry still backs every position
that stays selectable: the new log entry does not carry it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- What sending the data positions `[start, finish)` does to the table: a
position selectable afterwards was selectable before and was not sent, and a
retry that runs afterwards ran before. The native test
`path_retry_history_matches_last_packets` checks it for `record`,
`repaired` and `retransmitted`. -/
structure SentKeeps (law : PoolProofs.Lawful eR eM) (before after : flight.Flight E)
    (una mss start finish : Nat) : Prop where
  selectable : ∀ pos, una ≤ pos → Selectable law after mss pos →
    Selectable law before mss pos ∧ (pos < start ∨ finish ≤ pos)
  marked : after.pending_packet_end ≠ 0#u64 → after.retry_end ≠ 0#u64
  running : after.retry_end ≠ 0#u64 → before.retry_end ≠ 0#u64

/-- A segment that does not carry `y` keeps a reduction's backing of `y`. -/
theorem CutBacks.snoc_sent {agreed : Agreed} {tr : List (Entry Message)} {j limit : Nat}
    {y : UInt32} {packet : Tx} {mark : SendMore}
    (backed : CutBacks agreed tr j limit y) (within : j ≤ tr.length)
    (clear : occupies packet.seg y = false) :
    CutBacks agreed (tr ++ [.sent packet mark]) j limit y := by
  refine ⟨by rw [List.take_append_of_le_length within]; exact backed.cut, ?_⟩
  intro k z m after inside entry stream
  by_cases old : k < tr.length
  · rw [List.getElem?_append_left old] at entry
    rw [List.take_append_of_le_length old.le] at stream
    exact backed.unsent k z m after old entry stream
  · rw [List.length_append, List.length_singleton] at inside
    have last : k = tr.length := by omega
    subst last
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at entry
    cases entry
    exact clear

/-- The row after a sent segment. `history` is the packet history of the new
row; `outside` and `finOutside` say which positions the segment on the wire
does not carry; `pending` is the pending mark's place in the new table, which
`FlightRecordPost.pending`, `RetransmittedCut.sentKeeps` and
`RepairedCut.sentKeeps` give, and `moved` that the segment did not move the retry's cursor back. -/
theorem RowPathRetry.after_sent {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)} {packet : Tx} {mark : SendMore}
    {start finish : Nat}
    (retry : RowPathRetry law before agreed tr)
    (history : FlightAtWireCut law after agreed (tr ++ [.sent packet mark]))
    (keeps : SentKeeps law before.flight after.flight before.send.una.val
      before.agreed.send_mss.val start finish)
    (pending : PendingWf law after.flight after.send.max.val)
    (once : FlightSentOnce law after agreed (tr ++ [.sent packet mark]))
    (moved : TcpLayerNoHangs.RetryLe before.flight after.flight)
    (una : after.send.una = before.send.una)
    (mss : after.agreed.send_mss = before.agreed.send_mss)
    (outside : ∀ pos, before.send.una.val ≤ pos → (pos < start ∨ finish ≤ pos) →
      Selectable law before.flight before.agreed.send_mss.val pos →
      occupies packet.seg (UInt32.ofNat pos) = false)
    (finOutside : after.flight.retry_fin = true → ∀ at_ : U64, after.send.fin = .Sent at_ →
      before.send.una.val ≤ at_.val →
      before.flight.retry_fin = true ∧ before.send.fin = .Sent at_ ∧
        occupies packet.seg (UInt32.ofNat at_.val) = false) :
    RowPathRetry law after agreed (tr ++ [.sent packet mark]) := by
  refine ⟨history, keeps.marked, ?_, pending, once, fun active => by
    rw [una]; exact (retry.cursor (keeps.running active)).trans (moved.resolve_left active).2.1⟩
  intro active
  obtain ⟨j, limit, armed⟩ := retry.armed (keeps.running active)
  have inside := armed.index_lt
  obtain ⟨t, entry⟩ := armed.reduced
  refine ⟨j, limit, ⟨t, by rw [List.getElem?_append_left inside]; exact entry⟩, ?_, ?_, ?_, ?_⟩
  · intro k t' n later within confirmed
    by_cases old : k < tr.length
    · rw [List.getElem?_append_left old] at confirmed
      exact armed.unconfirmed k t' n later old confirmed
    · rw [List.length_append, List.length_singleton] at within
      have last : k = tr.length := by omega
      subst last
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at confirmed
      cases confirmed
  · rw [mss]
    exact armed.budget
  · intro pos low selectable
    rw [mss] at selectable
    rw [una] at low
    obtain ⟨earlier, unsent⟩ := keeps.selectable pos low selectable
    exact (armed.data pos low earlier).snoc_sent inside.le (outside pos low unsent earlier)
  · intro pending at_ sent low
    rw [una] at low
    obtain ⟨earlier, sentBefore, clear⟩ := finOutside pending at_ sent low
    exact (armed.fin earlier at_ sentBefore low).snoc_sent inside.le clear

end TcpLayerPathRetry
