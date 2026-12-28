import TcpLayer.Effect.Conn.SendingFinAt
import TcpLayer.Inv.PathRetry.Once
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Flight.SentOnce

/-! # The segment a send time comes from

RFC 6298 section 3 (Karn's algorithm): "RTT samples MUST NOT be made using segments that were
retransmitted". A time `Flight::sent_once` gives is that of a segment in the log that went once.
`FlightSentOnce` is what ties the packet table to the log: each step of a connection keeps it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerPathRetry (FlightSentOnce FinAfter)

set_option autoImplicit false

namespace TcpLayerFlight

/-- A time `Flight::sent_once` gives for an ACK from SND.UNA to `ack` is when the segment `s` went:
the log holds `s` at that time, no octet of `s` still outstanding went again (`sentOnce`), and `s`
carries the octet at SND.UNA. The text of `s` is `[first, last)`, which the ACK covers to its end;
after it `s` carries at most our FIN. -/
def SendTimesFromLog (lookup : TableLookup) : Prop :=
  ∀ {B E Message : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {law : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {agreed : Agreed} {tr : List (Entry Message)} {ack finAt sentAt : U64},
    RowFlightWf law c → c.send.max.val ≤ seq.LIMIT.val → FlightSentOnce law c agreed tr →
    conn.Sending.fin_at c.send = ok finAt → lookup eR eM c.flight c.send.una ack finAt = ok sentAt →
    sentAt ≠ flight.RESENT →
    ∃ i s n first last, tr[i]? = some (.sent s n) ∧ s.t = sentAt.val ∧
      streamSend agreed (proj (tr.take i)) s.seg = true ∧ sentOnce agreed tr i s ∧
      occupies s.seg (UInt32.ofNat c.send.una.val) = true ∧
      s.seg.header.seq = UInt32.ofNat first ∧ first ≤ c.send.una.val ∧ c.send.una.val < last ∧
      last ≤ ack.val ∧
      (s.seg.segLen = last - first ∨ (s.seg.segLen = last - first + 1 ∧ FinAfter c last))

theorem sent_once_history_rfc : SendTimesFromLog (@flight.Flight.sent_once) := by
  intro B E Message eR eM law c agreed tr ack finAt sentAt table limit history fin run known
  obtain ⟨answer, run', exact_⟩ := sent_once_rfc table limit c.send.una ack finAt
  cases Library.ok_inj (run.symm.trans run')
  obtain ⟨first, last, from_⟩ := (exact_ sentAt known).mp rfl
  obtain ⟨i, s, sent⟩ := history _ _ _ from_.packet from_.high
  obtain ⟨n, entry⟩ := sent.entry
  refine ⟨i, s, n, first, last, entry, sent.time_eq, sent.stream, ?_, ?_, sent.seq, from_.low,
    from_.high, from_.acked, sent.len⟩
  · refine sent.once.resolve_right fun ⟨again, at_, went, place⟩ => ?_
    rw [TcpEffect.sending_fin_at_eq, went] at fin
    cases Library.ok_inj fin
    rw [from_.fin_once (place.trans_le from_.acked)] at again
    cases again
  · have size := (from_.packet.bounds table).2.2.2
    have low := from_.low
    have high := from_.high
    unfold occupies
    rw [sent.seq, TcpLayerTopDataProcPos.inRange32_iff_nat,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat low (by omega)]
    rcases sent.len with len | ⟨len, -⟩ <;> omega

end TcpLayerFlight
