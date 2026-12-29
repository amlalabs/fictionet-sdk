import TcpLayer.Inv.PathRetry.Frame
import TcpLayer.Lemmas.PathRetry.Last
import TcpLayer.Lemmas.Handshake.Icmp.Specs.PathMtu.CongestionLeSmssCap

/-! # Arming the path retry at a reduction

`icmp.rs` lowers the MSS and calls `Flight::begin_retry`. The log gains the
ICMP entry and the reduction. Every position the planner may then select was
outstanding before the reduction with a last packet above the new limit:
a group longer than the new MSS by the packet history, the rest of a partly
repaired packet by the reduction that armed the earlier retry. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `Flight::begin_retry` keeps the stored FIN packet: its length and whether it went again. -/
theorem begin_retry_fin_fields {before after : flight.Flight E} {una max mss : U64}
    {retryFin : Bool}
    (run : flight.Flight.begin_retry eR eM before una max mss retryFin = ok after) :
    after.fin_packet_len = before.fin_packet_len ∧ after.fin_resent = before.fin_resent := by
  cases (TcpEffect.flight_begin_retry_effect eR eM before una max mss retryFin after).mp run with
  | none_oversized discard _ cancel =>
    rw [TcpEffect.flight_cancel_retry_eq] at cancel
    cases Library.ok_inj cancel
    have kept := TcpLayerFlight.flight_discard_fin_fields discard
    exact ⟨kept.length, kept.resent⟩
  | active discard _ | fin discard =>
    have kept := TcpLayerFlight.flight_discard_fin_fields discard
    exact ⟨kept.length, kept.resent⟩

/-- The reduction just logged backs a position whose cut it proves: nothing
follows it in the log. -/
theorem cutBacks_at_reduction {agreed : Agreed} {tr : List (Entry Message)} {first second : Entry Message}
    {limit : Nat} {y : UInt32}
    (cut : PathMtuRetryCut agreed ((tr ++ [first, second]).take (tr.length + 1)) y limit) :
    CutBacks agreed (tr ++ [first, second]) (tr.length + 1) limit y := by
  refine ⟨cut, ?_⟩
  intro k z m after inside
  rw [List.length_append] at inside
  change k < tr.length + 2 at inside
  omega

/-- The row after a path reduction that lowered its MSS and ran
`Flight::begin_retry`, against the log with the ICMP entry and the reduction. -/
theorem RowPathRetry.after_reduction {law : PoolProofs.Lawful eR eM}
    {before reduced after : conn.Conn B E} {stored : flight.Flight E}
    {agreed : Agreed} {tr : List (Entry Message)} {limit textBound : Nat}
    (retry : RowPathRetry law before agreed tr)
    (history : FlightAtWireCut law reduced agreed tr)
    (sameFlight : reduced.flight = before.flight)
    (sameUna : reduced.send.una = before.send.una)
    (sameMax : reduced.send.max = before.send.max)
    (sameFin : reduced.send.fin = before.send.fin)
    (lowered : reduced.agreed.send_mss.val < before.agreed.send_mss.val)
    (wf : FlightWf law reduced.flight reduced.send.iss.val reduced.send.una.val
      reduced.send.max.val textBound)
    (run : flight.Flight.begin_retry eR eM reduced.flight reduced.send.una reduced.send.max
      reduced.incarnation.agreed.send_mss (TcpEffect.icmpRetryFin reduced) = ok stored)
    (budget : PathMtuRepairBudget reduced limit (if agreed.tsOk then 12 else 0))
    (finBelowMax : ∀ at_, reduced.send.fin = .Sent at_ → at_.val < reduced.send.max.val)
    (tracked : after.flight = stored)
    (una : after.send.una = reduced.send.una) (max : after.send.max = reduced.send.max)
    (fin : after.incarnation.send.fin = reduced.incarnation.send.fin)
    (mss : after.agreed.send_mss = reduced.agreed.send_mss)
    (time : Nat) (error : IcmpError Message) :
    RowPathRetry law after agreed
      (tr ++ [Entry.icmp time error, Entry.wire (Event.pathMtuReduced time limit)]) := by
  have origin := icmp_path_repair_origin wf run
  obtain ⟨runs, retryCase⟩ := TcpLayerFlight.flight_begin_retry_origin wf run
  have groups := TcpLayerFlight.groupAt_of_run runs
  obtain ⟨finLength, finResent⟩ := begin_retry_fin_fields run
  have pendingAfter : PendingWf law after.flight after.send.max.val := by
    rw [tracked, max, sameMax]
    refine PendingWf.of_groups retry.pending (Nat.le_refl _) ?_ ?_
    · rcases retryCase with ⟨_, whole⟩ | ⟨_, _, same⟩
      · exact Or.inr whole
      · exact Or.inl (by rw [same, sameFlight])
    · intro i present
      obtain ⟨k, old, group⟩ := groups i present
      exact ⟨k, by rw [← sameFlight]; exact old, by rw [group, sameFlight]⟩
  have unsentNew : ∀ e ∈ [Entry.icmp time error, Entry.wire (Event.pathMtuReduced time limit)],
      ∀ z m, e ≠ Entry.sent (Message := Message) z m := by
    intro e member z m same
    subst same
    simp at member
  have newHistory : FlightAtWireCut law after agreed
      (tr ++ [Entry.icmp time error, Entry.wire (Event.pathMtuReduced time limit)]) := by
    refine ⟨?_, ?_, ?_⟩
    · intro pos low high
      rw [una] at low
      rw [max] at high
      have projected : proj (tr ++ [Entry.icmp time error,
          Entry.wire (Event.pathMtuReduced time limit)]) =
          proj tr ++ [Event.pathMtuReduced time limit] := by
        unfold proj
        rw [List.filterMap_append]
        rfl
      rw [projected, ZeroWindow.sndState_append]
      exact history.outstanding pos low high
    · intro i pos indexed fromUna
      rw [tracked] at indexed ⊢
      rw [una] at fromUna
      show (flightGroupAt law stored i).1 ≤ pos → pos < (flightGroupAt law stored i).2.1 →
        ∃ packet, lastTxOf agreed _ (UInt32.ofNat pos) = some packet ∧
          (flightGroupAt law stored i).2.2 + flightDataHeaderLen agreed ≤ packet.bytes.length
      intro low high
      obtain ⟨k, present, same⟩ := groups i indexed
      rw [same] at low high ⊢
      rw [lastTxOf_append_unsent agreed tr _ _ unsentNew]
      exact history.dataLast k pos present fromUna low high
    · intro at_ sent low kept
      rw [fin] at sent
      rw [una] at low
      rw [tracked, finLength] at kept ⊢
      rw [lastTxOf_append_unsent agreed tr _ _ unsentNew]
      exact history.finLast at_ sent low kept
  have onceAfter : FlightSentOnce law after agreed
      (tr ++ [Entry.icmp time error, Entry.wire (Event.pathMtuReduced time limit)]) :=
    retry.once.frame
      (fun packet => by rw [tracked] at packet; rw [← sameFlight]; exact packet.of_groups runs)
      (by rw [una, sameUna]) (by rw [tracked, finResent, sameFlight])
      (fun _ => by rw [show after.send.fin = before.send.fin from fin.trans sameFin])
      (.of_unsent unsentNew)
  refine ⟨newHistory, ?_, ?_, pendingAfter, onceAfter, ?_⟩
  · rw [tracked]
    intro partial_
    rcases retryCase with ⟨_, whole⟩ | ⟨_, stop, samePending⟩
    · exact (partial_ whole).elim
    · rw [samePending, sameFlight] at partial_
      have running := retry.marked partial_
      rw [← sameFlight] at running
      intro stopped
      rw [stop] at stopped
      have maxZero : reduced.send.max.val = 0 := by rw [stopped]; rfl
      have bound := wf.retry_end_le
      have old : reduced.flight.retry_end.val ≠ 0 := fun zero =>
        running (UScalar.eq_of_val_eq zero)
      omega
  · intro active
    rw [tracked] at active
    rcases retryCase with ⟨stopped, _⟩ | ⟨_, _, samePending⟩
    · exact (active stopped).elim
    refine ⟨tr.length + 1, limit, ⟨time, by simp⟩, ?_, ?_, ?_, ?_⟩
    · intro k t n after inside
      rw [List.length_append] at inside
      change k < tr.length + 2 at inside
      omega
    · rw [mss]
      have data := budget.data
      unfold flightDataHeaderLen
      omega
    · intro pos low selectable
      rw [tracked, mss] at selectable
      rw [una] at low
      obtain ⟨i, present, start, stop, why⟩ := selectable
      obtain ⟨k, old, same⟩ := groups i present
      have beforeMax : pos < reduced.send.max.val := by
        obtain ⟨_, _, _, _, maxBound, _⟩ := wf.groups_wf k old
        rw [same] at stop
        exact Nat.lt_of_lt_of_le stop maxBound
      rcases why with large | ⟨markSet, afterStart, beforeEnd, belowMark⟩
      · exact cutBacks_at_reduction
          (origin.data_cut_of_budget history budget present low beforeMax start stop large time error)
      · rw [same] at start stop afterStart beforeEnd
        rw [samePending] at markSet afterStart beforeEnd belowMark
        rw [sameFlight] at old start stop markSet afterStart beforeEnd belowMark
        have partial_ : before.flight.pending_packet_end ≠ 0#u64 := by
          intro zero
          rw [zero] at markSet
          exact markSet rfl
        obtain ⟨j0, limit0, armed0⟩ := retry.armed (retry.marked partial_)
        have backed := armed0.data pos (by rw [← sameUna]; exact low)
          ⟨k, old, start, stop, Or.inr ⟨markSet, afterStart, beforeEnd, belowMark⟩⟩
        obtain ⟨s, last, large⟩ := backed.last armed0.reduced
        have oldBudget := armed0.budget
        have newBudget := budget.data
        have smaller : limit < s.bytes.length + s.loc.ipOptionSize := by
          unfold flightDataHeaderLen at oldBudget
          omega
        exact cutBacks_at_reduction (pathMtuRetryCut_after_icmp
          ⟨history.outstanding pos low beforeMax, s, last, smaller⟩ time error)
    · intro pending at_ sent low
      rw [tracked] at pending
      rw [fin] at sent
      obtain ⟨at0, sent0, cut⟩ :=
        origin.fin_cut_of_budget history budget pending finBelowMax time error
      have same : conn.Fin.Sent at0 = conn.Fin.Sent at_ := sent0.symm.trans sent
      cases same
      exact cutBacks_at_reduction cut
  · rw [tracked, una]
    intro active
    rcases retryCase with ⟨stopped, _⟩ | ⟨start, _⟩
    · exact (active stopped).elim
    · exact (congrArg UScalar.val start).ge

end TcpLayerPathRetry
