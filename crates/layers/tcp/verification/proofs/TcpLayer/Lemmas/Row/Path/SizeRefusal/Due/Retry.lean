import TcpLayer.Lemmas.PathRetry.Arm
import TcpLayer.Inv.PathRetry.RowRetry

/-! # The path retry of a row after a size refusal lowers its MSS

A size refusal (`Layer::unsent` with `TooLarge`) runs `limit_segment`, which
lowers the send MSS and the path MSS but leaves the flight table, the send
positions and the sent FIN alone: it arms no retry (`icmp.rs` calls
`Flight::begin_retry` only for an ICMP reduction). The log gains the
reduction `.pathMtuReduced t limit` and no `.icmp` entry.

`RowPathRetry.after_size_reduction`: when the MSS falls to `limit` less the
data headers, a retry that an earlier reduction armed is backed by the new
reduction. The MSS budget and the sent FIN are read only when a retry is
armed: a size refusal may refuse the first SYN of an active OPEN, where the
row's timestamp option need not be the agreement's, and no retry is armed
there (a retry is armed after the SYN is acknowledged,
`FlightWf.retry_after_syn`). Every position the planner may now select was outstanding with a
last packet above `limit`: a group longer than the new MSS by the packet
history, the rest of a partly repaired packet and a pending FIN by the
earlier reduction, whose limit is above `limit` because the MSS fell.

`RowRetry.after_size_reduction` is the record form, with IP's refusal before
the reduction and a silent suffix after it (the congestion record). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs
open TcpLayerPathRetry

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The reduction just logged backs a position whose cut it proves: nothing
follows it in the log. -/
theorem cutBacks_at_size_reduction {agreed : Agreed} {tr : List (Entry Message)}
    {t limit : Nat} {y : UInt32} (cut : PathMtuRetryCut agreed tr y limit) :
    CutBacks agreed (tr ++ [Entry.wire (Event.pathMtuReduced t limit)]) tr.length limit y := by
  refine ⟨by rw [List.take_left' rfl]; exact cut, ?_⟩
  intro k z m after inside
  simp only [List.length_append, List.length_cons, List.length_nil] at inside
  omega

/-- The packet history of a row whose flight table, send positions and sent
FIN stay, against the log with a reduction appended: a reduction is no
segment of ours and moves no send state. -/
theorem FlightAtWireCut.after_reduction {law : PoolProofs.Lawful eR eM}
    {before after : conn.Conn B E} {agreed : Agreed} {tr : List (Entry Message)} {t limit : Nat}
    (history : FlightAtWireCut law before agreed tr)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin) :
    FlightAtWireCut law after agreed (tr ++ [Entry.wire (Event.pathMtuReduced t limit)]) := by
  have unsentNew : ∀ e ∈ [Entry.wire (Message := Message) (Event.pathMtuReduced t limit)],
      ∀ z m, e ≠ Entry.sent z m := by
    intro e member z m same
    subst same
    simp at member
  refine ⟨?_, ?_, ?_⟩
  · intro pos low high
    rw [una] at low
    rw [max] at high
    have projected : proj (tr ++ [Entry.wire (Message := Message)
        (Event.pathMtuReduced t limit)]) = proj tr ++ [Event.pathMtuReduced t limit] := by
      unfold proj
      rw [List.filterMap_append]
      rfl
    rw [projected, ZeroWindow.sndState_append]
    exact history.outstanding pos low high
  · intro i pos indexed fromUna
    rw [tracked] at indexed ⊢
    rw [una] at fromUna
    show (flightGroupAt law before.flight i).1 ≤ pos →
      pos < (flightGroupAt law before.flight i).2.1 →
      ∃ packet, lastTxOf agreed _ (UInt32.ofNat pos) = some packet ∧
        (flightGroupAt law before.flight i).2.2 + flightDataHeaderLen agreed ≤
          packet.bytes.length
    intro low high
    rw [lastTxOf_append_unsent agreed tr _ _ unsentNew]
    exact history.dataLast i pos indexed fromUna low high
  · intro at_ sent low kept
    rw [fin] at sent
    rw [una] at low
    rw [tracked] at kept ⊢
    rw [lastTxOf_append_unsent agreed tr _ _ unsentNew]
    exact history.finLast at_ sent low kept

/-- The row after a size refusal that lowered its MSS to `limit` less the data
headers, keeping its flight table, send positions and sent FIN, against the
log with the reduction. The MSS budget and the FIN bound are asked for only
when a retry is armed. -/
theorem RowPathRetry.after_size_reduction {law : PoolProofs.Lawful eR eM}
    {before after : conn.Conn B E} {agreed : Agreed} {tr : List (Entry Message)}
    {t limit textBound : Nat}
    (retry : RowPathRetry law before agreed tr)
    (wf : FlightWf law before.flight before.send.iss.val before.send.una.val
      before.send.max.val textBound)
    (finBelowMax : before.flight.retry_end ≠ 0#u64 → ∀ at_ : U64,
      before.incarnation.send.fin = .Sent at_ → at_.val < before.send.max.val)
    (tracked : after.flight = before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin)
    (lowered : after.agreed.send_mss.val < before.agreed.send_mss.val)
    (budget : before.flight.retry_end ≠ 0#u64 →
      after.agreed.send_mss.val + flightDataHeaderLen agreed = limit) :
    RowPathRetry law after agreed (tr ++ [Entry.wire (Event.pathMtuReduced t limit)]) := by
  have history := retry.history
  have newHistory : FlightAtWireCut law after agreed
      (tr ++ [Entry.wire (Event.pathMtuReduced t limit)]) :=
    FlightAtWireCut.after_reduction history tracked una max fin
  refine ⟨newHistory, by rw [tracked]; exact retry.marked, ?_,
    by rw [tracked, max]; exact retry.pending,
    retry.once.kept tracked una (fun _ => by rw [show after.send.fin = before.send.fin from fin])
      (.of_unsent fun e member z m same => by rw [List.mem_singleton.mp member] at same; cases same),
    by rw [tracked, una]; exact retry.cursor⟩
  intro active
  rw [tracked] at active
  obtain ⟨j0, limit0, armed0⟩ := retry.armed active
  have newBudget := budget active
  have smaller : limit < limit0 := by
    have old := armed0.budget
    omega
  refine ⟨tr.length, limit, ⟨t, by simp⟩, ?_, newBudget, ?_, ?_⟩
  · intro k t' n after inside
    simp only [List.length_append, List.length_cons, List.length_nil] at inside
    omega
  · intro pos low selectable
    rw [tracked] at selectable
    rw [una] at low
    obtain ⟨i, present, start, stop, why⟩ := selectable
    have beforeMax : pos < before.send.max.val := by
      obtain ⟨_, _, _, _, maxBound, _⟩ := wf.groups_wf i present
      exact Nat.lt_of_lt_of_le stop maxBound
    rcases why with large | rest
    · obtain ⟨packet, last, length⟩ := history.dataLast i pos present low start stop
      exact cutBacks_at_size_reduction
        ⟨history.outstanding pos low beforeMax, packet, last, by omega⟩
    · have backed := armed0.data pos low ⟨i, present, start, stop, Or.inr rest⟩
      obtain ⟨s, last, large⟩ := backed.last armed0.reduced
      exact cutBacks_at_size_reduction
        ⟨history.outstanding pos low beforeMax, s, last, by omega⟩
  · intro pending at_ sent low
    rw [tracked] at pending
    rw [fin] at sent
    rw [una] at low
    have backed := armed0.fin pending at_ sent low
    obtain ⟨s, last, large⟩ := backed.last armed0.reduced
    exact cutBacks_at_size_reduction
      ⟨history.outstanding at_.val low (finBelowMax active at_ sent), s, last, by omega⟩

/-- The record form: a row whose MSS a size refusal lowered to `limit` less
the data headers, against a record whose last log gains the reduction and a
silent suffix (the congestion record that follows an SMSS drop). -/
theorem RowRetry.after_size_reduction {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc next : Inc Msg}
    {t limit textBound : Nat} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (wf : FlightWf lwE row.flight row.send.iss.val row.send.una.val row.send.max.val textBound)
    (finBelowMax : row.flight.retry_end ≠ 0#u64 → ∀ at_ : U64,
      row.incarnation.send.fin = .Sent at_ → at_.val < row.send.max.val)
    (tracked : after.flight = row.flight)
    (una : after.send.una = row.send.una) (max : after.send.max = row.send.max)
    (fin : after.incarnation.send.fin = row.incarnation.send.fin)
    (state : HasFourTuple after.state → HasFourTuple row.state)
    (lowered : after.agreed.send_mss.val < row.agreed.send_mss.val)
    (budget : row.flight.retry_end ≠ 0#u64 →
      after.agreed.send_mss.val + flightDataHeaderLen inc.agreed = limit)
    (agreed : next.agreed = inc.agreed)
    (log : entries next.log = entries inc.log ++ [Entry.sizeRefusal t limit] ++
      [Entry.wire (Event.pathMtuReduced t limit)] ++ es)
    (silent : ∀ e ∈ es, e.event? = none) :
    RowRetry lwE after (init ++ [next]) := by
  refine RowRetry.snoc fun four => ?_
  have refused := (retry.last (state four)).frame (after := row)
    (es := [Entry.sizeRefusal t limit]) rfl rfl rfl rfl rfl
    (fun e member => by
      rw [List.mem_singleton] at member
      subst member
      rfl)
  have reduced := RowPathRetry.after_size_reduction (t := t) refused wf
    finBelowMax tracked una max fin lowered budget
  have whole := reduced.frame (after := after) rfl rfl rfl rfl rfl silent
  rw [agreed, log]
  exact whole

end TcpLayerSizeRefusal
