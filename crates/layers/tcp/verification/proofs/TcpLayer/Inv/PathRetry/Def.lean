import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Inv.PathRetry.Pending
import TcpLayer.Inv.PathRetry.Once

/-! # The wire log behind an armed path retry

RFC 1191 section 6.4 lets a sender resend at once the packets a path-MTU
reduction made too large. The native flight table arms that retry at the
reduction (`Flight::begin_retry`) and the planner later selects positions
from it (`Conn::plan_path_retry`). `ArmedAt` ties each position the planner
may select to the log: the reduction entry that armed the retry, the
position outstanding at that entry with a last packet above the new limit,
and no transmission of it since. This is what the opted-in arm of
`RetransmitTimingAtSend` asks for.

`crates/layers/tcp/src/flight.rs`, test `path_retry_history_matches_last_packets`,
checks the same statement on the native table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut flightDataHeaderLen)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A position the planner may select for a path retry: it lies in a stored
group whose packets are longer than the MSS, or in the unsent rest of a
partly repaired packet. -/
def Selectable (law : PoolProofs.Lawful eR eM) (stored : flight.Flight E) (mss pos : Nat) : Prop :=
  ∃ i, i < stored.len.val ∧
    (flightGroupAt law stored i).1 ≤ pos ∧ pos < (flightGroupAt law stored i).2.1 ∧
    (mss < (flightGroupAt law stored i).2.2 ∨
      (stored.pending_packet_end.val ≠ 0 ∧
        (flightGroupAt law stored i).1 < stored.pending_packet_end.val ∧
        stored.pending_packet_end.val ≤ (flightGroupAt law stored i).2.1 ∧
        pos < stored.pending_packet_end.val))

/-- The reduction at log index `j` backs a retry of position `y`: `y` was
outstanding there, its last packet before it was above `limit`, and no
segment of the stream has carried `y` since. -/
structure CutBacks (agreed : Agreed) (tr : List (Entry Message)) (j limit : Nat)
    (y : UInt32) : Prop where
  cut : PathMtuRetryCut agreed (tr.take j) y limit
  unsent : ∀ k z m, j < k → k < tr.length → tr[k]? = some (.sent z m) →
    streamSend agreed (proj (tr.take k)) z.seg = true → occupies z.seg y = false

/-- The retry of `row` was armed by the reduction to `limit` at log index
`j`, and that reduction backs every position the planner may select. -/
structure ArmedAt (law : PoolProofs.Lawful eR eM) (row : conn.Conn B E) (agreed : Agreed)
    (tr : List (Entry Message)) (j limit : Nat) : Prop where
  reduced : ∃ t, tr[j]? = some (.wire (.pathMtuReduced t limit))
  unconfirmed : ∀ k t n, j < k → k < tr.length →
    tr[k]? ≠ some (.wire (.pathMtuConfirmed t n))
  budget : row.agreed.send_mss.val + flightDataHeaderLen agreed = limit
  data : ∀ pos, row.send.una.val ≤ pos →
    Selectable law row.flight row.agreed.send_mss.val pos →
    CutBacks agreed tr j limit (UInt32.ofNat pos)
  fin : row.flight.retry_fin = true → ∀ at_ : U64, row.send.fin = .Sent at_ →
    row.send.una.val ≤ at_.val → CutBacks agreed tr j limit (UInt32.ofNat at_.val)

/-- Some reduction in the log armed the retry of `row`. -/
def ArmedCut (law : PoolProofs.Lawful eR eM) (row : conn.Conn B E) (agreed : Agreed)
    (tr : List (Entry Message)) : Prop :=
  ∃ j limit, ArmedAt law row agreed tr j limit

/-- The flight table of `row` against its log: stored packet lengths are
those of the last packets on the wire, an armed retry has its reduction, and
the pending mark is on a packet boundary at or below SND.MAX. Each packet with
a send time went once. The cursor of an armed retry is at or past SND.UNA. -/
structure RowPathRetry (law : PoolProofs.Lawful eR eM) (row : conn.Conn B E) (agreed : Agreed)
    (tr : List (Entry Message)) : Prop where
  history : FlightAtWireCut law row agreed tr
  marked : row.flight.pending_packet_end ≠ 0#u64 → row.flight.retry_end ≠ 0#u64
  armed : row.flight.retry_end ≠ 0#u64 → ArmedCut law row agreed tr
  pending : PendingWf law row.flight row.send.max.val
  once : FlightSentOnce law row agreed tr
  cursor : row.flight.retry_end ≠ 0#u64 → row.send.una.val ≤ row.flight.retry_at.val

/-- A table with no retry armed asks for no reduction. -/
theorem RowPathRetry.of_idle {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)}
    (history : FlightAtWireCut law row agreed tr)
    (stopped : row.flight.retry_end = 0#u64) (whole : row.flight.pending_packet_end = 0#u64)
    (once : FlightSentOnce law row agreed tr) :
    RowPathRetry law row agreed tr :=
  ⟨history, fun partial_ => (partial_ whole).elim, fun active => (active stopped).elim,
    .of_unmarked whole, once, fun active => (active stopped).elim⟩

end TcpLayerPathRetry
