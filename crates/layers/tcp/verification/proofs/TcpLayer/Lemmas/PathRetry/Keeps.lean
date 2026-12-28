import TcpLayer.Lemmas.PathRetry.Sent
import TcpLayer.Lemmas.Flight.Cut
import TcpLayer.Effect.Flight.Clear

/-! # Small steps of the path retry

* `SentKeeps.trans`: a segment that both resends below SND.MAX and carries
  new data writes the table twice (`Flight::retransmitted` or
  `Flight::repaired`, then `Flight::record`); the two `SentKeeps` join.
* `SentKeeps.none`: a segment that writes no packet into the table.
* `FlightAtWireCut.retransmitted_data`: the packet history across
  `Flight::retransmitted`.
* `RowPathRetry.of_cleared`: a row whose table `Flight::clear` emptied. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut FlightDataHistory flightDataHeaderLen)
open TcpLayerFlight (RetransmittedCut)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Two table writes of one segment: `[start, middle)` then `[middle, finish)`. -/
theorem SentKeeps.trans {law : PoolProofs.Lawful eR eM} {before between after : flight.Flight E}
    {una mss start middle finish : Nat}
    (first : SentKeeps law before between una mss start middle)
    (second : SentKeeps law between after una mss middle finish) :
    SentKeeps law before after una mss start finish := by
  refine ⟨?_, second.marked, fun active => first.running (second.running active)⟩
  intro pos low selectable
  obtain ⟨midway, outsideSecond⟩ := second.selectable pos low selectable
  obtain ⟨earlier, outsideFirst⟩ := first.selectable pos low midway
  exact ⟨earlier, by omega⟩

/-- A segment that leaves the table as it was. -/
theorem SentKeeps.none {law : PoolProofs.Lawful eR eM} {stored : flight.Flight E}
    {una mss at_ : Nat}
    (marked : stored.pending_packet_end ≠ 0#u64 → stored.retry_end ≠ 0#u64) :
    SentKeeps law stored stored una mss at_ at_ :=
  ⟨fun pos _ selectable => ⟨selectable, Nat.lt_or_ge pos at_⟩, marked, id⟩

/-- The packet history after a timer resend of `[start, finish)`: the resent
positions have the new packet as their last, every other stored position
keeps its own. -/
theorem FlightAtWireCut.retransmitted_data {law : PoolProofs.Lawful eR eM}
    {row : conn.Conn B E} {after : flight.Flight E}
    {agreed : Agreed} {trace : List (Entry Message)}
    {start finish : Nat} {packet : Tx} {mark : SendMore}
    (history : FlightAtWireCut law row agreed trace)
    (cut : RetransmittedCut law row.flight after start finish)
    (wireSend : streamSend agreed (proj trace) packet.seg = true)
    (coverage : ∀ i pos, i < after.len.val → row.send.una.val ≤ pos →
      (flightGroupAt law after i).1 ≤ pos → pos < (flightGroupAt law after i).2.1 →
      occupies packet.seg (UInt32.ofNat pos) = decide (start ≤ pos ∧ pos < finish))
    (packetBytes : finish - start + flightDataHeaderLen agreed ≤ packet.bytes.length) :
    FlightDataHistory law after row.send.una.val agreed (trace ++ [.sent packet mark]) :=
  history.replace_packet_data cut.groups.packetOrigin wireSend coverage packetBytes

/-- A row whose table was cleared with nothing outstanding: no retry is
armed and no packet is stored. -/
theorem RowPathRetry.of_cleared {law : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    {before : flight.Flight E} {agreed : Agreed} {tr : List (Entry Message)}
    (closed : row.send.una = row.send.max)
    (cleared : row.flight = TcpEffect.flightCleared before) :
    RowPathRetry law row agreed tr :=
  RowPathRetry.of_idle (FlightAtWireCut.of_cleared closed cleared)
    (by rw [cleared]) (by rw [cleared]) (.of_empty (by rw [cleared]; rfl))

end TcpLayerPathRetry
