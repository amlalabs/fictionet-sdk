import TcpLayer.Inv.PathRetry.RowRetry
import TcpLayer.Effect.Flight.CancelRetry

/-! # The path retry across a cancelled retry

A retransmission timeout cancels the path retry first (`Flight::cancel_retry`,
`retransmit_timeout`): the stored packets and the FIN packet stay, the retry
interval, the pending mark and the FIN repair are cleared. With no retry
armed the table asks for no reduction, so `RowPathRetry` holds once the
packet history does, and the history reads only the packets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut)

set_option autoImplicit false

namespace TcpLayerPathRetry

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `RowPathRetry` of a row whose retry was cancelled, against the same log:
the table keeps its packets, SND.UNA, SND.MAX and the sent FIN are kept. -/
theorem RowPathRetry.cancelled {law : PoolProofs.Lawful eR eM} {before after : conn.Conn B E}
    {agreed : Agreed} {tr : List (Entry Message)}
    (retry : RowPathRetry law before agreed tr)
    (tracked : after.flight = TcpEffect.flightCancelled before.flight)
    (una : after.send.una = before.send.una) (max : after.send.max = before.send.max)
    (fin : after.incarnation.send.fin = before.incarnation.send.fin) :
    RowPathRetry law after agreed tr := by
  have once := retry.once.frame (after := after) (es := [])
    (fun packet => by rw [tracked] at packet; exact packet) (by rw [una]) (by rw [tracked])
    (fun _ => by rw [show after.send.fin = before.send.fin from fin]) Inert.nil
  rw [List.append_nil] at once
  refine RowPathRetry.of_idle ⟨?_, ?_, ?_⟩ (by rw [tracked]) (by rw [tracked]) once
  · rw [una, max]
    exact retry.history.outstanding
  · rw [tracked, una]
    exact retry.history.dataLast
  · intro at_ sent low stored
    rw [tracked] at stored ⊢
    rw [fin] at sent
    rw [una] at low
    exact retry.history.finLast at_ sent low stored

variable {Bf Rn : Type}
  {eR' : core.convert.AsRef Rn (Slice assemble.Run)} {eM' : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwE : PoolProofs.Lawful eR' eM'}

/-- `RowRetry` across a step that cancels the retry and logs entries that
are neither segments of ours nor path confirmations, with every position
from SND.UNA to SND.MAX still outstanding in the new log. -/
theorem RowRetry.cancelled {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (retry : RowRetry lwE row (init ++ [inc]))
    (tracked : row'.flight = TcpEffect.flightCancelled row.flight)
    (una : row'.send.una = row.send.una) (max : row'.send.max = row.send.max)
    (fin : row'.incarnation.send.fin = row.incarnation.send.fin)
    (state : HasFourTuple row'.state → HasFourTuple row.state)
    (agreed : inc'.agreed = inc.agreed) (log : entries inc'.log = entries inc.log ++ es)
    (outstanding : HasFourTuple row'.state →
      ∀ pos : Nat, row'.send.una.val ≤ pos → pos < row'.send.max.val →
        TcpProtoSpec.outstanding (sndState inc'.agreed (proj (entries inc'.log)))
          (UInt32.ofNat pos) = true)
    (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m)
    (unconfirmed : ∀ e ∈ es, ∀ t n, e ≠ .wire (.pathMtuConfirmed t n)) :
    RowRetry lwE row' (init ++ [inc']) :=
  RowRetry.snoc fun four => by
    have out := outstanding four
    rw [agreed, log] at out ⊢
    exact ((retry.last (state four)).cancelled tracked una max fin).quiet rfl rfl rfl rfl rfl
      out unsent unconfirmed

end TcpLayerPathRetry
