import TcpLayer.Lemmas.PathRetry.Ack
import TcpLayer.Effect.Flight.Acknowledge
import TcpLayer.Effect.Flight.AcknowledgeRetry
import TcpLayer.Effect.Flight.CancelRetry
import TcpLayer.Effect.Flight.DiscardAckedGroups

/-! # The packet history across an ACK that drops groups

`Flight::acknowledge` keeps a group only if it was stored before, keeps the
FIN packet length, and never sets the FIN retry flag (`acknowledge_retry`
keeps it or cancels the retry, which clears it). So the last packets on the
wire that backed the old table back the new one, once the log grows only by
entries that are not segments of ours (`FlightAtWireCut.of_acknowledge`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerFlight (FlightAcknowledgeOrigin groupAt_of_run)
open TcpLayerTopHandshakeIcmpSpecs (FlightAtWireCut)

set_option autoImplicit false

namespace TcpLayerPathRetry

/-- `Flight::discard_acked_groups` keeps the FIN retry flag. -/
theorem discard_acked_groups_retry_fin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f f1 : flight.Flight E} {una : U64}
    (run : flight.Flight.discard_acked_groups eR eM f una = ok f1) :
    f1.retry_fin = f.retry_fin := by
  cases (TcpEffect.flight_discard_acked_groups_effect eR eM f una f1).mp run with
  | clear _ cleared =>
    rw [TcpEffect.flight_clear_groups_eq] at cleared
    obtain rfl := Library.ok_inj cleared
    rfl
  | no_arena => rfl
  | trim => rfl

/-- `Flight::acknowledge` never sets the FIN retry flag. -/
theorem acknowledge_retry_fin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {f f' : flight.Flight E} {una : U64} {pending : Bool}
    (run : flight.Flight.acknowledge eR eM f una = ok (pending, f'))
    (retryFin : f'.retry_fin = true) : f.retry_fin = true := by
  match (TcpEffect.flight_acknowledge_effect eR eM f una (pending, f')).mp run with
  | .inactive .. => exact retryFin
  | .active (retry_ok := retried) .. =>
    match (TcpEffect.flight_acknowledge_retry_effect eR eM f una (pending, f')).mp retried with
    | .empty (cancel_ok := cancel) .. =>
      rw [TcpEffect.flight_cancel_retry_eq] at cancel
      obtain rfl := Library.ok_inj cancel
      cases retryFin
    | .past_end (cancel_ok := cancel) .. =>
      rw [TcpEffect.flight_cancel_retry_eq] at cancel
      obtain rfl := Library.ok_inj cancel
      cases retryFin
    | .active_clear_pending (discard_ok := discard) .. =>
      rw [← discard_acked_groups_retry_fin discard]
      exact retryFin
    | .active_keep_pending (discard_ok := discard) .. =>
      rw [← discard_acked_groups_retry_fin discard]
      exact retryFin

variable {B E Message : Type}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The packet history of a row whose table `Flight::acknowledge` cut from the
old row's, SND.UNA not lower and our FIN kept, when the log grows by entries
that are not segments of ours: every stored group and the FIN packet length
are the old table's, and their last packets are the old ones. -/
theorem FlightAtWireCut.of_acknowledge {law : PoolProofs.Lawful eR eM}
    {before after : conn.Conn B E} {agreed : Agreed} {tr es : List (Entry Message)} {ack : U64}
    (history : FlightAtWireCut law before agreed tr)
    (origin : FlightAcknowledgeOrigin law before.flight after.flight ack)
    (una : before.send.una.val ≤ after.send.una.val)
    (fin : ∀ at_ : U64, after.incarnation.send.fin = .Sent at_ →
      before.incarnation.send.fin = .Sent at_)
    (outstanding : ∀ pos : Nat, after.send.una.val ≤ pos → pos < after.send.max.val →
      TcpProtoSpec.outstanding (sndState agreed (proj (tr ++ es))) (UInt32.ofNat pos) = true)
    (unsent : ∀ e ∈ es, ∀ z m, e ≠ .sent z m) :
    FlightAtWireCut law after agreed (tr ++ es) := by
  refine ⟨outstanding, ?_, ?_⟩
  · intro i pos indexed current
    dsimp only
    intro low high
    obtain ⟨old, oldIndex, sameGroup⟩ := groupAt_of_run origin.groups i indexed
    rw [sameGroup] at low high ⊢
    rw [lastTxOf_append_unsent agreed tr es _ unsent]
    exact history.dataLast old pos oldIndex (una.trans current) low high
  · intro at_ lastFin current stored
    rw [origin.finLength] at stored ⊢
    rw [lastTxOf_append_unsent agreed tr es _ unsent]
    have prior : before.send.una.val ≤ at_.val := una.trans current
    exact history.finLast at_ (fin at_ lastFin) prior stored

end TcpLayerPathRetry
