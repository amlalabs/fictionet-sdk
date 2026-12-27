import FictionetLayerTcp.Groups.flight_Flight_group
import Library
import TcpLayer.Effect.Flight.CancelRetry
import FictionetLayerTcp.Groups.flight_Flight_begin_retry
import FictionetLayerTcp.Groups.flight_Flight_oversized_loop

/-! # `Flight::begin_retry`, the one place proofs read it

Discards acknowledged groups and starts the retry interval at `una`. An
eligible FIN keeps it active even when there is no oversized data packet.

`flight_begin_retry_effect` states a run as `BeginRetryRun`. This is the only
file that unfolds `flight.Flight.begin_retry`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- What a run of `Flight::begin_retry` answers. -/
inductive BeginRetryRun {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una max mss : U64) : Bool → flight.Flight E → Prop
  /-- No oversized packet found: cancels retry. -/
  | none_oversized {self1 out : flight.Flight E}
      (discard_ok : flight.Flight.discard_acked_groups eR eM self una = ok self1)
      (oversized_none : flight.Flight.oversized eR eM
        { self1 with retry_at := una, retry_end := max, retry_fin := false } una una mss = ok none)
      (cancel_ok : flight.Flight.cancel_retry
        { self1 with retry_at := una, retry_end := max, retry_fin := false } = ok out) :
      BeginRetryRun eR eM self una max mss false out
  /-- An oversized packet exists: keeps `retry_at := una`, `retry_end := max`. -/
  | active {self1 : flight.Flight E} {pkt : assemble.Run}
      (discard_ok : flight.Flight.discard_acked_groups eR eM self una = ok self1)
      (oversized_some : flight.Flight.oversized eR eM
        { self1 with retry_at := una, retry_end := max, retry_fin := false } una una mss = ok (some pkt)) :
      BeginRetryRun eR eM self una max mss false
        { self1 with retry_at := una, retry_end := max, retry_fin := false }
  /-- The last FIN packet was oversized, so a data query is unnecessary. -/
  | fin {self1 : flight.Flight E}
      (discard_ok : flight.Flight.discard_acked_groups eR eM self una = ok self1) :
      BeginRetryRun eR eM self una max mss true
        { self1 with retry_at := una, retry_end := max, retry_fin := true }

/-- The effect lemma of `Flight::begin_retry`, the only proof that unfolds it. -/
theorem flight_begin_retry_effect {E : Type _}
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (self : flight.Flight E) (una max mss : U64) (retryFin : Bool) (out : flight.Flight E) :
    flight.Flight.begin_retry eR eM self una max mss retryFin = ok out ↔
      BeginRetryRun eR eM self una max mss retryFin out := by
  constructor
  · intro h
    unfold flight.Flight.begin_retry at h
    obtain ⟨self1, hdisc, h⟩ := Library.bind_ok_inv h
    cases retryFin with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨o, hover, h⟩ := Library.bind_ok_inv h
      cases o with
      | none =>
        simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte] at h
        exact .none_oversized hdisc hover h
      | some pkt =>
        simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte] at h
        cases Library.ok_inj h
        exact .active hdisc hover
    | true =>
      simp only [↓reduceIte] at h
      cases Library.ok_inj h
      exact .fin hdisc
  · intro run
    unfold flight.Flight.begin_retry
    match run with
    | .none_oversized (discard_ok := hdisc) (oversized_none := hover) (cancel_ok := hcan) =>
      rw [hdisc, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, hover, bind_ok, core.option.Option.is_none,
        Option.isNone, hcan]
    | .active (discard_ok := hdisc) (oversized_some := hover) =>
      rw [hdisc, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, hover, bind_ok, core.option.Option.is_none,
        Option.isNone, Bool.false_eq_true]
    | .fin hdisc =>
      rw [hdisc, bind_ok]
      simp only [↓reduceIte]

theorem flight_begin_retry_fin_eq {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {before after : flight.Flight E} {una max mss : U64} {retryFin : Bool}
    (run : flight.Flight.begin_retry eR eM before una max mss retryFin = ok after) :
    after.retry_fin = retryFin := by
  cases (flight_begin_retry_effect eR eM before una max mss retryFin after).mp run with
  | none_oversized _ _ cancel =>
    rw [flight_cancel_retry_eq] at cancel
    obtain rfl := Library.ok_inj cancel
    rfl
  | active => rfl
  | fin => rfl

end TcpEffect
