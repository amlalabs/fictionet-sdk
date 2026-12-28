import RttProofs
import FictionetLayerTcp
import TcpLayer.Effect.Arrive.ObserveRtt
import TcpLayer.Effect.Arrive.SampleFromAck
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld

/-! # What an RTT sample keeps of the estimator

A property of the estimator that `begin_data` and every observation keep
(`Keep`) holds after each call that takes a sample (`fit_observe` to
`fit_sample`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Library (ok_inj)

set_option autoImplicit false

namespace TcpLayerRttFit

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What the calls keep of the RTT state: `P` of the configuration and the estimator holds
after `begin_data` and after an RTT observation when it held before. -/
structure Keep (P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop) : Prop where
  begins : ∀ (cfg : fictionet_core.rtt.TcpConfig) (t t' : fictionet_core.rtt.Tcp), P cfg t →
    fictionet_core.rtt.Tcp.begin_data t = ok t' → P cfg t'
  observes : ∀ (cfg : fictionet_core.rtt.TcpConfig) (t t' : fictionet_core.rtt.Tcp)
    (valid : (RttProofs.config cfg).Valid) (sample : RttSpec.Tcp.Sample),
    RttProofs.tcp t' = RttSpec.FiniteTcp.observe ⟨RttProofs.config cfg, valid⟩
      (RttProofs.tcp t) sample →
    P cfg t → P cfg t'

omit iR iM eR eM in
/-- A valid RTT configuration, a bounded estimator, and `P`. -/
structure Fit (P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop)
    (x : conn.Conn B E) : Prop where
  valid : (RttProofs.config x.incarnation.rtt_config).Valid
  bounded : (RttProofs.tcp x.incarnation.rtt).Bounded
  holds : P x.incarnation.rtt_config x.incarnation.rtt

omit iR iM eR eM in
/-- The frame of `Fit`: a row with the same RTT state and configuration. -/
theorem Fit.of {P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop}
    {x d : conn.Conn B E} (h : Fit P x) (rtt : d.incarnation.rtt = x.incarnation.rtt)
    (config : d.incarnation.rtt_config = x.incarnation.rtt_config) : Fit P d where
  valid := by rw [config]; exact h.valid
  bounded := by rw [rtt]; exact h.bounded
  holds := by rw [config, rtt]; exact h.holds

variable {P : fictionet_core.rtt.TcpConfig → fictionet_core.rtt.Tcp → Prop}

theorem fit_observe (keep : Keep P) {x d : conn.Conn B E} {ob : fictionet_core.rtt.TcpSample} {r : U64}
    (h : Fit P x) (run : arrive.Conn.observe_rtt iR iM eR eM x ob = ok (r, d)) : Fit P d := by
  have later : ob.sent_at.val ≤ ob.acknowledged_at.val := by
    cases (TcpEffect.observe_rtt_effect iR iM eR eM x d ob r).mp run with
    | run elapsed _ => exact (Library.sub_ok_val elapsed).1
  obtain ⟨t, _, _, _, again, bounded, observed, -⟩ :=
    TcpLayerTopCloseArriveAckSpec.observe_rtt_total iR iM eR eM x ob later h.valid h.bounded
  rw [again] at run
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj run)
  exact ⟨h.valid, bounded, keep.observes _ _ _ h.valid _ observed h.holds⟩

theorem fit_sent (keep : Keep P) {x d : conn.Conn B E} {sentAt r : U64} (h : Fit P x)
    (run : TcpEffect.SampleSentRun iR iM eR eM x sentAt r d) : Fit P d := by
  cases run with
  | early _ => exact h
  | observed _ observe => exact fit_observe iR iM eR eM keep h observe

theorem fit_own_clock (keep : Keep P) {x d : conn.Conn B E} {una ack r : U64} (h : Fit P x)
    (run : arrive.Conn.sample_own_clock iR iM eR eM x una ack = ok (r, d)) : Fit P d := by
  cases (TcpEffect.sample_own_clock_effect iR iM eR eM x d una ack r).mp run with
  | timed _ _ sample =>
    exact fit_sent iR iM eR eM keep (by exact h.of rfl rfl)
      ((TcpEffect.sample_karn_effect iR iM eR eM x d r).mp sample)
  | passed _ _ | resent _ _ _ => exact h
  | fresh _ _ _ _ sample =>
    exact fit_sent iR iM eR eM keep h ((TcpEffect.sample_sent_effect iR iM eR eM x d _ r).mp sample)

theorem fit_sample (keep : Keep P) {x d : conn.Conn B E}
    {stamps : Option (U32 × U32)} {una ack : U64} (h : Fit P x)
    (run : arrive.Conn.sample_from_ack iR iM eR eM x stamps una ack = ok d) : Fit P d := by
  have counted {y : conn.Conn B E} {pass : Bool} {r : U64} (f : Fit P y) :
      Fit P (TcpEffect.sampled y pass r) := by
    unfold TcpEffect.sampled
    split
    · exact f.of rfl rfl
    · exact f
  cases (TcpEffect.sample_from_ack_effect iR iM eR eM x d stamps una ack).mp run with
  | own _ sample _ => exact counted (fit_own_clock iR iM eR eM keep (by exact h.of rfl rfl) sample)
  | echoed _ none _ _ sample =>
    have f := fit_own_clock iR iM eR eM keep (by exact h.of rfl rfl) none
    cases (TcpEffect.sample_effect iR iM eR eM _ _ _ _).mp sample with
    | rejected _ _ => exact counted f
    | observed _ _ observe => exact counted (fit_observe iR iM eR eM keep f observe)

/-- The estimator `sample_from_ack` leaves is bounded. -/
theorem sample_from_ack_bounded {x d : conn.Conn B E} {stamps : Option (U32 × U32)} {una ack : U64}
    (valid : (RttProofs.config x.incarnation.rtt_config).Valid)
    (bounded : (RttProofs.tcp x.incarnation.rtt).Bounded)
    (run : arrive.Conn.sample_from_ack iR iM eR eM x stamps una ack = ok d) :
    (RttProofs.tcp d.incarnation.rtt).Bounded :=
  (fit_sample (P := fun _ _ => True) iR iM eR eM
    ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => trivial⟩ ⟨valid, bounded, trivial⟩ run).bounded

end TcpLayerRttFit
