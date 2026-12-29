import Http1Engine.Effect.Http1.RetryOfferStep

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1EngineLengthBody (Ok bind_eq_ok ok_eq_ok)
open Http1Bridge http1.lines

set_option autoImplicit false

namespace Http1EnginePorts.Offer

open Http1EngineRuns http1.decoder

variable {H L : Usize} {d next : Decoder H L} {st : Step}

open Http1DecoderBody (new_eq bounds_eq)

theorem Ready.initial {config} {server : Bool}
    (made : (if server then Decoder.impl.server H L config else Decoder.client H L config) =
      ok (some d)) : Ready d := by
  have created : Decoder.new H L config server = ok (some d) := by cases server <;> exact made
  rw [new_eq, Http1BridgeDecoder.fits_spec, bind_ok] at created
  split at created
  · rename_i fits
    have size := of_decide_eq_true fits
    unfold Http1BridgeDecoder.Fits at size
    obtain ⟨_, _, created⟩ := bind_eq_ok.mp created
    obtain ⟨bd, bounds, created⟩ := bind_eq_ok.mp created
    iterate 2 obtain ⟨_, _, created⟩ := bind_eq_ok.mp created
    cases Option.some.inj (ok_eq_ok.mp created)
    intro srv
    change server = true at srv
    subst server
    simp only [bounds_eq, ↓reduceIte] at bounds
    cases ok_eq_ok.mp bounds
    exact ⟨{
      fits := size.1, narrow := by omega, skip := rfl, words := rfl,
      whole := rfl, counts := rfl }, by simp⟩
  cases ok_eq_ok.mp created

theorem Ready.begin (held : Ready d) (run : d.begin = ok next) : Ready next := by
  rw [Decoder.begin, Http1BridgeLines.scanner_new_eq, bind_ok] at run
  cases ok_eq_ok.mp run
  intro server
  refine ⟨(held server).1, fun _ => ?_⟩
  exact {
    raw := Raw.empty _ _, cap := by simp, cursor := by simp, cr := by simp,
    first := by simp, base := by simp }

theorem Ready.response {asked} (held : Ready d)
    (run : Decoder.impl.response d asked = ok next) : Ready next :=
  Ready.begin (d := {d with asked}) held run

end Http1EnginePorts.Offer
