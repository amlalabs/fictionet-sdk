import Http1Engine.Effect.Http1.DecoderPath
import Http1Engine.Lemmas.Runs.Server.Inv
import Http1DecoderRespExists
import Http1DecoderHeadScan

open Aeneas Aeneas.Std Result fictionet_proto_http1 http1.decoder
open Http1EnginePorts Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1Spec Http1Spec.Ref Http1Rfc Http1Rfc.Lines
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel

set_option autoImplicit false

namespace Http1EngineReturns

variable {H L : Usize} {d next : Decoder H L} {st : Step} {seg : Slice U8}

structure DecoderBounds (d : Decoder H L) : Prop where
  fits : Http1BridgeDecoder.Fits d.config.limits d.server H.val L.val
  head : http1.decoder.bounds d.config.limits d.server true = ok d.head_bounds
  trailers : http1.decoder.bounds d.config.limits d.server false = ok d.trailer_bounds

theorem DecoderBounds.transfer (valid : DecoderBounds d) (info : DecoderMeta d next) :
    DecoderBounds next := by
  constructor <;> rw [info.config, info.server]
  · exact valid.fits
  · rw [info.head_bounds]
    exact valid.head
  · rw [info.trailer_bounds]
    exact valid.trailers

theorem initial_bounds {config} {server : Bool}
    (made : (if server then Decoder.impl.server H L config else Decoder.client H L config) =
      ok (some d)) : DecoderBounds d ∧ Offer.BodyStart d := by
  have created : Decoder.new H L config server = ok (some d) := by cases server <;> exact made
  rw [Http1DecoderBody.new_eq, Http1BridgeDecoder.fits_spec, bind_ok] at created
  split at created
  · rename_i fits
    obtain ⟨_, _, created⟩ := bind_eq_ok.mp created
    obtain ⟨_, head, created⟩ := bind_eq_ok.mp created
    obtain ⟨_, trailers, created⟩ := bind_eq_ok.mp created
    iterate 2 obtain ⟨_, _, created⟩ := bind_eq_ok.mp created
    cases Option.some.inj (ok_eq_ok.mp created)
    exact ⟨⟨of_decide_eq_true fits, head, trailers⟩, by simp [Offer.BodyStart, Offer.Plain]⟩
  cases ok_eq_ok.mp created

def headProfile (d : Decoder H L) : LB :=
  let lim := serverLim d.config.limits
  if d.server then srvLB lim else cltB lim

theorem DecoderBounds.profile (valid : DecoderBounds d) :
    lbOf true d.head_bounds = headProfile d := by
  unfold headProfile
  have bounds := valid.head
  have fits := valid.fits
  cases srv : d.server <;> rw [srv] at bounds fits
  · have need := fits.2.1
    simp only [Http1BridgeDecoder.respNeed, Bool.false_eq_true, ↓reduceIte] at need
    have := usize_le H
    exact lbOf_client d.config.limits _ _ bounds (by omega) rfl rfl
  · exact lbOf_server d.config.limits _ _ bounds rfl rfl rfl rfl

/-- The scanner has read exactly an undecided prefix of the current head. -/
inductive PrefixAt (d : Decoder H L) (B : LB) : Prop where
  | scan {bd : http1.lines.Bounds} {q : Bytes} (spec : ScanSpec L B bd)
      (head : HeadAt spec d q)
      (tracked : ∀ w st rows, spec.Inv w st rows → Tracks B w st rows)
      (stop : ∀ q w f st rows, spec.Stop q w f st rows → StopAt B q w f st rows)

def HeadReady (d : Decoder H L) : Prop :=
  d.state = .Head → PrefixAt d (headProfile d)

theorem DecoderBounds.restart (valid : DecoderBounds d) (run : d.begin = ok next) :
    DecoderBounds next ∧ HeadReady next := by
  rw [Http1DecoderBody.begin_eq] at run
  obtain ⟨scanner, newScan, eq⟩ := bind_eq_ok.mp run
  cases ok_eq_ok.mp eq
  refine ⟨⟨valid.fits, valid.head, valid.trailers⟩, fun _ => ?_⟩
  have shaped := bounds_shape _ _ _ _ valid.head
  have capacity := bounds_capacity _ _ _ _ _ _ valid.fits valid.head
  have nilMore : (ref (headProfile d) []).out = .more := by
    unfold headProfile
    split
    · exact ref_nil_more _
    · exact ref_nil_more_client _
  rw [← valid.profile] at nilMore
  let S := scanSpec_tracks true d.head_bounds shaped capacity
  change PrefixAt _ (headProfile d)
  rw [← valid.profile]
  refine .scan (q := []) S ?_ (fun _ _ _ h => h) (fun _ _ _ _ _ h => h)
  exact {
    state := rfl
    bounds := rfl
    more := nilMore
    store := Or.inl ⟨rfl, rfl, S.fresh scanner _ newScan⟩ }

end Http1EngineReturns
