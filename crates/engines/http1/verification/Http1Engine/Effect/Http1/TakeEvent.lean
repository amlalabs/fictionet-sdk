module
public import Http1Engine.Effect.Http1.SettleLoop
import all FictionetEngineHttp1.Groups.Http1_take_event
@[expose] public section

/-! # Effect of taking one stream event -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)

namespace Http1EngineRuns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

structure TakeEventReadback (s timed fed s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B) (did : Bool) : Prop where
  time : rules.Http1.time aR aM cB hH kK cC s now = ok timed
  feed : rules.Http1.take_below aR aM cB hH kK cC timed ev = ok fed
  settle : Http1.settle aR aM cB hH kK cC fed = ok (did, s')

/-- The clock, input and settle calls made by a successful `take_event`. -/
theorem take_event_readback (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B)
    (h : Http1.take_event aR aM cB hH kK cC s now ev = ok s') :
    ∃ timed fed did, TakeEventReadback aR aM cB hH kK cC s timed fed s' now ev did := by
  unfold Http1.take_event at h
  simp only [bind_eq_ok, Prod.exists, uncurry_apply_pair, ok_eq_ok] at h
  obtain ⟨timed, htime, fed, hrest⟩ := h
  obtain ⟨hfeed, did, settled, hrest⟩ := hrest
  obtain ⟨hsettle, hresult⟩ := hrest
  subst settled
  exact ⟨timed, fed, did, { time := htime, feed := hfeed, settle := hsettle }⟩

end Http1EngineRuns
