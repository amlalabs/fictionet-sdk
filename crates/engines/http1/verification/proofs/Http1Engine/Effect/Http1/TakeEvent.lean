module
public import Http1Engine.Effect.Http1.SettleLoop
import all FictionetEngineHttp1.Groups.Http1_take_below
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
  room : rules.Http1.room_below aR aM cB hH kK cC s = ok true
  time : rules.Http1.time aR aM cB hH kK cC s now = ok timed
  feed : rules.Http1.receive_stream aR aM cB hH kK cC timed ev = ok fed
  settle : Http1.settle aR aM cB hH kK cC fed = ok (did, s')

/-- The clock, input and settle calls made by a successful `take_below`. -/
theorem take_event_readback (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (now : fictionet_core.Time) (ev : fictionet_interface_byte_stream.Event B)
    (h : Http1.take_below aR aM cB hH kK cC s now ev = ok (.Ok (), s')) :
    ∃ timed fed did, TakeEventReadback aR aM cB hH kK cC s timed fed s' now ev did := by
  unfold Http1.take_below at h
  rw [bind_eq_ok] at h
  obtain ⟨room, hroom, h⟩ := h
  cases room with
  | false => simp at h
  | true =>
    rw [ite_eq_left (show true = true from rfl), bind_eq_ok] at h
    obtain ⟨timed, htime, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨fed, hfeed, h⟩ := h
    rw [bind_eq_ok] at h
    obtain ⟨⟨did, settled⟩, hsettle, hresult⟩ := h
    simp only [uncurry_apply_pair, ok_eq_ok] at hresult
    have equal : settled = s' := congrArg Prod.snd hresult
    subst settled
    exact ⟨timed, fed, did, { room := hroom, time := htime, feed := hfeed, settle := hsettle }⟩

end Http1EngineRuns
