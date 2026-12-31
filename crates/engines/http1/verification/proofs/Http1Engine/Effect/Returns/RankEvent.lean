import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.RankFrame

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts
open fictionet_proto_http1 http1.decoder

private theorem reject_mode {ev base}
    (live : next.connection.live = true)
    (call : rules.Http1.decoded aR aM cB hH kK cC s ev base = ok next)
    (reject : (∃ err, ev = .RejectedHead err) ∨ ∃ err, ev = .RejectedResponse err) :
    readingMessages next.read = 0 := by
  cases (decoded_iff ..).mp call
  case rejHead rejected =>
    cases (server_rejected_iff ..).mp rejected <;> subst next <;> rfl
  case rejResp rejected =>
    obtain ⟨post⟩ := client_rejected_effect aR aM cB hH kK cC _ _ _ rejected
    rw [(close_core aR aM cB hH kK cC _ _ post.pre.close).not_live] at live
    contradiction
  all_goals grind only

theorem silent_close {d after : Decoder HEAD LINES} {st seg}
    (path : DecoderPath d) (run : d.step seg = ok (st, after))
    (zero : st.consumed.val = 0) (silent : st.event = none) (closed : st.stop = some .Close) :
    d.state ≠ .Head := by
  intro head
  obtain ⟨valid, ready⟩ := decoder_state path
  have result := ((head_turn valid ready head seg).2 run).zero zero
  grind only

/-- A step that reports nothing took the whole segment, or it stopped, which
only a client's decoder does without a word. -/
theorem step_silent {d after : Decoder HEAD LINES} {st seg} (path : DecoderPath d)
    (live : ∀ a, d.state ≠ .Stopped a) (run : d.step seg = ok (st, after))
    (silent : st.event = none) :
    (st.stop = none ∧ st.consumed.val = seg.length) ∨ (st.stop = some .Close ∧ d.server = false) := by
  by_cases head : d.state = .Head
  · obtain ⟨valid, ready⟩ := decoder_state path
    have result := (head_turn valid ready head seg).2 run
    exact .inl ⟨result.quiet silent, result.eats silent (result.quiet silent)⟩
  · obtain ⟨_, read, result⟩ := body_turn (reached_body path head) head seg
    cases ok_eq_ok.mp (run.symm.trans read)
    have out := (decoder_step_body d seg head live run).out
    by_cases stopped : st.stop = none
    · exact .inl ⟨stopped, result.eats silent stopped⟩
    · exact .inr ⟨out.none_stop_close silent stopped,
        by simpa using fun server => out.server_stop_event server stopped silent⟩

theorem event_zero {start : Http1 B H K C HEAD LINES PENDING USER WIRE} {d after : Decoder HEAD LINES} {st seg ev base}
    (path : DecoderPath d) (run : d.step seg = ok (st, after))
    (event : st.event = some ev) (zero : st.consumed.val = 0)
    (live : next.connection.live = true)
    (call : rules.Http1.decoded aR aM cB hH kK cC start ev base = ok next) :
    st.stop ≠ none ∧ (∀ sp, ev ≠ .Content sp) ∧
      (d.state ≠ .Head ∨ readingMessages next.read = 0) := by
  by_cases head : d.state = .Head
  · obtain ⟨valid, ready⟩ := decoder_state path
    have result := ((head_turn valid ready head seg).2 run).zero zero
    have rejection := result.resolve_left (by grind only)
    rw [event] at rejection
    have failures : (∃ err, ev = .RejectedHead err) ∨ ∃ err, ev = .RejectedResponse err := by
      simpa only [Option.some.injEq] using rejection.2
    have mode := reject_mode aR aM cB hH kK cC live call failures
    exact ⟨rejection.1, by grind only, .inr mode⟩
  · obtain ⟨pair, read, result⟩ := body_turn (reached_body path head) head seg
    have progress := result.progress
    cases ok_eq_ok.mp (run.symm.trans read)
    have result := progress zero (by simp [event])
    exact ⟨result.1, fun sp h => result.2 sp (by rw [event, h]), .inl head⟩

end Http1EngineReturns
