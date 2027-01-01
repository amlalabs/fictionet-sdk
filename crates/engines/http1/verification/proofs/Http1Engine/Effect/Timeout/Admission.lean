import Http1Engine.Effect.Timeout.Priority
import Http1Engine.Effect.Timeout.Outcome

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

variable {cfg : Config} {m : Times} {t : Time}

theorem admitted {ev} (empty : s.segment = none)
    (feed : rules.Http1.receive_stream aR aM cB hH kK cC s ev = ok next) :
    Admission aR s.config s.last_activity s ev next := by
  cases (http1_take_below_iff ..).mp feed
  case dataOverrun span eq len backing read size bad _ =>
    subst ev next
    simp only [Admission, read, size, ok.injEq, exists_and_left, exists_eq_left']
    simp [empty, core.option.Option.is_some] at bad
    split
    · rename_i fit; simp at fit; omega
    · trivial
  case dataLoaded span eq len backing read size good held bytes pos stamp clock _ =>
    subst ev next
    simp only [Admission, read, size, ok.injEq, exists_and_left, exists_eq_left']
    simp [empty, core.option.Option.is_some] at good
    rw [ite_eq_left (show len ≤ s.config.stream_segment ∧ backing ≤ s.config.stream_backing from ⟨good.1, good.2⟩)]
    refine ⟨held, bytes, pos, ?_⟩
    simp only [Http1.mk.injEq, true_and]
    unfold Arrival at clock
    split at clock
    · rename_i ne
      obtain ⟨late, check, set⟩ := clock
      have iff := priority_iff aR aM cB hH kK cC (s := s)
      rw [check] at iff
      have different := bne_iff_ne.mp ne
      cases late <;> simp [← iff, different, set]
    · rename_i zero
      have eq : len = 0#usize := by apply UScalar.eq_of_val_eq; simpa using zero
      simp [clock, eq]
  case endedOther =>
    subst ev next
    cases e : s.below <;> simp [Admission, e] <;> first | contradiction | rw [← e]
  case endedOpen => rename_i e _ openStream _; subst ev next; simp [Admission, openStream]
  all_goals subst ev next; simp [Admission]

theorem interval {did} (turn : Turn driver Checked s did next)
    (live : next.connection.live = true) :
    Interval driver s s.last_activity next next.last_activity := by
  induction turn with
  | done stop h => exact .done stop (h.clock.2 live).2
  | more move h tail ih =>
    exact .more move (h.clock.2 (tail.stays_live live)).2 (ih live)

theorem transport_interval {opened turns ev} (run : Run driver cfg opened turns s)
    (call : Http1.take_below aR aM cB hH kK cC s t ev = ok (.Ok (), next))
    (live : next.connection.live = true) :
    let timed := {s with now := max s.now t.micros}
    ∃ fed, Admission aR s.config s.last_activity timed ev fed ∧
      Interval driver fed fed.last_activity next next.last_activity := by
  cases checked_input aR aM cB hH kK cC run call
  rename_i fed _ empty feed turn
  exact ⟨fed, admitted aR aM cB hH kK cC (s := {s with now := max s.now t.micros}) empty feed,
    interval aR aM cB hH kK cC turn live⟩

end Http1Timeout
