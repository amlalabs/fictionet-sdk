import Millis
import Http1Engine.Effect.Timeout.ErrorOutput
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

open Http1EngineReturns
open Http1EngineRules

private theorem capacity {cfg opened turns} (run : Run driver cfg opened turns s) :
    6 ≤ WIRE.val := by
  induction run with
  | start made => exact (opening_room aR aM cB hH kK cC made).2
  | more _ _ ih => exact ih

private theorem error_due {row : connection.Info} (space : Space s 4)
    (server : s.server = true) (ready : s.write = .Ready)
    (first : Oldest s row) (err : row.error ≠ none) :
    rules.Http1.own_work aR aM cB hH kK cC s = ok (some .SendError) := by
  have owed : connection.Rules.owed s.rules = ok .Error :=
    (owed_iff ..).mpr (.error first.1 (not_le_of_gt first.2.1) row first.2.2
      (Option.isSome_iff_ne_none.mpr err) rfl)
  exact (own_work_iff ..).mpr
    (.sendError ((regular_room ..).mpr space) server ready owed rfl)

private theorem wake_now (live : s.connection.live = true) (below : s.below ≠ .Failed)
    (budget : s.rules.pending.val + 2 ≤ Usize.max)
    (work : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .SendError)) :
    rules.Http1.wake aR aM cB hH kK cC s = ok (some (Machines.moment 0#u64)) := by
  obtain ⟨_, read⟩ := wake_readable aR aM cB hH kK cC s budget
  have enabled : rules.Http1.enabled aR aM cB hH kK cC s = ok true := by
    unfold rules.Http1.enabled
    rw [ite_eq_left live]
    cases b : s.below
    case Failed => contradiction
    all_goals
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      simp only [← b]
      rw [work, bind_ok, read, bind_ok]
      rfl
  simp [rules.Http1.wake, enabled, Machines.zero_eq]

theorem http1_error_space (ops : Supplied aR aM cB hH kK cC) : ErrorSpace driver := by
  intro cfg opened turns s run live server ready front
  have covered := history_of_run aR aM cB hH kK cC run
  obtain ⟨ws, held, _, order⟩ := covered.safe.1.2
  have nil := order front
  subst ws
  have room : Space s 4 := by
    have users := (public_safe aR aM cB hH kK cC run live).1
    have size := capacity aR aM cB hH kK cC run
    constructor
    · cases r : s.read <;> simp only [r, ready] at users <;> omega
    · rw [held.1, List.length_nil]; omega
  refine ⟨room, fun below row first err => ?_⟩
  have pending : s.rules.pending.val ≤ PENDING.val := covered.safe.2.pending
  have enough := covered.capacity
  have work := error_due aR aM cB hH kK cC room server ready first err
  refine ⟨wake_now aR aM cB hH kK cC live below (by scalar_tac) work, fun now => ?_⟩
  let timed := {s with now := max s.now now.micros}
  have duty := error_due aR aM cB hH kK cC (s := timed) room server ready first err
  have old : connection.Rules.oldest timed.rules = ok (some row) :=
    (oldest_iff ..).mpr (.some first.1 (not_le_of_gt first.2.1) _ first.2.2 rfl)
  have inv := public_invariant aR aM cB hH kK cC run
  obtain ⟨_, hit⟩ := inv.saved live (by have := first.1; scalar_tac)
  obtain ⟨mid, sent⟩ := send_error_returns aR aM cB hH kK cC ops (s := timed) covered.safe.1 old
  have effect := error_output aR aM cB hH kK cC (s := timed) front
    (QueueProofs.is_empty_spec _ _ held) err hit sent
  have drive := (drive_iff aR aM cB hH kK cC timed mid true).mpr (.sendError rfl row duty old sent)
  have advance := (advance_iff aR aM cB hH kK cC timed mid true).mpr (.drove live below drive rfl)
  constructor
  · exact first_rule aR aM cB hH kK cC advance effect
  obtain ⟨⟨did, final⟩, step⟩ := step_returns aR aM cB hH kK cC s ops run now
  cases did
  · have no := quiet_advance aR aM cB hH kK cC step
    cases Result.ok_injective (advance.symm.trans no)
  exact ⟨_, step⟩

end Http1Timeout
