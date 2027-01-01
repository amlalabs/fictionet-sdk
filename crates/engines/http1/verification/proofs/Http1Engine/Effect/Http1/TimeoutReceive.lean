import Http1Engine.Effect.Http1.TimeoutTurn
import Http1Engine.Effect.Http1.WakeWork
import Http1Engine.Effect.Http1.RoomBelow
import Http1Engine.Effect.Http1.TakeEvent

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EnginePorts
open Http1EngineLengthBody (bind_eq_ok)
open fictionet_core (Time)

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

variable {cfg : Config} {old : Times} {t : Time}
variable {event : fictionet_interface_byte_stream.Event B}

private theorem early (s : Engine) (before : ∀ duration, s.config.idle_timeout = some duration →
    s.now.val < s.last_activity.val + duration.val) :
    rules.Http1.timed_out aR aM cB hH kK cC s = ok false := by
  obtain ⟨idle, deadline, origin⟩ := wake_idle_origin aR aM cB hH kK cC s
  rw [rules.Http1.timed_out, deadline, bind_ok]
  cases idle with
  | none => rfl
  | some due =>
    rcases origin with eq | ⟨duration, setting, sum⟩
    · cases eq
    have spec := U64.checked_add_bv_spec s.last_activity duration
    rw [← sum] at spec
    have beforeDue : s.now < due := by
      have bound := before duration setting
      have exactSum : due.val = s.last_activity.val + duration.val := spec.2.1
      scalar_tac
    simp [not_le.mpr beforeDue]

private theorem received {len stamp}
    (arrival : Arrival aR aM cB hH kK cC s len stamp) :
    stamp = s.last_activity ∨ stamp = s.now := by
  unfold Arrival at arrival
  split at arrival
  · obtain ⟨late, _, eq⟩ := arrival
    cases late <;> simp [eq]
  · exact .inl arrival

theorem feed_frame (run : rules.Http1.receive_stream aR aM cB hH kK cC s event = ok next) :
    next.config = s.config ∧ next.now = s.now ∧ next.write = s.write ∧
      (next.last_activity = s.last_activity ∨ next.last_activity = s.now) := by
  cases (http1_take_below_iff aR aM cB hH kK cC _ _ _).mp run <;>
    grind only [→ received]

private theorem activity (empty : s.segment = none)
    (run : rules.Http1.receive_stream aR aM cB hH kK cC s event = ok next)
    (arrival : ArrivalDue aR s.config ⟨s.now, s.last_activity, none⟩ (Machines.moment s.now) event) :
    next.last_activity = s.now := by
  revert arrival
  simp only [ArrivalDue, forall_exists_index, and_imp]
  intro span len backing eq length size positive fits small before
  subst event
  simp only [max_self] at before
  have fresh := early aR aM cB hH kK cC s before
  cases (http1_take_below_iff aR aM cB hH kK cC _ _ _).mp run
  case dataOverrun =>
    rename_i other eq n blen read sized bad _
    cases eq
    cases Result.ok_injective (read.symm.trans length)
    cases Result.ok_injective (sized.symm.trans size)
    simp [empty, core.option.Option.is_some, not_lt.mpr fits, not_lt.mpr small] at bad
  case dataLoaded =>
    rename_i other eq n blen read sized _ _ _ _ stamp whenLoaded _
    cases eq
    cases Result.ok_injective (read.symm.trans length)
    have pos := ne_of_gt positive
    simp [Arrival, pos, fresh] at whenLoaded
    subst next
    exact whenLoaded
  all_goals contradiction

theorem receive_update (record : Recorded cfg old s) (safe : WriterSafe s)
    (run : Http1.take_below aR aM cB hH kK cC s t event = ok (.Ok (), next)) :
    ∃ m, Update aR cfg s next old (.below t event) m ∧ Recorded cfg m next := by
  obtain ⟨timed, fed, did, turn⟩ := take_event_readback aR aM cB hH kK cC _ _ _ _ run
  have time := turn.time
  rw [time_max, ok.injEq] at time
  subst timed
  have fedSafe := WriterSafe.stream aR aM cB hH kK cC turn.feed safe
  obtain ⟨cfgIn, nowIn, writeIn, stampIn⟩ := feed_frame aR aM cB hH kK cC turn.feed
  obtain ⟨config, clock, stamp, keep⟩ := (WriterSafe.settle (origin := WriterSafe.originOf fed) aR aM cB hH kK cC turn.settle
    (WriterSafe.watch (request := false) fedSafe)).2.1
  simp only [Origin.reading, WriterSafe.originOf, cfgIn, nowIn, writeIn] at config clock stamp keep
  have tracks : Tracks (WriterSafe.originOf { s with now := max s.now t.micros } false) next :=
    ⟨config, clock, by grind only [WriterSafe.originOf], keep⟩
  obtain ⟨m, progress, recorded⟩ := progressed record tracks
  refine ⟨m, ⟨progress, ?_⟩, recorded⟩
  intro arrival
  have room := turn.room
  rw [room_below_eq, ok.injEq] at room
  have empty : s.segment = none := by simpa using (Bool.and_eq_true _ _).mp room |>.2
  have fresh := activity (s := { s with now := max s.now t.micros }) aR aM cB hH kK cC empty turn.feed (by
    simpa only [ArrivalDue, record.settings, record.stamp, record.clock, max_self] using arrival)
  rw [← recorded.stamp, ← record.clock]
  exact stamp.elim (fun eq => eq.trans fresh) id

end Http1Timeout
