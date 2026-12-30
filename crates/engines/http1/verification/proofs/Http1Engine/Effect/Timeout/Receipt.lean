import Http1Engine.StepActivity
import Http1Engine.StepWait
import Http1Engine.Effect.Returns.RunPublic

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

/-- A body descriptor installed by either reader delivers its content. -/
def Delivers (r : Read) : Prop :=
  ∀ rd, r = .Body rd → rd.discard = false

/-- During a turn an existing send may be stopped or released. -/
inductive WriteChange (before after : Write)
    (q r : fictionet_core.queue.Queue (Event B) USER) : Prop where
  | same (eq : after = before)
  | stop (ended : after = .Ended)
  | release (w : Sending) (body : before = .Body w)
      (cleared : after = .Body { w with waiting := none })
      (notice : ∃ events, Pushed q r events ∧ .BodyMayProceed w.number ∈ events)

abbrev Writer (s next : Engine) := WriteChange s.write next.write s.user next.user

/-- The clock and the queue suffix agree on whether the read
delivered anything. Ordinary reads do not drain the transport. -/
inductive ReadEvents (now before after : Time) (front front' : Option (Wire B))
    (wire wire' : fictionet_core.queue.Queue (Wire B) WIRE)
    (q r : fictionet_core.queue.Queue (Event B) USER) : Prop where
  | delivered (stamp : after = now) {es} (push : Pushed q r es)
      (message : ∃ e ∈ es, Message e)
  | quiet (stamp : after = before) (headEq : front' = front)
      (wireEq : wire' = wire) {es} (push : Pushed q r es)
      (noise : ∀ e ∈ es, ¬ Message e)

abbrev ReadMark (s next : Engine) :=
  ReadEvents s.now s.last_activity next.last_activity s.front next.front
    s.wire next.wire s.user next.user

def Receipt (s next : Engine) : Prop :=
  Writer s next ∧ (next.connection.live = true → Delivers next.read ∧ ReadMark s next)

theorem Receipt.close (dead : next.connection.live = false) (ended : next.write = .Ended) :
    Receipt s next :=
  ⟨.stop ended, by simp [dead]⟩

theorem Receipt.same (write : next.write = s.write) (read : Delivers next.read)
    (stamp : next.last_activity = s.last_activity) (front : next.front = s.front)
    (wire : next.wire = s.wire) (user : next.user = s.user) : Receipt s next :=
  ⟨.same write, fun _ => ⟨read, .quiet stamp front wire (es := []) (user ▸ Pushed.refl _) (by simp)⟩⟩

theorem Receipt.id (read : Delivers s.read) : Receipt s s :=
  .same rfl read rfl rfl rfl rfl

theorem Receipt.active (write : Writer s next) (read : Delivers next.read)
    (stamp : next.last_activity = s.now) {es : List (Event B)}
    (push : Pushed s.user next.user es) {e : Event B} (mem : e ∈ es) (msg : Message e) :
    Receipt s next :=
  ⟨write, fun _ => ⟨read, .delivered stamp push ⟨e, mem, msg⟩⟩⟩

theorem Receipt.quiet (write : Writer s next) (read : Delivers next.read)
    (stamp : next.last_activity = s.last_activity) (front : next.front = s.front)
    (wire : next.wire = s.wire) {es : List (Event B)} (push : Pushed s.user next.user es)
    (noise : ∀ e ∈ es, ¬ Message e) : Receipt s next :=
  ⟨write, fun _ => ⟨read, .quiet stamp front wire push noise⟩⟩

theorem Writer.then_same {mid : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (write : Writer s mid) (same : next.write = mid.write)
    {es : List (Event B)} (push : Pushed mid.user next.user es) : Writer s next := by
  cases write with
  | same eq => exact .same (same.trans eq)
  | stop ended => exact .stop (same.trans ended)
  | release w body cleared h =>
    obtain ⟨_, sent, notice⟩ := h
    exact .release w body (same.trans cleared) ⟨_, sent.trans push, List.mem_append_left _ notice⟩

theorem Receipt.after {mid : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (before : Receipt s mid) (same : next.write = mid.write)
    (live : next.connection.live = true → mid.connection.live = true)
    (read : Delivers mid.read → Delivers next.read)
    (stamp : next.last_activity = mid.last_activity) (front : next.front = mid.front)
    (wire : next.wire = mid.wire) {es : List (Event B)}
    (push : Pushed mid.user next.user es) (noise : ∀ e ∈ es, ¬ Message e) : Receipt s next := by
  refine ⟨before.1.then_same same push, fun up => ?_⟩
  obtain ⟨delivers, mark⟩ := before.2 (live up)
  refine ⟨read delivers, ?_⟩
  cases mark with
  | delivered st pre yes =>
    obtain ⟨e, mem, msg⟩ := yes
    exact .delivered (stamp.trans st) (pre.trans push) ⟨e, List.mem_append_left _ mem, msg⟩
  | quiet st fr wr pre none =>
    exact .quiet (stamp.trans st) (front.trans fr) (wire.trans wr) (pre.trans push)
      (fun e mem => (List.mem_append.mp mem).elim (none e) (noise e))

structure Fixed (s next : Engine) : Prop where
  write : next.write = s.write
  read : next.read = s.read
  connection : next.connection = s.connection
  stamp : next.last_activity = s.last_activity
  now : next.now = s.now
  front : next.front = s.front
  wire : next.wire = s.wire
  segment : next.segment = s.segment

theorem emit_frame {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    Fixed s next := by
  cases (emit_iff ..).mp run <;> subst next <;> constructor <;> rfl

theorem emitted {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next)
    (space : s.user.len.val < USER.val) : Pushed s.user next.user [ev] :=
  ((emit_core aR aM cB hH kK cC _ _ _ run).2.resolve_right
    (fun h => (Nat.not_le_of_gt space) h.1)).2

theorem closed (run : rules.Http1.close aR aM cB hH kK cC s = ok next) :
    next.connection.live = false ∧ next.write = .Ended :=
  let h := close_core aR aM cB hH kK cC _ _ run
  ⟨h.not_live, h.write⟩

end Http1Timeout
