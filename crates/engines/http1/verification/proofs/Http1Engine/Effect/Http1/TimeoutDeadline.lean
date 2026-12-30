import Http1Engine.Effect.Http1.TimeoutQuiet
import Http1Engine.Effect.Http1.WakeReturns
import Http1Engine.Effect.Rules.Owed

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

open Http1EngineRules

theorem sum_eq {a b due : U64} (sum : due.val = a.val + b.val) :
    U64.checked_add a b = some due := by
  obtain ⟨c, run, eq⟩ := TableProofs.ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have same : c = due := UScalar.eq_of_val_eq (eq.trans sum.symm)
  subst c
  simp only [U64.checked_add, core.num.checked_add_UScalar, run]
  rfl

theorem room_for {writes : Usize} :
    rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS writes = ok true ↔
    Space s writes.val := by
  rw [rules.RULE_EVENTS, room_iff, Space]
  constructor
  · intro run
    cases run with
    | userOver _ eq | wireOver _ _ eq | userShort _ _ _ _ _ eq => cases eq
    | checked _ _ _ one lo _ two eq =>
      have a := Http1EngineLengthBody.usub_ok one
      have b := Http1EngineLengthBody.usub_ok two
      have hi := of_decide_eq_true eq.symm
      constructor <;> scalar_tac
  · rintro ⟨users, wires⟩
    obtain ⟨u, sub, width⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := USER) (y := s.user.len) (by scalar_tac))
    obtain ⟨w, less, len⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := WIRE) (y := s.wire.len) (by scalar_tac))
    exact .checked (by scalar_tac) (by scalar_tac) u sub (by scalar_tac) w less
      (decide_eq_true (by scalar_tac)).symm

theorem regular_room :
    rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS rules.RULE_WRITES = ok true ↔
    Space s 4 := by
  rw [room_for, rules.RULE_WRITES]
  rfl

private theorem stop_space (enabled : IdleEnabled s) :
    ∃ writes, rules.Http1.stop_writes aR aM cB hH kK cC s = ok writes ∧
      rules.Http1.room aR aM cB hH kK cC s rules.RULE_EVENTS writes = ok true := by
  have held := enabled.1
  simp only [room_for]
  cases w : s.write <;> cases peer : s.connection.peer_ended <;>
    simp [rules.Http1.stop_writes, w, peer] at held ⊢ <;> exact held

private inductive Front (s : Engine) : Prop where
  | empty (read : connection.Rules.oldest s.rules = ok none) (absent : ∀ row, ¬ Oldest s row)
      (idle : connection.Rules.owed s.rules = ok .Idle)
  | present (row : connection.Info) (first : Oldest s row)
      (read : connection.Rules.oldest s.rules = ok (some row))

private theorem oldest (s : Engine) : Front s := by
  by_cases empty : s.rules.pending = 0#usize
  · exact .empty ((oldest_iff ..).2 (.empty empty rfl)) (by simp [Oldest, empty])
      ((owed_iff ..).2 (.idleEmpty empty rfl))
  by_cases bad : s.rules.start ≥ PENDING
  · exact .empty ((oldest_iff ..).2 (.badStart empty bad rfl))
      (fun _ row => (not_lt_of_ge bad) row.2.1) ((owed_iff ..).2 (.idleBadStart empty bad rfl))
  have inside : s.rules.start.val < s.rules.rows.val.length := by rw [rows_length]; scalar_tac
  have read := List.getElem?_eq_getElem inside
  exact .present _ ⟨empty, lt_of_not_ge bad, read⟩
    ((oldest_iff ..).2 (.some empty bad _ read rfl))

theorem oldest_returns (s : Engine) : ∃ row, connection.Rules.oldest s.rules = ok row := by
  cases oldest s with
  | empty read _ _ | present _ _ read => exact ⟨_, read⟩

theorem no_duty (turn : IdleTurn s) (room : Space s 4)
    (server : s.server = true) (ready : s.write = .Ready) :
    connection.Rules.owed s.rules = ok .Nothing ∨
      (connection.Rules.owed s.rules = ok .Idle ∧
        (s.connection.peer_ended || readIsDiscard s.read) = false) := by
  obtain ⟨clean, running⟩ := turn room server ready
  cases oldest s
  case empty _ absent idle =>
    obtain ⟨peer, read⟩ := running absent
    exact .inr ⟨idle, by rw [peer]; cases e : s.read <;> first | rfl | exact (read e).elim⟩
  rename_i row atFront _
  obtain ⟨error, due⟩ := clean row atFront
  exact .inl ((owed_iff ..).2 (.nothing atFront.1 (not_le_of_gt atFront.2.1) row
    atFront.2.2 error due rfl))

theorem idle_deadline {duration due : U64}
    (set : s.config.idle_timeout = some duration)
    (sum : due.val = s.last_activity.val + duration.val) (enabled : IdleEnabled s) :
    rules.Http1.idle_deadline aR aM cB hH kK cC s = ok (some due) := by
  obtain ⟨writes, count, space⟩ := stop_space aR aM cB hH kK cC enabled
  simp only [rules.Http1.idle_deadline, set, count, space, bind_ok, ↓reduceIte,
    rules_may_close_eq, rules.later, sum_eq sum]
  cases server : s.server
  case false => rfl
  cases front : s.front
  case some => rfl
  cases write : s.write
  case Ended => simp
  all_goals
    obtain ⟨errors, body, incomplete⟩ := enabled.2 server front (by simp [write])
  case Body => exact (body _ write).elim
  cases oldest s with
  | empty none _ _ => simp [errors, none]
  | present row oldestRow someRow => simp [errors, someRow, incomplete row oldestRow]

end Http1Timeout
