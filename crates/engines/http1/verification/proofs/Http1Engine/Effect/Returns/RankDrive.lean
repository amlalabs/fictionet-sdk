import Http1Engine.Effect.Returns.RunPublic
import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.RankError
import Http1Engine.Effect.Returns.RankContinue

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

private theorem selected {action : rules.Own}
    (own : rules.Http1.own_work aR aM cB hH kK cC s = ok (some action)) :
    match action with
    | .Tick => writeTickDue s.now s.write = true
    | .ContinueNow => s.write = .Ready ∧ s.rules.owed = ok .Continue
    | .SendError => s.write = .Ready ∧ s.rules.owed = ok .Error
    | .FinishServer => s.write = .Ready
    | .Timeout => True := by
  cases (own_work_iff ..).mp own with
  | tick _ due eq => cases Option.some.inj eq; exact due
  | sendError | continueNow =>
    rename_i ready due eq
    cases Option.some.inj eq
    exact ⟨ready, due⟩
  | finishServer =>
    rename_i ready _ _ eq
    cases Option.some.inj eq
    exact ready
  | noRoom | timeoutChecked =>
    rename_i time _ eq
    cases time <;> simp at eq
    cases eq
    trivial

def MissingExchange (s : Engine) : Prop :=
  rules.Http1.own_work aR aM cB hH kK cC s = ok (some .SendError) ∧
  s.exchanges.get s.oldest = ok none

theorem drive_progress (live : next.connection.live = true)
    (run : rules.Http1.drive aR aM cB hH kK cC s = ok (true, next)) :
    Less next s ∨ (MissingExchange aR aM cB hH kK cC s ∧ next = s) := by
  cases (drive_iff ..).mp run with
  | none => contradiction
  | tick _ own ran => exact .inl (tick_less aR aM cB hH kK cC (selected aR aM cB hH kK cC own) ran)
  | timeout _ _ ran => exact .inl (timeout_less aR aM cB hH kK cC live ran)
  | finishServer _ own ran =>
    exact .inl (finish_server_less aR aM cB hH kK cC live (selected aR aM cB hH kK cC own) ran)
  | continueNowNone _ _ own absent =>
    obtain ⟨_, due⟩ := selected aR aM cB hH kK cC own
    obtain ⟨_, first⟩ := continue_oldest due
    cases ok_eq_ok.mp (first.symm.trans absent)
  | continueNow =>
    rename_i own _ ran
    obtain ⟨ready, due⟩ := selected aR aM cB hH kK cC own
    exact .inl (continue_less aR aM cB hH kK cC ready due ran)
  | sendErrorNone _ _ own absent =>
    obtain ⟨_, due⟩ := selected aR aM cB hH kK cC own
    obtain ⟨_, first, _⟩ := error_oldest due
    cases ok_eq_ok.mp (first.symm.trans absent)
  | sendError =>
    rename_i own get ran
    obtain ⟨ready, due⟩ := selected aR aM cB hH kK cC own
    obtain ⟨_, first, err⟩ := error_oldest due
    cases Option.some.inj (ok_eq_ok.mp (first.symm.trans get))
    exact (error_less aR aM cB hH kK cC live ready err ran).imp_right fun failed =>
      ⟨⟨own, failed.1⟩, failed.2⟩

theorem RunInv.saved (state : RunInv s) (live : s.connection.live = true)
    (pending : 0 < s.rules.pending.val) : ∃ ex, s.exchanges.get s.oldest = ok (some ex) := by
  obtain ⟨_, hit⟩ := (state.exchanges live).oldest_hit pending
  rw [TableProofs.get_spec]
  cases row : s.exchanges.rows.val[s.oldest.val]? with
  | none => simp [row] at hit
  | some item =>
    cases item with
    | none => simp [row, TableProofs.keyOf] at hit
    | some pair => exact ⟨pair.2, rfl⟩

theorem drive_less (state : RunInv s) (before : s.connection.live = true)
    (live : next.connection.live = true)
    (run : rules.Http1.drive aR aM cB hH kK cC s = ok (true, next)) : Less next s := by
  refine (drive_progress aR aM cB hH kK cC live run).resolve_right ?_
  intro stalled
  obtain ⟨_, due⟩ := selected aR aM cB hH kK cC stalled.1.1
  obtain ⟨_, oldest, _⟩ := error_oldest due
  have present := Http1EngineRules.oldest_ok _ _ oldest
  obtain ⟨_, facts⟩ := present.resolve_left (fun h => by cases h.1)
  obtain ⟨_, saved⟩ := state.saved before (Nat.pos_of_ne_zero facts.pend_ne)
  cases ok_eq_ok.mp (saved.symm.trans stalled.1.2)

end Http1EngineReturns
