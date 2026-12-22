module
public import Http1Engine.Effect.Http1.OwnWork
public import Http1Engine.Effect.Http1.Tick
public import Http1Engine.Effect.Http1.FinishServer
public import Http1Engine.Effect.Http1.Timeout
public import Http1Engine.Effect.Http1.SendError
public import Http1Engine.Effect.Http1.ContinueNow
import all FictionetEngineHttp1.Groups.rules_Http1_drive
@[expose] public section

/-! # Effect lemma for `rules.Http1.drive` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.drive`. -/
inductive DriveOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) : Prop where
  | none (hb : b = false) (eq : s' = s)
      (how : rules.Http1.own_work aR aM cB hH kK cC s = ok none)
  | tick (hb : b = true)
      (how : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .Tick))
      (htick : rules.Http1.tick aR aM cB hH kK cC s = ok s')
  | sendErrorNone (hb : b = true) (eq : s' = s)
      (how : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .SendError))
      (ho : connection.Rules.oldest s.rules = ok none)
  | sendError (hb : b = true) (exchange : connection.Info)
      (how : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .SendError))
      (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (hse : rules.Http1.send_error aR aM cB hH kK cC s exchange = ok s')
  | continueNowNone (hb : b = true) (eq : s' = s)
      (how : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .ContinueNow))
      (ho : connection.Rules.oldest s.rules = ok none)
  | continueNow (hb : b = true) (exchange : connection.Info)
      (how : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .ContinueNow))
      (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (hcn : rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok s')
  | finishServer (hb : b = true)
      (how : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .FinishServer))
      (hfs : rules.Http1.finish_server aR aM cB hH kK cC s = ok s')
  | timeout (hb : b = true)
      (how : rules.Http1.own_work aR aM cB hH kK cC s = ok (some .Timeout))
      (hto : rules.Http1.timeout aR aM cB hH kK cC s = ok s')

/-- Two-way effect lemma for `rules.Http1.drive`. -/
theorem drive_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) :
    rules.Http1.drive aR aM cB hH kK cC s = ok (b, s') ↔
      DriveOutcome aR aM cB hH kK cC s s' b := by
  unfold rules.Http1.drive
  constructor
  · intro h
    ok_simp h; obtain ⟨ow, how, h⟩ := h
    cases ow with
    | none =>
      ok_simp h; obtain ⟨rfl, rfl⟩ := h
      exact .none rfl rfl how
    | some work =>
      cases work with
      | Tick =>
        ok_simp h; obtain ⟨s1, htick, h⟩ := h; obtain ⟨rfl, rfl⟩ := h
        exact .tick rfl how htick
      | SendError =>
        ok_simp h; obtain ⟨o1, ho1, h⟩ := h
        cases o1 with
        | none =>
          ok_simp h; obtain ⟨rfl, rfl⟩ := h
          exact .sendErrorNone rfl rfl how ho1
        | some exchange =>
          ok_simp h; obtain ⟨s1, hse, h⟩ := h; obtain ⟨rfl, rfl⟩ := h
          exact .sendError rfl exchange how ho1 hse
      | ContinueNow =>
        ok_simp h; obtain ⟨o1, ho1, h⟩ := h
        cases o1 with
        | none =>
          ok_simp h; obtain ⟨rfl, rfl⟩ := h
          exact .continueNowNone rfl rfl how ho1
        | some exchange =>
          ok_simp h; obtain ⟨s1, hcn, h⟩ := h; obtain ⟨rfl, rfl⟩ := h
          exact .continueNow rfl exchange how ho1 hcn
      | FinishServer =>
        ok_simp h; obtain ⟨s1, hfs, h⟩ := h; obtain ⟨rfl, rfl⟩ := h
        exact .finishServer rfl how hfs
      | Timeout =>
        ok_simp h; obtain ⟨s1, hto, h⟩ := h; obtain ⟨rfl, rfl⟩ := h
        exact .timeout rfl how hto
  · intro h
    cases h with
    | none hb eq how => rw [how, Std.bind_ok]; simp [hb, eq]
    | tick hb how htick => rw [how, Std.bind_ok, htick, Std.bind_ok]; simp [hb]
    | sendErrorNone hb eq how ho => rw [how, Std.bind_ok, ho, Std.bind_ok]; simp [hb, eq]
    | sendError hb exchange how ho hse => rw [how, Std.bind_ok, ho, Std.bind_ok]; dsimp only; rw [hse, Std.bind_ok]; simp [hb]
    | continueNowNone hb eq how ho => rw [how, Std.bind_ok, ho, Std.bind_ok]; simp [hb, eq]
    | continueNow hb exchange how ho hcn => rw [how, Std.bind_ok]; dsimp only; rw [ho, Std.bind_ok]; dsimp only; rw [hcn, Std.bind_ok]; simp [hb]
    | finishServer hb how hfs => rw [how, Std.bind_ok, hfs, Std.bind_ok]; simp [hb]
    | timeout hb how hto => rw [how, Std.bind_ok, hto, Std.bind_ok]; simp [hb]

theorem drive_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s')) :
    DriveOutcome aR aM cB hH kK cC s s' b :=
  (drive_iff aR aM cB hH kK cC s s' b).mp h

/-- If `drive` returns `false`, it left the state unchanged. -/
theorem http1_drive_false_eq (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hdr : rules.Http1.drive aR aM cB hH kK cC s = ok (false, s1)) : s1 = s := by
  match drive_effect aR aM cB hH kK cC s s1 false hdr with
  | .none _ eq _ => exact eq
  | .tick hb .. | .sendErrorNone hb .. | .sendError hb .. | .continueNowNone hb ..
  | .continueNow hb .. | .finishServer hb .. | .timeout hb .. => cases hb

/-- Outcome of `rules.Http1.drive` on a server state. -/
inductive DriveServerOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noop (eq : s' = s)
  | tickBody (w : Sending) (hw : s.write = .Body w)
      (hem : rules.Http1.emit aR aM cB hH kK cC
        { s with write := .Body { w with waiting := none } } (Event.BodyMayProceed w.number) = ok s')
  | sendError (hw : s.write = .Ready) (exchange : connection.Info)
      (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (hse : rules.Http1.send_error aR aM cB hH kK cC s exchange = ok s')
  | continueNow (hw : s.write = .Ready) (exchange : connection.Info)
      (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (how : connection.Rules.owed s.rules = ok connection.Owed.Continue)
      (hcn : rules.Http1.continue_now aR aM cB hH kK cC s exchange = ok s')
  | finishServer (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC s = ok s2)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s2 = ok s')
  | timeout (s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hab : rules.Http1.abandon_response aR aM cB hH kK cC s = ok s2)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC s2 = ok s3)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s3 = ok s')

theorem drive_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (b : Bool)
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s')) :
    DriveServerOutcome aR aM cB hH kK cC s s' := by
  cases drive_effect aR aM cB hH kK cC s s' b h with
  | none _ eq _ => exact .noop eq
  | tick _ _ htick =>
    rcases tick_effect aR aM cB hH kK cC s s' htick with eq | ⟨w, hw, hem⟩
    · exact .noop eq
    · exact .tickBody w hw hem
  | sendErrorNone _ eq _ _ => exact .noop eq
  | sendError _ exchange how ho hse =>
    have hown := own_work_server_owed aR aM cB hH kK cC s hsrv .SendError how
    exact .sendError (hown.1 rfl).1 exchange ho hse
  | continueNowNone _ eq _ _ => exact .noop eq
  | continueNow _ exchange how ho hcn =>
    have hown := own_work_server_owed aR aM cB hH kK cC s hsrv .ContinueNow how
    exact .continueNow (hown.2 rfl).1 exchange ho (hown.2 rfl).2 hcn
  | finishServer _ _ hfs =>
    obtain ⟨s2, hhc, hfc⟩ := finish_server_effect aR aM cB hH kK cC s s' hfs
    exact .finishServer s2 hhc hfc
  | timeout _ _ hto =>
    obtain ⟨ht⟩ := timeout_effect aR aM cB hH kK cC s s' hto
    exact .timeout ht.s_ab ht.s_hc ht.abandon ht.half_close ht.finish_closure

/-- Outcome of `rules.Http1.drive` on a client state. -/
inductive DriveClientOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noop (eq : s' = s)
  | tick (w : Sending) (hw : s.write = .Body w)
      (hem : rules.Http1.emit aR aM cB hH kK cC
        { s with write := .Body { w with waiting := none } } (Event.BodyMayProceed w.number) = ok s')
  | timeout (s_a s_hc : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hab : rules.Http1.abandon_response aR aM cB hH kK cC s = ok s_a)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC s_a = ok s_hc)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s_hc = ok s')

theorem drive_client_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (b : Bool)
    (h : rules.Http1.drive aR aM cB hH kK cC s = ok (b, s')) :
    DriveClientOutcome aR aM cB hH kK cC s s' := by
  cases drive_effect aR aM cB hH kK cC s s' b h with
  | none _ eq _ => exact .noop eq
  | tick _ _ htick =>
    rcases tick_effect aR aM cB hH kK cC s s' htick with eq | ⟨w, hw, hem⟩
    · exact .noop eq
    · exact .tick w hw hem
  | timeout _ _ hto =>
    obtain ⟨ht⟩ := timeout_effect aR aM cB hH kK cC s s' hto
    exact .timeout ht.s_ab ht.s_hc ht.abandon ht.half_close ht.finish_closure
  | sendErrorNone _ _ how _ | sendError _ _ how _ _ | continueNowNone _ _ how _
  | continueNow _ _ how _ _ | finishServer _ how _ =>
    cases own_work_client_kind aR aM cB hH kK cC s hcl _ how with
    | none hc | tick hc | timeout hc => cases hc

end Http1EngineRuns
