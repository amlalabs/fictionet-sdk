import Http1Engine.Effect.Http1.RetryContinue
import Http1Engine.Effect.Http1.RetrySelection

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1EngineRuns Http1EngineRules
open Http1EngineLengthBody (bind_eq_ok)

set_option autoImplicit false

namespace Http1EnginePorts.Response

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}


structure Ready (s : Engine) (info : connection.Info) (facts : fields.Facts) (h : H) (room : B) : Prop where
  queues : RetryQueues s
  refs : ∀ b, ∃ bytes, aR.as_ref b = ok bytes
  writable : ∃ view, aM.as_mut room = ok view
  heads : HeadCalls hH
  clock : ∀ c t, ∃ date, cC.date c t = ok date
  first : connection.Rules.oldest s.rules = ok (some info)
  found : fields.facts_of hH h = ok facts

variable {info : connection.Info} {facts : fields.Facts} {h : H} {room : B}
  {msg : rules.ResponseMessage}

theorem Ready.encode (ready : Ready aR aM hH cC s info facts h room) (response closes) :
    (∃ result, rules.Http1.encode_response aR aM cB hH kK cC s h response room closes = ok result) ↔
      ResponseValidation aR aM cB hH kK cC s h response room closes :=
  encode_response_iff_validation aR aM cB hH kK cC ready.refs ready.writable ready.heads
    ready.clock ready.first ready.found

private theorem after_encode {closes payload next} (ready : Ready aR aM hH cC s info facts h room)
    (encoded : rules.Http1.encode_response aR aM cB hH kK cC s h msg room closes = ok (payload, next)) :
    RetryQueues next ∧ ∃ r, connection.Rules.remove_oldest next.rules = ok r := by
  have same := (encode_response_core aR aM cB hH kK cC s h msg room closes _ encoded).1.rules
  exact ⟨encode_response_retryQueues aR aM cB hH kK cC ready.queues encoded,
    remove (info := info) (by rw [same]; exact ready.first)⟩

private theorem drop_queued (held : RetryQueues s) :
    ∃ next, rules.Http1.drop_oldest aR aM cB hH kK cC s = ok next ∧ RetryQueues next := by
  obtain ⟨next, ran⟩ := drop aR aM cB hH kK cC s
  exact ⟨_, ran, drop_oldest_retryQueues aR aM cB hH kK cC held ran⟩

structure StartedFinal (s : Engine) (close connect : Bool) (kind : http1.head.BodyKind)
    (allowed : Bool) (bytes : fictionet_core.byte_stream.octets.Octets B) where
  r : connection.Rules PENDING
  mid : Engine
  last : Engine
  next : Engine
  sent : connection.Rules.final_sent s.rules close = ok r
  resume : rules.Http1.resume_after_connect aR aM cB hH kK cC { s with rules := r } connect = ok mid
  dropped : rules.Http1.drop_oldest aR aM cB hH kK cC mid = ok last
  started : rules.Http1.start_response aR aM cB hH kK cC last s.rules.first close kind allowed bytes = ok next

theorem start_final (queues : RetryQueues s) {updated}
    (removed : connection.Rules.remove_oldest s.rules = ok updated)
    (close connect kind allowed bytes) :
    Nonempty (StartedFinal aR aM cB hH kK cC s close connect kind allowed bytes) := by
  have done : ∃ r, connection.Rules.final_sent s.rules close = ok r :=
    ⟨_, (final_sent_iff _ close _).mpr ⟨_, removed, rfl⟩⟩
  obtain ⟨r, sent⟩ := done
  have resume := resume_after_connect_eq aR aM cB hH kK cC { s with rules := r } connect
  have current := resume_after_connect_retryQueues aR aM cB hH kK cC (by exact queues) resume
  obtain ⟨_, dropped, remaining⟩ := drop_queued aR aM cB hH kK cC current
  obtain ⟨_, started⟩ := start aR aM cB hH kK cC remaining s.rules.first close kind allowed bytes
  exact ⟨{ r, mid := _, last := _, next := _, sent, resume, dropped, started }⟩

def FinalChecks (s : Engine) (info : connection.Info) (facts : fields.Facts)
    (h : H) (msg : rules.ResponseMessage) (room : B) (drain : Bool) : Prop :=
  msg.kind ≠ .Tunnel ∧ msg.kind ≠ .Switched →
  (msg.status = 205#u16 → ∀ len, msg.kind = .Length len → len = 0#u64) →
  connection.Rules.final_allowed s.rules (serverFinalCloses info facts msg drain) = ok true →
  ResponseValidation aR aM cB hH kK cC s h msg room (serverFinalCloses info facts msg drain)

theorem final_iff (ready : Ready aR aM hH cC s info facts h room) (drain : Bool) :
    (∃ result, rules.Http1.server_final aR aM cB hH kK cC s info facts h msg room drain = ok result) ↔
      FinalChecks aR aM cB hH kK cC s info facts h msg room drain := by
  simp only [server_final_iff]
  let close := serverFinalCloses info facts msg drain
  have encode := Ready.encode aR aM cB hH kK cC ready msg close
  constructor
  · rintro ⟨_, run⟩ kind reset allowed
    apply encode.mp
    cases run with
    | badKind bad _ => exact False.elim (bad.elim kind.1 kind.2)
    | resetNonZero len eq length ne _ => exact False.elim (ne (reset eq len length))
    | notAllowed _ _ bad _ => rw [allowed] at bad; cases Result.ok_injective bad
    | encodeNone => rename_i call _; exact ⟨_, call⟩
    | sent => rename_i call _ _ _ _ _ _; exact ⟨_, call⟩
  · intro checks
    by_cases kind : msg.kind = .Tunnel ∨ msg.kind = .Switched
    · exact ⟨_, .badKind kind rfl⟩
    have good := not_or.mp kind
    by_cases reset : msg.status = 205#u16 → ∀ len, msg.kind = .Length len → len = 0#u64
    case neg =>
      push Not at reset
      obtain ⟨eq, len, length, ne⟩ := reset
      exact ⟨_, .resetNonZero len eq length ne rfl⟩
    have permits : ∃ b, connection.Rules.final_allowed s.rules close = ok b := by
      simp only [connection.Rules.final_allowed, ready.first, bind_ok, connection.Rules.may_close]
      repeat' first | exact ⟨_, rfl⟩ | split
    obtain ⟨allowed, rule⟩ := permits
    cases allowed with
    | false => exact ⟨_, .notAllowed good reset rule rfl⟩
    | true =>
      refine (encode.mpr (checks good reset rule)).elim fun result encoded => ?_
      obtain ⟨payload, written⟩ := result
      cases payload with
      | none => exact ⟨_, .encodeNone written good reset rule encoded rfl⟩
      | some bytes =>
        obtain ⟨queues, _, removed⟩ := after_encode aR aM cB hH kK cC ready encoded
        obtain ⟨f⟩ := start_final aR aM cB hH kK cC queues removed close
          (match info.asked with | .Connect => true | _ => false) msg.kind
          (msg.status != 205#u16) bytes
        exact ⟨_, .sent bytes written _ _ _ written.rules.first _ good reset rule encoded rfl f.sent
          f.resume f.dropped f.started rfl⟩

private theorem handoff {bytes next} (ready : Ready aR aM hH cC s info facts h room)
    (encoded : rules.Http1.encode_response aR aM cB hH kK cC s h msg room false = ok (some bytes, next))
    (tunnel : Bool) :
    ∃ r dropped sent final,
      connection.Rules.switched next.rules = ok r ∧
      rules.Http1.drop_oldest aR aM cB hH kK cC { next with rules := r } = ok dropped ∧
      rules.Http1.send aR aM cB hH kK cC dropped (.Octets bytes false) = ok sent ∧
      rules.Http1.hand_over aR aM cB hH kK cC sent
        (Handoff.mk (number := next.rules.first) (tunnel := tunnel)) = ok final := by
  obtain ⟨queues, _, removed⟩ := after_encode aR aM cB hH kK cC ready encoded
  have switched : ∃ r, connection.Rules.switched next.rules = ok r :=
    ⟨_, rules_switched_iff.mpr ⟨_, removed, rfl⟩⟩
  obtain ⟨r, switch⟩ := switched
  obtain ⟨dropped, step, valid⟩ := drop_queued aR aM cB hH kK cC (s := { next with rules := r }) queues
  obtain ⟨sent, send⟩ := send_returns aR aM cB hH kK cC valid (.Octets bytes false)
  obtain ⟨final, finish⟩ := hand_over_returns aR aM cB hH kK cC
    (send_retryQueues aR aM cB hH kK cC valid send) (Handoff.mk (number := next.rules.first) (tunnel := tunnel))
  apply Exists.intro r
  apply Exists.intro dropped
  apply Exists.intro sent
  apply Exists.intro final
  simp only [switch, step, send, finish, and_self]

def TunnelChecks (s : Engine) (h : H) (msg : rules.ResponseMessage) (room : B) : Prop :=
  msg.kind = .Tunnel → connection.Rules.tunnel_allowed s.rules = ok true →
    ResponseValidation aR aM cB hH kK cC s h { msg with kind := .Tunnel } room false

theorem tunnel_iff (ready : Ready aR aM hH cC s info facts h room) :
    (∃ result, rules.Http1.server_tunnel aR aM cB hH kK cC s h msg room = ok result) ↔
      TunnelChecks aR aM cB hH kK cC s h msg room := by
  simp only [server_tunnel_iff]
  have encode := Ready.encode aR aM cB hH kK cC ready { msg with kind := .Tunnel } false
  constructor
  · rintro ⟨_, run⟩ kind allowed
    apply encode.mp
    cases run with
    | refused b call bad _ =>
      have yes := Result.ok_injective (call.symm.trans allowed)
      simp [kind, yes] at bad
    | encodeNone => rename_i call _; exact ⟨_, call⟩
    | sent => rename_i call _ _ _ _ _ _ _ _ _; exact ⟨_, call⟩
  · intro checks
    have permits : ∃ b, connection.Rules.tunnel_allowed s.rules = ok b := by
      simp only [connection.Rules.tunnel_allowed, ready.first, bind_ok, connection.Rules.may_close]
      repeat' first | exact ⟨_, rfl⟩ | split
    obtain ⟨allowed, rule⟩ := permits
    by_cases kind : msg.kind = .Tunnel
    case neg =>
      exact ⟨_, .refused _ rule (by cases k : msg.kind <;> simp_all) rfl⟩
    cases allowed with
    | false => exact ⟨_, .refused _ rule (by simp) rfl⟩
    | true =>
      refine (encode.mpr (checks kind rule)).elim fun result encoded => ?_
      obtain ⟨payload, written⟩ := result
      cases payload with
      | none => exact ⟨_, .encodeNone written kind rule encoded rfl⟩
      | some bytes =>
        refine (handoff aR aM cB hH kK cC ready encoded true).elim fun r rest =>
          rest.elim fun dropped more => more.elim fun sent done => done.elim fun final spec => ?_
        obtain ⟨switch, step, send, finish⟩ := spec
        exact ⟨_, .sent bytes written dropped sent final written.rules.first r kind rule encoded rfl
          switch step send (Handoff.mk (number := written.rules.first) (tunnel := true)) rfl rfl finish rfl⟩

def UpgradeChecks (s : Engine) (facts : fields.Facts) (h : H) (msg : rules.ResponseMessage)
    (room : B) : Prop :=
  facts.connection.upgrade = true → facts.protocols = true → msg.kind = .Switched →
    (rules.Http1.response_selects_offered aR aM cB hH kK cC s h = ok true →
      connection.Rules.upgrade_allowed s.rules = ok true →
      ResponseValidation aR aM cB hH kK cC s h { msg with kind := .Switched } room false)

theorem upgrade_iff (ready : Ready aR aM hH cC s info facts h room) :
    (∃ result, rules.Http1.server_upgrade aR aM cB hH kK cC s facts h msg room = ok result) ↔
      UpgradeChecks aR aM cB hH kK cC s facts h msg room := by
  simp only [server_upgrade_iff]
  have encode := Ready.encode aR aM cB hH kK cC ready { msg with kind := .Switched } false
  constructor
  · rintro ⟨_, run⟩ upgrade protocols kind
    cases run with
    | badPrecond bad _ => simp [upgrade, protocols, kind] at bad
    | notSelected _ _ _ sel _ => simp [sel]
    | notAllowed _ _ _ _ no _ => simp [no]
    | encodeNone =>
      rename_i sel _ call _
      exact fun _ _ => encode.mp ⟨_, call⟩
    | sent =>
      rename_i sel _ call _ _ _ _ _ _ _ _ _
      exact fun _ _ => encode.mp ⟨_, call⟩
  · intro checks
    by_cases pre : facts.connection.upgrade = true ∧ facts.protocols = true ∧ msg.kind = .Switched
    case neg =>
      refine ⟨_, .badPrecond ?_ rfl⟩
      cases k : msg.kind <;> simp_all; grind
    obtain ⟨upgrade, protocols, kind⟩ := pre
    have check := checks upgrade protocols kind
    obtain ⟨selected, sel⟩ := selection_returns aR aM cB hH kK cC (s := s) (h := h) ready.heads
    cases selected with
    | false => exact ⟨_, .notSelected upgrade protocols kind sel rfl⟩
    | true =>
      have permits : ∃ b, connection.Rules.upgrade_allowed s.rules = ok b := by
        simp only [connection.Rules.upgrade_allowed, ready.first, bind_ok, connection.Rules.may_close]
        repeat' first | exact ⟨_, rfl⟩ | split
      obtain ⟨allowed, rule⟩ := permits
      cases allowed with
      | false => exact ⟨_, .notAllowed upgrade protocols kind sel rule rfl⟩
      | true =>
        refine (encode.mpr (check sel rule)).elim fun result encoded => ?_
        obtain ⟨payload, written⟩ := result
        cases payload with
        | none => exact ⟨_, .encodeNone written upgrade protocols kind sel rule encoded rfl⟩
        | some bytes =>
          refine (handoff aR aM cB hH kK cC ready encoded false).elim fun r rest =>
            rest.elim fun dropped more => more.elim fun sent done => done.elim fun final spec => ?_
          obtain ⟨switch, step, send, finish⟩ := spec
          exact ⟨_, .sent bytes written dropped sent final written.rules.first r upgrade protocols kind
            sel rule encoded rfl switch step send (Handoff.mk (number := written.rules.first)
              (tunnel := false)) rfl rfl finish rfl⟩

def InterimChecks (s : Engine) (facts : fields.Facts)
    (h : H) (msg : rules.ResponseMessage) (room : B) : Prop :=
  msg.kind = .None → connection.Rules.interim_allowed s.rules facts.connection.close = ok true →
    ResponseValidation aR aM cB hH kK cC s h { msg with kind := .None } room facts.connection.close

theorem interim_iff (ready : Ready aR aM hH cC s info facts h room) :
    (∃ result, rules.Http1.server_interim aR aM cB hH kK cC s info facts h msg room = ok result) ↔
      InterimChecks aR aM cB hH kK cC s facts h msg room := by
  simp only [server_interim_iff]
  have encode := Ready.encode aR aM cB hH kK cC ready { msg with kind := .None } facts.connection.close
  constructor
  · rintro ⟨_, run⟩ kind allowed
    cases run with
    | badKind bad _ => exact False.elim (bad kind)
    | notAllowed _ bad _ => rw [allowed] at bad; cases Result.ok_injective bad
    | encodeNone _ _ _ enc _
    | sentClose _ _ _ _ _ _ _ _ _ _ enc _ _ _ _ _ _ _ _
    | sentKeep _ _ _ _ _ _ _ _ enc _ _ _ _ _ _ => exact encode.mp ⟨_, enc⟩
  · intro checks
    by_cases kind : msg.kind = .None
    case neg => exact ⟨_, .badKind kind rfl⟩
    have permits : ∃ b, connection.Rules.interim_allowed s.rules facts.connection.close = ok b := by
      simp only [connection.Rules.interim_allowed, ready.first, bind_ok, connection.Rules.may_close]
      repeat' first | exact ⟨_, rfl⟩ | split
    obtain ⟨allowed, rule⟩ := permits
    cases allowed with
    | false => exact ⟨_, .notAllowed kind rule rfl⟩
    | true =>
      have validated := checks kind rule
      refine (encode.mpr validated).elim fun result encoded => ?_
      obtain ⟨payload, written⟩ := result
      cases payload with
      | none => exact ⟨_, .encodeNone written kind rule encoded rfl⟩
      | some bytes =>
        have kept := encode_response_retryQueues aR aM cB hH kK cC ready.queues encoded
        have continued : ∃ mid, (if info.expect.continue_due && (msg.status != 100#u16)
            then rules.Http1.continue_now aR aM cB hH kK cC written info else ok written) = ok mid ∧
            RetryQueues mid := by
          split
          · obtain ⟨_, ran⟩ := continue_returns aR aM cB hH kK cC kept ready.clock info
            exact ⟨_, ran, continue_now_retryQueues aR aM cB hH kK cC kept ran⟩
          · exact ⟨_, rfl, kept⟩
        obtain ⟨mid, go, queues⟩ := continued
        obtain ⟨r, recd⟩ := interim_sent mid.rules msg.status facts.connection.close
        let active := { mid with rules := r, last_activity := mid.now }
        obtain ⟨sent, send⟩ := send_returns aR aM cB hH kK cC (s := active) queues (.Octets bytes false)
        cases close : facts.connection.close with
        | false =>
          exact ⟨_, .sentKeep bytes written mid active sent r kind rule encoded go recd rfl send close rfl⟩
        | true =>
          have valid := send_retryQueues aR aM cB hH kK cC (by exact queues) send
          obtain ⟨half, step⟩ := half_close_returns aR aM cB hH kK cC valid
          obtain ⟨final, done⟩ := finish_closure_returns aR aM cB hH kK cC
            (half_close_retryQueues aR aM cB hH kK cC valid step)
          exact ⟨_, .sentClose bytes written mid active sent half final r kind rule encoded go recd rfl
            send close step done rfl⟩


open scoped Classical in
def Checks (s : Engine) (info : connection.Info) (facts : fields.Facts) (h : H)
    (msg : rules.ResponseMessage) (room : B) (drain : Bool) : Prop :=
  if msg.status = 101#u16 then UpgradeChecks aR aM cB hH kK cC s facts h msg room
  else if 100 ≤ msg.status.val ∧ msg.status.val ≤ 199 then
    InterimChecks aR aM cB hH kK cC s facts h msg room
  else if info.asked = .Connect ∧ 200 ≤ msg.status.val ∧ msg.status.val ≤ 299 then
    TunnelChecks aR aM cB hH kK cC s h msg room
  else FinalChecks aR aM cB hH kK cC s info facts h msg room drain

theorem respond_iff_checks (ready : Ready aR aM hH cC s info facts h room)
    (server : s.server = true) (write : s.write = .Ready) (drain : Bool) :
    (∃ done after, rules.Http1.respond aR aM cB hH kK cC s h msg room drain = ok (done, after)) ↔
      Checks aR aM cB hH kK cC s info facts h msg room drain := by
  simp only [respond_iff]
  have outside (not1xx : ¬ (100 ≤ msg.status.val ∧ msg.status.val ≤ 199)) :
      msg.status ≠ 101#u16 := by
    intro eq
    apply not1xx
    rw [eq]
    scalar_tac
  unfold Checks
  constructor
  · rintro ⟨_, _, run⟩
    cases run with
    | notReady bad _ => simp [server, write] at bad
    | noOldest _ _ first _ => rw [ready.first] at first; cases Result.ok_injective first
    | upgrade _ _ _ f _ found status call =>
      have eq := Result.ok_injective (ready.found.symm.trans found)
      subst f
      rw [ite_eq_left status]
      exact (upgrade_iff aR aM cB hH kK cC ready).mp ⟨_, call⟩
    | interim _ _ i f first found ne range call =>
      have eq := Result.ok_injective (ready.found.symm.trans found)
      have same := Option.some.inj (Result.ok_injective (ready.first.symm.trans first))
      subst i f
      rw [ite_eq_right ne, ite_eq_left range]
      exact (interim_iff aR aM cB hH kK cC ready).mp ⟨_, call⟩
    | tunnel _ _ i _ first _ not1xx asked range call =>
      have same := Option.some.inj (Result.ok_injective (ready.first.symm.trans first))
      subst i
      rw [ite_eq_right (outside not1xx), ite_eq_right not1xx, ite_eq_left (And.intro asked range)]
      exact (tunnel_iff aR aM cB hH kK cC ready).mp ⟨_, call⟩
    | final _ _ i f first found not1xx other call =>
      have eq := Result.ok_injective (ready.found.symm.trans found)
      have same := Option.some.inj (Result.ok_injective (ready.first.symm.trans first))
      subst i f
      have nt : ¬ (info.asked = .Connect ∧ 200 ≤ msg.status.val ∧ msg.status.val ≤ 299) :=
        fun both => other both.1 both.2
      rw [ite_eq_right (outside not1xx), ite_eq_right not1xx, ite_eq_right nt]
      exact (final_iff aR aM cB hH kK cC ready drain).mp ⟨_, call⟩
  · intro checks
    split at checks
    · rename_i status
      obtain ⟨⟨_, _⟩, call⟩ := (upgrade_iff aR aM cB hH kK cC ready).mpr checks
      exact ⟨_, _, .upgrade server write info facts ready.first ready.found status call⟩
    rename_i ne
    split at checks
    · rename_i range
      obtain ⟨⟨_, _⟩, call⟩ := (interim_iff aR aM cB hH kK cC ready).mpr checks
      exact ⟨_, _, .interim server write info facts ready.first ready.found ne range call⟩
    rename_i not1xx
    split at checks
    · rename_i tunnel
      obtain ⟨⟨_, _⟩, call⟩ := (tunnel_iff aR aM cB hH kK cC ready).mpr checks
      exact ⟨_, _, .tunnel server write info facts ready.first ready.found not1xx tunnel.1 tunnel.2 call⟩
    · rename_i nt
      obtain ⟨⟨_, _⟩, call⟩ := (final_iff aR aM cB hH kK cC ready drain).mpr checks
      exact ⟨_, _, .final server write info facts ready.first ready.found not1xx
        (fun asked range => nt ⟨asked, range⟩) call⟩

end Http1EnginePorts.Response
