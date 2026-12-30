module
public import Http1Engine.Effect.Http1.Send
import all FictionetEngineHttp1.Groups.rules_Http1_send_error
@[expose] public section

/-! # Effect lemma for `rules.Http1.send_error` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok bind_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section SendErrorEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.send_error`. -/
inductive SendErrorRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) : Prop where
  | noError
      (herr : exchange.error = none)
      (hs' : s' = s)
  | noExchange
      (reason : fictionet_engine_http1.Error) (status : U16)
      (herr : exchange.error = some (reason, status))
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok none)
      (hs' : s' = s)
  | encodeNone
      (reason : fictionet_engine_http1.Error) (status : U16)
      (req : Exchange H) (date : Option (Array U8 29#usize))
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (herr : exchange.error = some (reason, status))
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hdate : rules.Http1.date aR aM cB hH kK cC s = ok date)
      (heh : rules.error_head kK s.encoder req.request date exchange.received status
        (match exchange.asked with | .Head => .None | _ => .Length 0#u64) = ok (none, e))
      (close : rules.Http1.close aR aM cB hH kK cC { s with encoder := e, overrun := true } = ok s')
  | commit
      (reason : fictionet_engine_http1.Error) (status : U16)
      (req : Exchange H) (date : Option (Array U8 29#usize))
      (pfx head : fictionet_core.byte_stream.octets.Short)
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES) (pfxEmpty : Bool)
      (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (number : U64) (r : connection.Rules PENDING)
      (herr : exchange.error = some (reason, status))
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hdate : rules.Http1.date aR aM cB hH kK cC s = ok date)
      (heh : rules.error_head kK s.encoder req.request date exchange.received status
        (match exchange.asked with | .Head => .None | _ => .Length 0#u64) = ok (some (pfx, head), e))
      (hemp : fictionet_core.byte_stream.octets.Short.is_empty pfx = ok pfxEmpty)
      (hs1 : (if pfxEmpty then ok { s with encoder := e }
        else rules.Http1.send aR aM cB hH kK cC { s with encoder := e }
          (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Short pfx) false)) = ok s1)
      (hnum : connection.Rules.impl.first s1.rules = ok number)
      (hfs : connection.Rules.final_sent s1.rules true = ok r)
      (hres : rules.Http1.resume_after_connect aR aM cB hH kK cC { s1 with rules := r }
        (match exchange.asked with | .Connect => true | _ => false) = ok s2)
      (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC s2 = ok s3)
      (hsr : rules.Http1.start_response aR aM cB hH kK cC s3 number true
        (match exchange.asked with | .Head => .None | _ => .Length 0#u64) true
        (fictionet_core.byte_stream.octets.Octets.Short head) = ok s')

/-- Exact two-way effect lemma for `rules.Http1.send_error`. -/
theorem send_error_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) :
    rules.Http1.send_error aR aM cB hH kK cC s exchange = ok s' ↔
    SendErrorRun aR aM cB hH kK cC s s' exchange := by
  constructor
  · intro h
    unfold rules.Http1.send_error at h
    cases herr : exchange.error with
    | none => rw [herr] at h; ok_simp h; exact .noError herr h.symm
    | some p =>
      rcases p with ⟨reason, status⟩
      rw [herr] at h; dsimp only at h
      cases ha : exchange.asked <;> (
        simp [ha] at h
        ok_simp h
        obtain ⟨o, hget, h⟩ := h
        cases o with
        | none => ok_simp h; exact .noExchange reason status herr hget h.symm
        | some req =>
          obtain ⟨date, hdate, h⟩ := bind_eq_ok.mp h
          obtain ⟨⟨o1, e⟩, heh, h⟩ := bind_eq_ok.mp h
          cases o1 with
          | none =>
            ok_simp h
            exact .encodeNone reason status req date e herr hget hdate (by rw [ha]; exact heh) h
          | some p1 =>
            rcases p1 with ⟨pfx, head⟩
            obtain ⟨b1, hemp, h⟩ := bind_eq_ok.mp h
            obtain ⟨s1, hs1, h⟩ := bind_eq_ok.mp h
            obtain ⟨number, hnum, h⟩ := bind_eq_ok.mp h
            obtain ⟨r, hfs, h⟩ := bind_eq_ok.mp h
            obtain ⟨s2, hres, h⟩ := bind_eq_ok.mp h
            obtain ⟨s3, hdrop, hsr⟩ := bind_eq_ok.mp h
            exact .commit reason status req date pfx head e b1 s1 s2 s3 number r herr hget hdate
              (by rw [ha]; exact heh) hemp hs1 hnum hfs (by rw [ha]; exact hres) hdrop
              (by rw [ha]; exact hsr))
  · intro h
    unfold rules.Http1.send_error
    cases h with
    | noError herr hs' => simp [herr, hs']
    | noExchange reason status herr hget hs' =>
      rw [herr]; dsimp only
      cases exchange.asked <;> simp [hget, hs']
    | encodeNone reason status req date e herr hget hdate heh hs' =>
      rw [herr]; dsimp only
      cases ha : exchange.asked <;> (
        rw [ha] at heh
        simp [hget, hdate, heh, hs'])
    | commit reason status req date pfx head e pfxEmpty s1 s2 s3 number r herr hget hdate heh
        hemp hs1 hnum hfs hres hdrop hsr =>
      rw [herr]; dsimp only
      cases ha : exchange.asked <;> (
        rw [ha] at heh hres hsr
        simp [hget, hdate, heh, hemp, hs1, hnum, hfs, hres, hdrop, hsr])

/-- Bundled call to `rules.Http1.start_response` with closing flag `cl`. -/
structure StartRespCall (s3 s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (cl : Bool) where
  number : U64
  kind : fictionet_proto_http1.http1.head.BodyKind
  ca : Bool
  bytes : fictionet_core.byte_stream.octets.Octets B
  call : rules.Http1.start_response aR aM cB hH kK cC s3 number cl kind ca bytes = ok s'

/-- Postcondition of `rules.Http1.send_error` when it commits an error response. -/
structure SendErrorCommit (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (reason : fictionet_engine_http1.Error) (status : U16)
    (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r : connection.Rules PENDING) where
  err_eq : exchange.error = some (reason, status)
  core1 : SameCore s s1
  user1 : s1.user = s.user
  final_sent : connection.Rules.final_sent s1.rules true = ok r
  resume : ∃ connect, rules.Http1.resume_after_connect aR aM cB hH kK cC { s1 with rules := r } connect = ok s2
  drop : rules.Http1.drop_oldest aR aM cB hH kK cC s2 = ok s3
  start : StartRespCall aR aM cB hH kK cC s3 s' true

/-- Outcome of `rules.Http1.send_error`. -/
inductive SendErrorOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) : Prop where
  | sameCore (sc : SameCore s s') (hu : s'.user = s.user)
  | failed (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (close : rules.Http1.close aR aM cB hH kK cC { s with encoder := e, overrun := true } = ok s')
  | commit (reason : fictionet_engine_http1.Error) (status : U16)
      (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (h : SendErrorCommit aR aM cB hH kK cC s s' exchange reason status s1 s2 s3 r)

theorem send_error_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info)
    (h : rules.Http1.send_error aR aM cB hH kK cC s exchange = ok s') :
    SendErrorOutcome aR aM cB hH kK cC s s' exchange := by
  cases (send_error_iff aR aM cB hH kK cC s s' exchange).mp h with
  | noError _ hs' => subst hs'; exact .sameCore SameCore.of_rfl rfl
  | noExchange _ _ _ _ hs' => subst hs'; exact .sameCore SameCore.of_rfl rfl
  | encodeNone _ _ _ _ e _ _ _ _ close => exact .failed e close
  | commit reason status _ _ _ _ e pfxEmpty s1 s2 s3 _ r herr _ _ _ _ hs1 _ hfs hres hdrop hsr =>
    have hs1c : SameCore s s1 ∧ s1.user = s.user := by
      cases pfxEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs1
        obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := e } _ s1 hs1
        exact ⟨{ server := sc.server, config := sc.config, rules := sc.rules, read := sc.read,
                 write := sc.write, connection := sc.connection, decoder := sc.decoder,
                 reading := sc.reading, segment := sc.segment, carry := sc.carry,
                 below := sc.below, exchanges := sc.exchanges,
                 oldest := sc.oldest, handoff := sc.handoff }, hu⟩
      · simp only [↓reduceIte, ok_eq_ok] at hs1; subst hs1; exact ⟨SameCore.of_rfl, rfl⟩
    exact .commit reason status s1 s2 s3 r {
      err_eq := herr, core1 := hs1c.1, user1 := hs1c.2, final_sent := hfs
      resume := ⟨_, hres⟩, drop := hdrop
      start := { number := _, kind := _, ca := _, bytes := _, call := hsr }
    }

end SendErrorEffect

end Http1EngineRuns
