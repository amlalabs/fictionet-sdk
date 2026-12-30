module
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Http1.ServerEof
public import Http1Engine.Effect.Http1.BodyEof
public import Http1Engine.Effect.Http1.CloseBodyEof
public import Http1Engine.Effect.Http1.CloseBodyBroken
public import Http1Engine.Effect.Http1.PausedEof
public import Http1Engine.Effect.Http1.DiscardEof
import all FictionetEngineHttp1.Groups.rules_Http1_end_of_stream
@[expose] public section

/-! # Effect lemma for `rules.Http1.end_of_stream` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Pushed)

namespace Http1EngineRuns

set_option autoImplicit false

section EndOfStreamEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Whether what the peer still sends is only dropped. -/
private def discards : Read → Bool
  | .Discard => true
  | _ => false

private theorem discards_iff (r : Read) : discards r = true ↔ r = .Discard := by
  cases r <;> simp [discards]

private theorem bind_known {α β : Type} {m : Result α} {a : α} (known : m = ok a)
    (f : α → Result β) : (m >>= f) = f a := by
  rw [known, bind_tc_ok]

/-- Phase 1 of `end_of_stream`: `Decoder.end` and `decoded`, for a message being read. -/
inductive EosDecOutcome (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | skipped (hsf : s.reading.started = false ∨ s.read = .Discard)
      (eq : s1 = { s with reading := { s.reading with settled := true } })
  | decNone (hst : s.reading.started = true ∧ s.read ≠ .Discard)
      (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hend : fictionet_proto_http1.http1.decoder.Decoder.end s.decoder = ok (step, d'))
      (hev : step.event = none)
      (eq : s1 = { s with decoder := d', reading := { s.reading with started := false, settled := true } })
  | decEvent (hst : s.reading.started = true ∧ s.read ≠ .Discard)
      (step : fictionet_proto_http1.http1.decoder.Step)
      (d' : fictionet_proto_http1.http1.decoder.Decoder HEAD LINES)
      (hend : fictionet_proto_http1.http1.decoder.Decoder.end s.decoder = ok (step, d'))
      (ev : fictionet_proto_http1.http1.decoder.Event) (hev : step.event = some ev)
      (hdec : rules.Http1.decoded aR aM cB hH kK cC
        { s with decoder := d', reading := { s.reading with started := false, settled := true } }
        ev 0#usize = ok s1)

/-- Unified phase-2 tail of `end_of_stream`. -/
inductive EosGeneralTail (s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ending : fictionet_interface_byte_stream.ReceiveEnd) : Prop where
  | serverHead (hsrv : s1.server = true) (hr : s1.read = .Head)
      (h : rules.Http1.server_eof aR aM cB hH kK cC s1 = ok s')
  | clientHead (hcl : s1.server = false) (hr : s1.read = .Head)
      (h : rules.Http1.client_eof aR aM cB hH kK cC s1 = ok s')
  | closeBodyClean (rd : Receiving) (hr : s1.read = .Body rd) (htc : rd.to_close = true)
      (hend : ending = .Normal)
      (h : rules.Http1.close_body_eof aR aM cB hH kK cC s1 rd = ok s')
  | closeBodyBroken (rd : Receiving) (hr : s1.read = .Body rd) (htc : rd.to_close = true)
      (hend : ending = .Truncated)
      (h : rules.Http1.close_body_broken aR aM cB hH kK cC s1 rd = ok s')
  | bodyEof (rd : Receiving) (hr : s1.read = .Body rd) (htc : rd.to_close = false)
      (h : rules.Http1.body_eof aR aM cB hH kK cC s1 rd = ok s')
  | pausedEof (hr : s1.read = .Paused)
      (h : rules.Http1.paused_eof aR aM cB hH kK cC s1 = ok s')
  | discardEof (hr : s1.read = .Discard)
      (h : rules.Http1.discard_eof aR aM cB hH kK cC s1 = ok s')
  | endedEof (hr : s1.read = .Ended) (eq : s' = s1)

/-- Exact branch relation for `rules.Http1.end_of_stream`. -/
inductive EndOfStreamRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | notEnded
      (hbel : s.below = .Open ∨ s.below = .Failed)
      (hres : res = (false, s))
  | alreadySettled
      (ending : fictionet_interface_byte_stream.ReceiveEnd)
      (hbel : s.below = .Ended ending) (hset : s.reading.settled = true)
      (hres : res = (false, s))
  | ran
      (ending : fictionet_interface_byte_stream.ReceiveEnd)
      (hbel : s.below = .Ended ending) (hnset : s.reading.settled = false)
      (s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hdec : EosDecOutcome aR aM cB hH kK cC s s1)
      (htail : EosGeneralTail aR aM cB hH kK cC s1 s' ending)
      (hres : res = (true, s'))

/-- Exact two-way effect lemma for `rules.Http1.end_of_stream`. -/
theorem end_of_stream_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.end_of_stream aR aM cB hH kK cC s = ok res ↔
    EndOfStreamRun aR aM cB hH kK cC s res := by
  constructor
  · intro h
    unfold rules.Http1.end_of_stream at h
    cases hbel : s.below with
    | Open => rw [hbel] at h; ok_simp h; exact .notEnded (Or.inl hbel) h.symm
    | Failed => rw [hbel] at h; ok_simp h; exact .notEnded (Or.inr hbel) h.symm
    | Ended ending =>
      rw [hbel] at h; dsimp only at h
      cases hset : s.reading.settled with
      | true =>
        rw [hset] at h; simp only [↓reduceIte, ok_eq_ok] at h
        exact .alreadySettled ending hbel hset h.symm
      | false =>
        rw [hset] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; ok_simp h
        obtain ⟨r, b, picked, h⟩ := h
        obtain ⟨rfl, rfl⟩ : r = s.read ∧ b = discards s.read := by
          cases hr : s.read <;> simp_all [discards]
        obtain ⟨s1, hs1, h⟩ := h
        obtain ⟨clean, hclean, h⟩ := h
        have hdec : EosDecOutcome aR aM cB hH kK cC s s1 := by
          by_cases hst : s.reading.started = true ∧ s.read ≠ .Discard
          case neg =>
            rw [ite_eq_right (by simpa [discards_iff] using hst), ← hbel] at hs1
            exact .skipped (by grind only) (ok_eq_ok.mp hs1).symm
          case pos =>
            rw [ite_eq_left (by simpa [← discards_iff] using hst)] at hs1; ok_simp hs1
            obtain ⟨step, hs1⟩ := hs1
            obtain ⟨d', hend, hs1⟩ := hs1
            cases hev : step.event with
            | none =>
              rw [hev] at hs1; ok_simp hs1
              exact .decNone hst step d' hend hev (by rw [← hbel] at hs1; exact hs1.symm)
            | some ev =>
              rw [hev] at hs1; dsimp only at hs1; rw [← hbel] at hs1
              exact .decEvent hst step d' hend ev hev hs1
        cases hread1 : s1.read with
        | Head =>
          rw [hread1] at h; dsimp only at h
          cases hsrv1 : s1.server with
          | true =>
            rw [hsrv1] at h; simp only [↓reduceIte] at h; ok_simp h
            obtain ⟨s2, hse, h⟩ := h
            exact .ran ending hbel hset s1 s2 hdec
              (.serverHead hsrv1 hread1 (by simpa [hsrv1, hread1] using hse)) h.symm
          | false =>
            rw [hsrv1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; ok_simp h
            obtain ⟨s2, hce, h⟩ := h
            exact .ran ending hbel hset s1 s2 hdec
              (.clientHead hsrv1 hread1 (by simpa [hsrv1, hread1] using hce)) h.symm
        | Body rd =>
          rw [hread1] at h; dsimp only at h
          cases htc : rd.to_close with
          | true =>
            rw [htc] at h; simp only [↓reduceIte] at h
            cases ending with
            | Normal =>
              ok_simp hclean; subst hclean; simp only [↓reduceIte] at h; ok_simp h
              obtain ⟨s2, hcbe, h⟩ := h
              exact .ran .Normal hbel hset s1 s2 hdec
                (.closeBodyClean rd hread1 htc rfl (by simpa [hread1] using hcbe)) h.symm
            | Truncated =>
              ok_simp hclean; subst hclean; simp only [Bool.false_eq_true, ↓reduceIte] at h; ok_simp h
              obtain ⟨s2, hcbb, h⟩ := h
              exact .ran .Truncated hbel hset s1 s2 hdec
                (.closeBodyBroken rd hread1 htc rfl (by simpa [hread1] using hcbb)) h.symm
          | false =>
            rw [htc] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; ok_simp h
            obtain ⟨s2, hbe, h⟩ := h
            exact .ran ending hbel hset s1 s2 hdec
              (.bodyEof rd hread1 htc (by simpa [hread1] using hbe)) h.symm
        | Paused =>
          rw [hread1] at h; dsimp only at h; ok_simp h
          obtain ⟨s2, hpe, h⟩ := h
          exact .ran ending hbel hset s1 s2 hdec
            (.pausedEof hread1 (by simpa [hread1] using hpe)) h.symm
        | Discard =>
          rw [hread1] at h; dsimp only at h; ok_simp h
          obtain ⟨s2, hde, h⟩ := h
          exact .ran ending hbel hset s1 s2 hdec
            (.discardEof hread1 (by simpa [hread1] using hde)) h.symm
        | Ended =>
          rw [hread1] at h; ok_simp h
          exact .ran ending hbel hset s1 s1 hdec (.endedEof hread1 rfl) h.symm
  · intro h
    unfold rules.Http1.end_of_stream
    cases h with
    | notEnded hbel hres => rcases hbel with hbel | hbel <;> simp [hbel, hres]
    | alreadySettled ending hbel hset hres => simp [hbel, hset, hres]
    | ran ending hbel hnset s1 s' hdec htail hres =>
      rw [hbel]; dsimp only; simp only [hnset, Bool.false_eq_true, ↓reduceIte]
      rw [← hbel]
      refine (bind_known (a := (s.read, discards s.read)) (by cases s.read <;> rfl) _).trans ?_
      refine (bind_known (a := s1) (by
        cases hdec with
        | skipped hsf eq => rw [ite_eq_right (by grind only [discards_iff]), eq]
        | decNone hst step d' hend hev eq =>
          rw [ite_eq_left (by grind only [discards_iff]), hend]; simp [hev, eq]
        | decEvent hst step d' hend ev hev hdec' =>
          rw [ite_eq_left (by grind only [discards_iff]), hend]; simp [hev, hdec']) _).trans ?_
      all_goals
        cases htail with
        | serverHead hsrv hr hse =>
          cases ending <;> (simp only [bind_ok, hr, hsrv, ↓reduceIte]; rw [hse]; simp [hres])
        | clientHead hcl hr hce =>
          cases ending <;> (simp only [bind_ok, hr, hcl, Bool.false_eq_true, ↓reduceIte]; rw [hce]; simp [hres])
        | closeBodyClean rd hr htc hend hcbe =>
          subst hend; simp only [bind_ok, hr, htc, ↓reduceIte]; rw [hcbe]; simp [hres]
        | closeBodyBroken rd hr htc hend hcbb =>
          subst hend; simp only [bind_ok, hr, htc, ↓reduceIte, Bool.false_eq_true]; rw [hcbb]; simp [hres]
        | bodyEof rd hr htc hbe =>
          cases ending <;> (simp only [bind_ok, hr, htc, Bool.false_eq_true, ↓reduceIte]; rw [hbe]; simp [hres])
        | pausedEof hr hpe =>
          cases ending <;> (simp only [bind_ok, hr]; rw [hpe]; simp [hres])
        | discardEof hr hde =>
          cases ending <;> (simp only [bind_ok, hr]; rw [hde]; simp [hres])
        | endedEof hr eq =>
          cases ending <;> (simp only [bind_ok, hr]; simp [eq, hres])

/-- Unified outcome of `rules.Http1.end_of_stream`. -/
inductive EndOfStreamOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noop (eq : s' = s)
  | ran (ending : fictionet_interface_byte_stream.ReceiveEnd)
      (hbel : s.below = .Ended ending) (hnset : s.reading.settled = false)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hdec : EosDecOutcome aR aM cB hH kK cC s s1)
      (htail : EosGeneralTail aR aM cB hH kK cC s1 s' ending)

theorem end_of_stream_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (h : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s')) :
    EndOfStreamOutcome aR aM cB hH kK cC s s' := by
  cases (end_of_stream_iff aR aM cB hH kK cC s (b, s')).mp h with
  | notEnded _ hres => simp only [Prod.mk.injEq] at hres; exact .noop hres.2
  | alreadySettled _ _ _ hres => simp only [Prod.mk.injEq] at hres; exact .noop hres.2
  | ran ending hbel hnset s1 s2 hdec htail hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨-, rfl⟩ := hres
    exact .ran ending hbel hnset s1 hdec htail

/-- Phase 2 of `end_of_stream` on a server state, dispatched by `s1.read`. -/
inductive EosTailOutcome (s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | headEof (hr : s1.read = .Head) (r2 : connection.Rules PENDING)
      (her : connection.Rules.end_requests s1.rules = ok r2)
      (eq : s' = { s1 with server := true, read := .Ended, rules := r2,
                           connection := { s1.connection with peer_ended := true } })
  | bodyEof (rd : Receiving) (hr : s1.read = .Body rd) (htc : rd.to_close = false)
      (s_f : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hfb : rules.Http1.fail_body aR aM cB hH kK cC s1 rd Error.Incomplete 400#u16 = ok s_f)
      (eq : s' = { s_f with read := .Ended, connection := { s_f.connection with peer_ended := true } })
  | pausedEof (hr : s1.read = .Paused) (r2 : connection.Rules PENDING)
      (her : connection.Rules.end_requests s1.rules = ok r2)
      (eq : s' = { s1 with read := .Ended, rules := r2,
                           connection := { s1.connection with peer_ended := true } })
  | discardEof (hr : s1.read = .Discard)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC
        { s1 with read := .Ended, connection := { s1.connection with peer_ended := true } } false = ok s')
  | endedEof (hr : s1.read = .Ended) (eq : s' = s1)

/-- Full outcome of `rules.Http1.end_of_stream` on a server state. -/
inductive EndOfStreamServerOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noop (skip : s.below = .Open ∨ s.below = .Failed ∨ s.reading.settled = true) (eq : s' = s)
  | ran (ending : fictionet_interface_byte_stream.ReceiveEnd)
      (ended : s.below = .Ended ending) (fresh : s.reading.settled = false)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hdec : EosDecOutcome aR aM cB hH kK cC s s1)
      (htail : s1.server = true → (∀ rd, s1.read = .Body rd → rd.to_close = false) →
        EosTailOutcome aR aM cB hH kK cC s1 s')

theorem end_of_stream_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (h : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s')) :
    EndOfStreamServerOutcome aR aM cB hH kK cC s s' := by
  cases (end_of_stream_iff ..).mp h with
  | notEnded below eq => exact .noop (below.imp_right Or.inl) (Prod.mk.inj eq).2
  | alreadySettled _ _ settled eq => exact .noop (.inr (.inr settled)) (Prod.mk.inj eq).2
  | ran ending ended fresh s1 last hdec htail eq =>
    have same := (Prod.mk.inj eq).2; subst last
    refine .ran ending ended fresh s1 hdec (fun hs1_srv hs1_tc => ?_)
    cases htail with
    | serverHead _ hr hse =>
      obtain ⟨r2, her, eq⟩ := server_eof_effect aR aM cB hH kK cC s1 s' hse
      exact .headEof hr r2 her (by rw [eq, ← hs1_srv])
    | clientHead hcl _ _ => rw [hs1_srv] at hcl; cases hcl
    | closeBodyClean rd hr htc _ _ => have := hs1_tc rd hr; rw [htc] at this; cases this
    | closeBodyBroken rd hr htc _ _ => have := hs1_tc rd hr; rw [htc] at this; cases this
    | bodyEof rd hr htc hbe =>
      obtain ⟨s_f, hfb, eq⟩ := body_eof_effect aR aM cB hH kK cC s1 s' rd hbe
      exact .bodyEof rd hr htc s_f hfb eq
    | pausedEof hr hpe =>
      obtain ⟨r2, her, eq⟩ := paused_eof_effect aR aM cB hH kK cC s1 s' hpe
      exact .pausedEof hr r2 her eq
    | discardEof hr hde =>
      exact .discardEof hr (discard_eof_effect aR aM cB hH kK cC s1 s' hde)
    | endedEof hr eq => exact .endedEof hr eq

/-- Phase 2 of `end_of_stream` on a client state, dispatched by `s1.read`. -/
inductive EosClientTailOutcome (s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | headEof (hr : s1.read = .Head)
      (heof : rules.Http1.client_eof aR aM cB hH kK cC s1 = ok s')
  | closeBodyClean (rd : Receiving) (hr : s1.read = .Body rd)
      (s_e : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (core : SameCore { s1 with read := .Ended, connection := { s1.connection with peer_ended := true } } s_e)
      (hcl : rules.Http1.close aR aM cB hH kK cC s_e = ok s')
      (user_push : ∃ es, Pushed s1.user s_e.user es ∧ ∀ e ∈ es, NoRespEvt e)
  | closeBodyBroken (rd : Receiving) (hr : s1.read = .Body rd)
      (hfb : rules.Http1.fail_body aR aM cB hH kK cC
        { s1 with connection := { s1.connection with peer_ended := true } }
        rd Error.Incomplete 400#u16 = ok s')
  | bodyIncomplete (rd : Receiving) (hr : s1.read = .Body rd)
      (s_f : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hfb : rules.Http1.fail_body aR aM cB hH kK cC s1 rd Error.Incomplete 400#u16 = ok s_f)
      (eq : s' = { s_f with read := .Ended, connection := { s_f.connection with peer_ended := true } })
  | pausedEof (hr : s1.read = .Paused) (r_er : connection.Rules PENDING)
      (her : connection.Rules.end_requests s1.rules = ok r_er)
      (eq : s' = { s1 with rules := r_er, read := .Ended,
                           connection := { s1.connection with peer_ended := true } })
  | discardEof (hr : s1.read = .Discard)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC
        { s1 with read := .Ended, connection := { s1.connection with peer_ended := true } } false = ok s')
  | endedEof (hr : s1.read = .Ended) (eq : s' = s1)

/-- Full outcome of `rules.Http1.end_of_stream` on a client state. -/
inductive EndOfStreamClientOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noop (eq : s' = s)
  | ran (ending : fictionet_interface_byte_stream.ReceiveEnd)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hdec : EosDecOutcome aR aM cB hH kK cC s s1)
      (htail : s1.server = false → EosClientTailOutcome aR aM cB hH kK cC s1 s')

theorem end_of_stream_client_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (h : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s')) :
    EndOfStreamClientOutcome aR aM cB hH kK cC s s' := by
  cases end_of_stream_effect aR aM cB hH kK cC s s' b h with
  | noop eq => exact .noop eq
  | ran ending _ _ s1 hdec htail =>
    refine .ran ending s1 hdec (fun hs1_cl => ?_)
    cases htail with
    | serverHead hsrv _ _ => rw [hs1_cl] at hsrv; cases hsrv
    | clientHead _ hr hce => exact .headEof hr hce
    | closeBodyClean rd hr _ _ hcbe =>
      obtain ⟨s_e, he, hcl⟩ := close_body_eof_effect aR aM cB hH kK cC s1 s' rd hcbe
      obtain ⟨sc_e, hp_e⟩ := emit_core aR aM cB hH kK cC _ _ s_e he
      refine .closeBodyClean rd hr s_e sc_e hcl ?_
      rcases hp_e with ⟨-, hp_e⟩ | ⟨-, hp_e⟩
      · exact ⟨[Event.EndMessage rd.number 0#usize], hp_e, by simp [NoRespEvt]⟩
      · exact ⟨[], hp_e, by simp⟩
    | closeBodyBroken rd hr _ _ hcbb =>
      exact .closeBodyBroken rd hr (close_body_broken_effect aR aM cB hH kK cC s1 s' rd hcbb)
    | bodyEof rd hr _ hbe =>
      obtain ⟨s_f, hfb, eq⟩ := body_eof_effect aR aM cB hH kK cC s1 s' rd hbe
      exact .bodyIncomplete rd hr s_f hfb eq
    | pausedEof hr hpe =>
      obtain ⟨r_er, her, eq⟩ := paused_eof_effect aR aM cB hH kK cC s1 s' hpe
      exact .pausedEof hr r_er her eq
    | discardEof hr hde =>
      exact .discardEof hr (discard_eof_effect aR aM cB hH kK cC s1 s' hde)
    | endedEof hr eq => exact .endedEof hr eq

end EndOfStreamEffect

end Http1EngineRuns
