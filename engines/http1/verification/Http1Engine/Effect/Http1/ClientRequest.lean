module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Send
public import Http1Engine.Effect.Http1.StartRequestBody
public import Http1Engine.Effect.Http1.EncodeRequest
import all FictionetEngineHttp1.Groups.rules_Http1_client_request
@[expose] public section

/-! # Effect lemma for `rules.Http1.client_request` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientRequestEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure guard condition checked by `rules.Http1.client_request` before encoding. -/
def clientRequestCanSend (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (facts : fields.Facts) (empty wait : Bool) : Bool :=
  (!wait || facts.expects) && (!facts.expects || !empty) &&
    (!facts.coded || (s.config.peer_known_11 || s.connection.peer11))

private theorem client_request_guard_eq {α : Type}
    (wait expects empty coded peer11 : Bool) (go nope : α) :
    (if wait = true then
      if expects = true then
        if expects = true then
          if empty = true then nope
          else if coded = true then if peer11 = true then go else nope else go
        else if coded = true then if peer11 = true then go else nope else go
      else nope
     else if expects = true then
       if empty = true then nope
       else if coded = true then if peer11 = true then go else nope else go
     else if coded = true then if peer11 = true then go else nope else go) =
    (if ((!wait || expects) && (!expects || !empty) && (!coded || peer11)) = true then go else nope) := by
  cases wait <;> cases expects <;> cases empty <;> cases coded <;> cases peer11 <;> rfl

/-- Pure predicate for body kinds rejected by `rules.Http1.client_request`. -/
def clientRequestBadKind (kind : fictionet_proto_http1.http1.head.BodyKind) : Bool :=
  match kind with
  | .None | .Chunked | .Length _ => false
  | .Tunnel | .Switched | .UntilClose => true

/-- Pure predicate for read states permitted by `rules.Http1.client_request`. -/
def clientRequestReadOk (r : Read) : Bool :=
  match r with
  | .Head | .Body _ => true
  | .Paused | .Discard | .Ended => false

/-- Field-wise specification of the `connection.Info` passed to `send_request` by `client_request`. -/
structure ClientRequestInfoPost (asked : fictionet_proto_http1.http1.head.Asked)
    (facts : fields.Facts) (empty : Bool) (traits : connection.RequestTraits)
    (info : connection.Info) : Prop where
  asked_eq : info.asked = asked
  close_eq : info.close = facts.connection.close
  received_eq : info.received = empty
  work_eq : info.work = .Waiting
  upgrade_eq : info.upgrade = facts.connection.upgrade
  error_eq : info.error = none
  traits_eq : info.traits = traits
  continue_due_eq : info.expect.continue_due = false
  sent100_eq : info.expect.sent100 = false
  expects_eq : info.expect.expects = facts.expects

/-- Exact branch relation for `rules.Http1.client_request`. -/
inductive ClientRequestRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | notReady
      (hbad : s.server = true ∨ s.write ≠ .Ready)
      (hres : res = (false, s))
  | badRead
      (hcl : s.server = false) (hw : s.write = .Ready)
      (hr : clientRequestReadOk s.read = false)
      (hres : res = (false, s))
  | notAllowed
      (hcl : s.server = false) (hw : s.write = .Ready)
      (hr : clientRequestReadOk s.read = true)
      (hall : connection.Rules.request_allowed s.rules = ok false)
      (hres : res = (false, s))
  | badKind
      (hcl : s.server = false) (hw : s.write = .Ready)
      (hr : clientRequestReadOk s.read = true)
      (hall : connection.Rules.request_allowed s.rules = ok true)
      (hk : clientRequestBadKind kind = true)
      (hres : res = (false, s))
  | guardRefused
      (hcl : s.server = false) (hw : s.write = .Ready)
      (hr : clientRequestReadOk s.read = true)
      (hall : connection.Rules.request_allowed s.rules = ok true)
      (hk : clientRequestBadKind kind = false)
      (facts : fields.Facts) (empty : Bool)
      (hfacts : fields.facts_of hH head = ok facts)
      (hemp : rules.empty_body kind = ok empty)
      (hguard : clientRequestCanSend s facts empty wait = false)
      (hres : res = (false, s))
  | encodeNone
      (hcl : s.server = false) (hw : s.write = .Ready)
      (hr : clientRequestReadOk s.read = true)
      (hall : connection.Rules.request_allowed s.rules = ok true)
      (hk : clientRequestBadKind kind = false)
      (facts : fields.Facts) (empty : Bool)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hfacts : fields.facts_of hH head = ok facts)
      (hemp : rules.empty_body kind = ok empty)
      (hguard : clientRequestCanSend s facts empty wait = true)
      (henc : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx = ok (none, s1))
      (hres : res = (false, s1))
  | overrun
      (hcl : s.server = false) (hw : s.write = .Ready)
      (hr : clientRequestReadOk s.read = true)
      (hall : connection.Rules.request_allowed s.rules = ok true)
      (hk : clientRequestBadKind kind = false)
      (facts : fields.Facts) (empty : Bool)
      (bytes : fictionet_core.piece.Piece B) (asked : fictionet_proto_http1.http1.head.Asked)
      (traits : connection.RequestTraits)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (pend : Usize) (info : connection.Info) (r2 : connection.Rules PENDING)
      (hfacts : fields.facts_of hH head = ok facts)
      (hemp : rules.empty_body kind = ok empty)
      (hguard : clientRequestCanSend s facts empty wait = true)
      (henc : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
        ok (some (bytes, asked, traits), s1))
      (hpend : connection.Rules.impl.pending s1.rules = ok pend)
      (hinfo : ClientRequestInfoPost asked facts empty traits info)
      (hsr : connection.Rules.send_request s1.rules info = ok (none, r2))
      (hres : res = (false, { s1 with rules := r2, overrun := true }))
  | insertNone
      (hcl : s.server = false) (hw : s.write = .Ready)
      (hr : clientRequestReadOk s.read = true)
      (hall : connection.Rules.request_allowed s.rules = ok true)
      (hk : clientRequestBadKind kind = false)
      (facts : fields.Facts) (empty : Bool)
      (bytes : fictionet_core.piece.Piece B) (asked : fictionet_proto_http1.http1.head.Asked)
      (traits : connection.RequestTraits)
      (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (pend : Usize) (number : U64) (info : connection.Info) (r2 : connection.Rules PENDING)
      (hfacts : fields.facts_of hH head = ok facts)
      (hemp : rules.empty_body kind = ok empty)
      (hguard : clientRequestCanSend s facts empty wait = true)
      (henc : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
        ok (some (bytes, asked, traits), s1))
      (hpend : connection.Rules.impl.pending s1.rules = ok pend)
      (hinfo : ClientRequestInfoPost asked facts empty traits info)
      (hsr : connection.Rules.send_request s1.rules info = ok (some number, r2))
      (hins : rules.Http1.insert aR aM cB hH kK cC { s1 with rules := r2 } number
        (if facts.connection.upgrade then some head else none) = ok (none, s2))
      (hres : res = (false, s2))
  | sent
      (hcl : s.server = false) (hw : s.write = .Ready)
      (hr : clientRequestReadOk s.read = true)
      (hall : connection.Rules.request_allowed s.rules = ok true)
      (hk : clientRequestBadKind kind = false)
      (facts : fields.Facts) (empty : Bool)
      (bytes : fictionet_core.piece.Piece B) (asked : fictionet_proto_http1.http1.head.Asked)
      (traits : connection.RequestTraits)
      (s1 s2 s3 s4 s5 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (pend row : Usize) (number : U64) (info : connection.Info) (r2 : connection.Rules PENDING)
      (hfacts : fields.facts_of hH head = ok facts)
      (hemp : rules.empty_body kind = ok empty)
      (hguard : clientRequestCanSend s facts empty wait = true)
      (henc : rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx =
        ok (some (bytes, asked, traits), s1))
      (hpend : connection.Rules.impl.pending s1.rules = ok pend)
      (hinfo : ClientRequestInfoPost asked facts empty traits info)
      (hsr : connection.Rules.send_request s1.rules info = ok (some number, r2))
      (hins : rules.Http1.insert aR aM cB hH kK cC { s1 with rules := r2 } number
        (if facts.connection.upgrade then some head else none) = ok (some row, s2))
      (hact : rules.Http1.active aR aM cB hH kK cC
        { s2 with history := { s2.history with pipelined :=
          s2.history.pipelined || ((pend != 0#usize) ||
            (match s1.read with | .Body _ => true | _ => false)) } } = ok s3)
      (hs4 : (if empty then ok s3
        else rules.Http1.start_request_body aR aM cB hH kK cC s3 number kind wait facts.expects) = ok s4)
      (hsend : rules.Http1.send aR aM cB hH kK cC s4
        (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Range bytes) false) = ok s5)
      (hres : res = (true, s5))

/-- Exact two-way effect lemma for `rules.Http1.client_request`. -/
theorem client_request_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx = ok res ↔
    ClientRequestRun aR aM cB hH kK cC s head line room kind wait ctx res := by
  have hkept_eq : ∀ (b : Bool),
      (if b = true then ok (some head) else ok none) = ok (if b then some head else none) := by
    intro b; cases b <;> rfl
  constructor
  · intro h
    unfold rules.Http1.client_request at h
    ok_simp h
    obtain ⟨w, h⟩ := h
    obtain ⟨b, hwb, h⟩ := h
    cases hw : s.write with
    | Body _ | Ended =>
      rw [hw] at hwb; simp only [ok_eq_ok, Prod.mk.injEq] at hwb
      obtain ⟨rfl, rfl⟩ := hwb
      simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.or_true, ↓reduceIte, ok_eq_ok] at h
      have hsr : ({ s with write := s.write } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := rfl
      rw [← hw, hsr] at h
      exact .notReady (Or.inr (by simp [hw])) h.symm
    | Ready =>
      rw [hw] at hwb; simp only [ok_eq_ok, Prod.mk.injEq] at hwb
      obtain ⟨rfl, rfl⟩ := hwb
      simp only [not_true_eq_false, decide_false, Bool.or_false] at h
      have hsr : ({ s with write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by rw [← hw]
      cases hcl : s.server with
      | true =>
        have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = a := fun _ _ => by simp [hcl]
        rw [hite] at h; simp only [ok_eq_ok, hsr] at h
        exact .notReady (Or.inl hcl) h.symm
      | false =>
        have hite : ∀ {α : Type} (a b : α), (if s.server = true then a else b) = b := fun _ _ => by simp [hcl]
        rw [hite] at h
        ok_simp h
        obtain ⟨r, h⟩ := h
        obtain ⟨b1, hrb1, h⟩ := h
        cases hr : s.read with
        | Paused | Discard | Ended =>
          rw [hr] at hrb1; simp only [ok_eq_ok, Prod.mk.injEq] at hrb1
          obtain ⟨rfl, rfl⟩ := hrb1
          simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
          have hsr2 : ({ s with read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
            rw [← hw]
          rw [← hr, hsr2] at h
          exact .badRead hcl hw (by simp [clientRequestReadOk, hr]) h.symm
        | Head | Body _ =>
          have hrok : clientRequestReadOk s.read = true := by simp [clientRequestReadOk, hr]
          have hreq : r = s.read ∧ b1 = true := by
            rw [hr] at hrb1; simp only [ok_eq_ok, Prod.mk.injEq] at hrb1
            exact ⟨hrb1.1.symm.trans hr.symm, hrb1.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hreq
          have hsr2 : ({ s with read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
            rw [← hw]
          simp only [↓reduceIte, hsr2] at h
          ok_simp h
          obtain ⟨b2, hall, h⟩ := h
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
            exact .notAllowed hcl hw hrok hall h.symm
          | true =>
            simp only [↓reduceIte] at h
            ok_simp h
            obtain ⟨b3, hb3, h⟩ := h
            have hb3_eq : b3 = clientRequestBadKind kind := by
              unfold clientRequestBadKind; cases kind <;> exact (ok_eq_ok.mp hb3).symm
            subst hb3_eq
            cases hk : clientRequestBadKind kind with
            | true =>
              rw [hk] at h; simp only [↓reduceIte, ok_eq_ok] at h
              exact .badKind hcl hw hrok hall hk h.symm
            | false =>
              rw [hk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              ok_simp h
              obtain ⟨facts, hfacts, h⟩ := h
              obtain ⟨empty, hemp, h⟩ := h
              rw [client_request_guard_eq] at h
              change (if clientRequestCanSend s facts empty wait = true then _ else _) = _ at h
              cases hguard : clientRequestCanSend s facts empty wait with
              | false =>
                rw [hguard] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
                exact .guardRefused hcl hw hrok hall hk facts empty hfacts hemp hguard h.symm
              | true =>
                rw [hguard] at h; simp only [↓reduceIte] at h
                ok_simp h
                obtain ⟨o, h⟩ := h
                obtain ⟨s1, henc, h⟩ := h
                cases o with
                | none =>
                  ok_simp h
                  exact .encodeNone hcl hw hrok hall hk facts empty s1 hfacts hemp hguard henc h.symm
                | some t =>
                  rcases t with ⟨bytes, asked, traits⟩
                  dsimp only at h; ok_simp h
                  obtain ⟨pend, hpend, h⟩ := h
                  obtain ⟨r1, h⟩ := h
                  obtain ⟨b4, hb4, h⟩ := h
                  have hrb : r1 = s1.read ∧ b4 = match s1.read with | .Body _ => true | _ => false := by
                    cases hsr1 : s1.read <;> rw [hsr1] at hb4 <;> simp only [ok_eq_ok, Prod.mk.injEq] at hb4 <;>
                      exact ⟨hb4.1.symm, hb4.2.symm⟩
                  obtain ⟨rfl, rfl⟩ := hrb
                  rw [hkept_eq] at h
                  obtain ⟨kept, hkept, h⟩ := h
                  rw [ok_eq_ok] at hkept; subst hkept
                  obtain ⟨o1, h⟩ := h
                  obtain ⟨r2, hsr_call, h⟩ := h
                  cases o1 with
                  | none =>
                    rw [ok_eq_ok] at h
                    refine .overrun hcl hw hrok hall hk facts empty bytes asked traits s1 pend _ r2
                      hfacts hemp hguard henc hpend ?_ hsr_call h.symm
                    exact { asked_eq := rfl, close_eq := rfl, received_eq := rfl, work_eq := rfl
                            upgrade_eq := rfl, error_eq := rfl, traits_eq := rfl, continue_due_eq := rfl
                            sent100_eq := rfl, expects_eq := rfl }
                  | some number =>
                    ok_simp h
                    obtain ⟨o2, h⟩ := h
                    obtain ⟨s2, hins, h⟩ := h
                    cases o2 with
                    | none =>
                      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte, ok_eq_ok] at h
                      refine .insertNone hcl hw hrok hall hk facts empty bytes asked traits s1 s2
                        pend number _ r2 hfacts hemp hguard henc hpend ?_ hsr_call hins h.symm
                      exact { asked_eq := rfl, close_eq := rfl, received_eq := rfl, work_eq := rfl
                              upgrade_eq := rfl, error_eq := rfl, traits_eq := rfl, continue_due_eq := rfl
                              sent100_eq := rfl, expects_eq := rfl }
                    | some row =>
                      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
                      ok_simp h
                      obtain ⟨s3, hact, h⟩ := h
                      obtain ⟨s4, hs4, h⟩ := h
                      obtain ⟨s5, hsend, h⟩ := h
                      refine .sent hcl hw hrok hall hk facts empty bytes asked traits s1 s2 s3 s4 s5
                        pend row number _ r2 hfacts hemp hguard henc hpend ?_ hsr_call hins hact hs4 hsend h.symm
                      exact { asked_eq := rfl, close_eq := rfl, received_eq := rfl, work_eq := rfl
                              upgrade_eq := rfl, error_eq := rfl, traits_eq := rfl, continue_due_eq := rfl
                              sent100_eq := rfl, expects_eq := rfl }
  · intro h
    unfold rules.Http1.client_request
    cases h with
    | notReady hbad hres =>
      cases hw : s.write with
      | Body _ | Ended => simp [hres]; rw [← hw]
      | Ready =>
        have hsrv : s.server = true := hbad.resolve_right (by simp [hw])
        simp [hsrv, hres]; rw [← hsrv, ← hw]
    | badRead hcl hw hr hres =>
      have hsr : ({ s with server := false, read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hcl, ← hw]
      cases hrs : s.read with
      | Head | Body _ => simp [clientRequestReadOk, hrs] at hr
      | Paused | Discard | Ended =>
        rw [hrs] at hsr
        simp [hw, hcl, hres, hsr]
    | notAllowed hcl hw hr hall hres =>
      have hsr : ({ s with server := false, read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hcl, ← hw]
      cases hrs : s.read with
      | Paused | Discard | Ended => simp [clientRequestReadOk, hrs] at hr
      | Head | Body _ =>
        rw [hrs] at hsr
        simp [hw, hcl, hall, hres, hsr]
    | badKind hcl hw hr hall hk hres =>
      have hsr : ({ s with server := false, read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hcl, ← hw]
      cases hrs : s.read with
      | Paused | Discard | Ended => simp [clientRequestReadOk, hrs] at hr
      | Head | Body _ =>
        rw [hrs] at hsr
        cases kind <;> simp [clientRequestBadKind] at hk <;> simp [hw, hcl, hall, hres, hsr]
    | guardRefused hcl hw hr hall hk facts empty hfacts hemp hguard hres =>
      have hsr : ({ s with server := false, read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hcl, ← hw]
      cases hrs : s.read with
      | Paused | Discard | Ended => simp [clientRequestReadOk, hrs] at hr
      | Head | Body _ =>
        rw [hrs] at hsr
        cases kind <;> simp [clientRequestBadKind] at hk <;> (
          simp [-Bool.or_eq_true, hw, hcl, hall, hfacts, hemp]
          rw [client_request_guard_eq]
          change (if clientRequestCanSend s facts empty wait = true then _ else _) = _
          simp only [hguard, Bool.false_eq_true, ↓reduceIte, hsr, hres])
    | encodeNone hcl hw hr hall hk facts empty s1 hfacts hemp hguard henc hres =>
      have hsr : ({ s with server := false, read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hcl, ← hw]
      cases hrs : s.read with
      | Paused | Discard | Ended => simp [clientRequestReadOk, hrs] at hr
      | Head | Body _ =>
        rw [hrs] at hsr
        cases kind <;> simp [clientRequestBadKind] at hk <;> (
          simp [-Bool.or_eq_true, hw, hcl, hall, hfacts, hemp]
          rw [client_request_guard_eq]
          change (if clientRequestCanSend s facts empty wait = true then _ else _) = _
          simp only [hguard, ↓reduceIte, hsr]
          rw [henc]; simp [hres])
    | overrun hcl hw hr hall hk facts empty bytes asked traits s1 pend info r2 hfacts hemp hguard
        henc hpend hinfo hsr_call hres =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.traits_eq; have h8 := hinfo.continue_due_eq; have h9 := hinfo.sent100_eq
      have h10 := hinfo.expects_eq
      cases info; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hsr_call
      have hsr : ({ s with server := false, read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hcl, ← hw]
      have hs1_r : ∀ r, r = s1.read →
          ({ s1 with read := r, rules := r2, overrun := true } : Http1 B H K C HEAD LINES PENDING USER WIRE) =
          { s1 with rules := r2, overrun := true } := fun r hr' => by subst hr'; rfl
      cases hrs : s.read with
      | Paused | Discard | Ended => simp [clientRequestReadOk, hrs] at hr
      | Head | Body _ =>
        rw [hrs] at hsr
        cases kind <;> simp [clientRequestBadKind] at hk <;> (
          simp [-Bool.or_eq_true, hw, hcl, hall, hfacts, hemp]
          rw [client_request_guard_eq]
          change (if clientRequestCanSend s facts empty wait = true then _ else _) = _
          simp only [hguard, ↓reduceIte, hsr]
          rw [henc]; simp only [bind_ok, uncurry_apply_pair]; rw [hpend]; simp only [bind_ok]
          cases hsr1 : s1.read <;> (
            simp only [bind_ok, uncurry_apply_pair]; rw [hkept_eq]; simp only [bind_ok]
            rw [hsr_call]; simp only [bind_ok, uncurry_apply_pair]
            rw [hs1_r _ hsr1.symm, hres]))
    | insertNone hcl hw hr hall hk facts empty bytes asked traits s1 s2 pend number info r2 hfacts
        hemp hguard henc hpend hinfo hsr_call hins hres =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.traits_eq; have h8 := hinfo.continue_due_eq; have h9 := hinfo.sent100_eq
      have h10 := hinfo.expects_eq
      cases info; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hsr_call
      have hsr : ({ s with server := false, read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hcl, ← hw]
      have hs1_r : ∀ r, r = s1.read →
          ({ s1 with read := r, rules := r2 } : Http1 B H K C HEAD LINES PENDING USER WIRE) =
          { s1 with rules := r2 } := fun r hr' => by subst hr'; rfl
      cases hrs : s.read with
      | Paused | Discard | Ended => simp [clientRequestReadOk, hrs] at hr
      | Head | Body _ =>
        rw [hrs] at hsr
        cases kind <;> simp [clientRequestBadKind] at hk <;> (
          simp [-Bool.or_eq_true, hw, hcl, hall, hfacts, hemp]
          rw [client_request_guard_eq]
          change (if clientRequestCanSend s facts empty wait = true then _ else _) = _
          simp only [hguard, ↓reduceIte, hsr]
          rw [henc]; simp only [bind_ok, uncurry_apply_pair]; rw [hpend]; simp only [bind_ok]
          cases hsr1 : s1.read <;> (
            simp only [bind_ok, uncurry_apply_pair]; rw [hkept_eq]; simp only [bind_ok]
            rw [hsr_call]; simp only [bind_ok, uncurry_apply_pair]
            rw [hs1_r _ hsr1.symm, hins]; simp only [bind_ok, uncurry_apply_pair]
            simp only [↓reduceIte, hres]))
    | sent hcl hw hr hall hk facts empty bytes asked traits s1 s2 s3 s4 s5 pend row number info r2
        hfacts hemp hguard henc hpend hinfo hsr_call hins hact hs4 hsend hres =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.traits_eq; have h8 := hinfo.continue_due_eq; have h9 := hinfo.sent100_eq
      have h10 := hinfo.expects_eq
      cases info; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hsr_call
      have hsr : ({ s with server := false, read := s.read, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s := by
        rw [← hcl, ← hw]
      have hs1_r : ∀ r, r = s1.read →
          ({ s1 with read := r, rules := r2 } : Http1 B H K C HEAD LINES PENDING USER WIRE) =
          { s1 with rules := r2 } := fun r hr' => by subst hr'; rfl
      cases hrs : s.read with
      | Paused | Discard | Ended => simp [clientRequestReadOk, hrs] at hr
      | Head | Body _ =>
        rw [hrs] at hsr
        cases kind <;> simp [clientRequestBadKind] at hk <;> (
          simp [-Bool.or_eq_true, hw, hcl, hall, hfacts, hemp]
          rw [client_request_guard_eq]
          change (if clientRequestCanSend s facts empty wait = true then _ else _) = _
          simp only [hguard, ↓reduceIte, hsr]
          rw [henc]; simp only [bind_ok, uncurry_apply_pair]; rw [hpend]; simp only [bind_ok]
          cases hsr1 : s1.read <;> (
            simp only [hsr1] at hact
            simp only [bind_ok, uncurry_apply_pair]; rw [hkept_eq]; simp only [bind_ok]
            rw [hsr_call]; simp only [bind_ok, uncurry_apply_pair]
            rw [hs1_r _ hsr1.symm, hins]; simp only [bind_ok, uncurry_apply_pair]
            rw [ite_eq_right (by simp)]
            rw [hact]; simp only [bind_ok]; rw [hs4]; simp only [bind_ok]; rw [hsend]; simp only [bind_ok, hres]))

/-- Pure tail of `client_request` after `send_request` returns `some number`. -/
structure ClientReqInsertTail (s1 s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r2 : connection.Rules PENDING) (number : U64) (kept : Option H) (done : Bool) where
  o2 : Option Usize
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  insert_call : rules.Http1.insert aR aM cB hH kK cC { s1 with rules := r2 } number kept = ok (o2, s2)
  after :
    (o2 = none ∧ done = false ∧ s' = s2) ∨
    (o2 ≠ none ∧ done = true ∧
      SameCore { s2 with write := s'.write } s' ∧ s'.user = s2.user)

/-- Witness data when `rules.Http1.client_request` reaches `connection.Rules.send_request`. -/
structure ClientReqSendData (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (line : rules.RequestLine) (done : Bool) where
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  core1 : SameCore s s1
  user1 : s1.user = s.user
  allow : connection.Rules.request_allowed s.rules = ok true
  asked : fictionet_proto_http1.http1.head.Asked
  traits : connection.RequestTraits
  enc : EncodeReqData
  enc_some : EncodeReqSome hH head line asked traits enc
  info : connection.Info
  info_asked : info.asked = asked
  info_traits : info.traits = traits
  o1 : Option U64
  r2 : connection.Rules PENDING
  send_req : connection.Rules.send_request s1.rules info = ok (o1, r2)
  on_none : o1 = none → done = false ∧ s' = { s1 with rules := r2, overrun := true }
  on_some : ∀ number, o1 = some number →
    ∃ kept, Nonempty (ClientReqInsertTail aR aM cB hH kK cC s1 s' r2 number kept done)

/-- Full outcome of `rules.Http1.client_request` on a client state. -/
inductive ClientRequestOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (line : rules.RequestLine) (done : Bool) : Prop where
  | refused (hd : done = false) (core : SameCore s s') (user : s'.user = s.user)
  | afterSendReq (h : ClientReqSendData aR aM cB hH kK cC s s' head line done)

/-- `rules.Http1.client_request` on a server is a no-op returning `false`. -/
theorem client_request_server_noop (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext)
    (d : Bool)
    (h : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait ctx = ok (d, s')) :
    d = false ∧ s' = s := by
  match (client_request_iff aR aM cB hH kK cC s head line room kind wait ctx (d, s')).mp h with
  | .notReady _ hres => simp only [Prod.mk.injEq] at hres; exact hres
  | .badRead hcl .. | .notAllowed hcl .. | .badKind hcl .. | .guardRefused hcl ..
  | .encodeNone hcl .. | .overrun hcl .. | .insertNone hcl .. | .sent hcl .. =>
    rw [hsrv] at hcl; cases hcl

theorem client_request_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool)
    (rctx : RequestContext) (done : Bool)
    (h : rules.Http1.client_request aR aM cB hH kK cC s head line room kind wait rctx = ok (done, s')) :
    ClientRequestOutcome aR aM cB hH kK cC s s' head line done := by
  cases (client_request_iff aR aM cB hH kK cC s head line room kind wait rctx (done, s')).mp h with
  | notReady _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl (SameCore.refl _) rfl
  | badRead _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl (SameCore.refl _) rfl
  | notAllowed _ _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl (SameCore.refl _) rfl
  | badKind _ _ _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl (SameCore.refl _) rfl
  | guardRefused _ _ _ _ _ _ _ _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl (SameCore.refl _) rfl
  | encodeNone _ _ _ _ _ _ _ s1 _ _ _ henc hres =>
    obtain ⟨sc1, hu1, _⟩ := encode_request_core aR aM cB hH kK cC s head line room kind wait rctx (none, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl sc1 hu1
  | overrun _ _ _ hall _ _ _ bytes asked traits s1 _ info r2 _ _ _ henc _ hinfo hsr hres =>
    obtain ⟨sc1, hu1, hmeth_of⟩ := encode_request_core aR aM cB hH kK cC s head line room kind wait rctx
      (some (bytes, asked, traits), s1) henc
    obtain ⟨enc, henc_some⟩ := hmeth_of bytes asked traits rfl
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .afterSendReq {
      s1 := s1, core1 := sc1, user1 := hu1, allow := hall
      asked := asked, traits := traits, enc := enc, enc_some := henc_some
      info := info, info_asked := hinfo.asked_eq, info_traits := hinfo.traits_eq
      o1 := none, r2 := r2, send_req := hsr
      on_none := fun _ => ⟨rfl, rfl⟩
      on_some := fun _ h' => by cases h'
    }
  | insertNone _ _ _ hall _ _ _ bytes asked traits s1 s2 _ number info r2 _ _ _ henc _ hinfo hsr hins hres =>
    obtain ⟨sc1, hu1, hmeth_of⟩ := encode_request_core aR aM cB hH kK cC s head line room kind wait rctx
      (some (bytes, asked, traits), s1) henc
    obtain ⟨enc, henc_some⟩ := hmeth_of bytes asked traits rfl
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .afterSendReq {
      s1 := s1, core1 := sc1, user1 := hu1, allow := hall
      asked := asked, traits := traits, enc := enc, enc_some := henc_some
      info := info, info_asked := hinfo.asked_eq, info_traits := hinfo.traits_eq
      o1 := some number, r2 := r2, send_req := hsr
      on_none := fun h' => by cases h'
      on_some := fun num h' => by
        simp only [Option.some.injEq] at h'; subst h'
        exact ⟨_, ⟨{ o2 := none, s2 := s', insert_call := hins, after := Or.inl ⟨rfl, rfl, rfl⟩ }⟩⟩
    }
  | sent _ _ _ hall _ facts empty bytes asked traits s1 s2 s3 s4 s5 _ row number info r2 _ _ _ henc _
      hinfo hsr hins hact hs4 hsend hres =>
    obtain ⟨sc1, hu1, hmeth_of⟩ := encode_request_core aR aM cB hH kK cC s head line room kind wait rctx
      (some (bytes, asked, traits), s1) henc
    obtain ⟨enc, henc_some⟩ := hmeth_of bytes asked traits rfl
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    obtain ⟨sc3, hu3⟩ := active_core aR aM cB hH kK cC _ s3 hact
    have sc4 : SameCore { s3 with write := s4.write } s4 ∧ s4.user = s3.user := by
      cases empty
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs4
        have hsb := start_request_body_effect aR aM cB hH kK cC s3 number kind wait facts.expects s4 hs4
        exact ⟨{ server := hsb.server, config := hsb.config, rules := hsb.rules, read := hsb.read,
                 write := rfl, connection := hsb.connection, decoder := hsb.decoder,
                 reading := hsb.reading, segment := hsb.segment, carry := hsb.carry,
                 below := hsb.below, exchanges := hsb.exchanges, oldest := hsb.oldest,
                 handoff := hsb.handoff }, hsb.user⟩
      · simp only [↓reduceIte, ok_eq_ok] at hs4; subst hs4; exact ⟨SameCore.refl _, rfl⟩
    obtain ⟨sc5, hu5⟩ := send_core aR aM cB hH kK cC s4 _ s' hsend
    exact .afterSendReq {
      s1 := s1, core1 := sc1, user1 := hu1, allow := hall
      asked := asked, traits := traits, enc := enc, enc_some := henc_some
      info := info, info_asked := hinfo.asked_eq, info_traits := hinfo.traits_eq
      o1 := some number, r2 := r2, send_req := hsr
      on_none := fun h' => by cases h'
      on_some := fun num h' => by
        simp only [Option.some.injEq] at h'; subst h'
        exact ⟨_, ⟨{
          o2 := some row, s2 := s2, insert_call := hins,
          after := Or.inr ⟨by simp, rfl,
            { server := sc5.server.trans (sc4.1.server.trans sc3.server)
              config := sc5.config.trans (sc4.1.config.trans sc3.config)
              rules := sc5.rules.trans (sc4.1.rules.trans sc3.rules)
              read := sc5.read.trans (sc4.1.read.trans sc3.read)
              write := rfl
              connection := sc5.connection.trans (sc4.1.connection.trans sc3.connection)
              decoder := sc5.decoder.trans (sc4.1.decoder.trans sc3.decoder)
              reading := sc5.reading.trans (sc4.1.reading.trans sc3.reading)
              segment := sc5.segment.trans (sc4.1.segment.trans sc3.segment)
              carry := sc5.carry.trans (sc4.1.carry.trans sc3.carry)
              below := sc5.below.trans (sc4.1.below.trans sc3.below)
              exchanges := sc5.exchanges.trans (sc4.1.exchanges.trans sc3.exchanges)
              oldest := sc5.oldest.trans (sc4.1.oldest.trans sc3.oldest)
              handoff := sc5.handoff.trans (sc4.1.handoff.trans sc3.handoff) },
            hu5.trans (sc4.2.trans hu3)⟩ }⟩⟩
    }

end ClientRequestEffect

end Http1EngineRuns
