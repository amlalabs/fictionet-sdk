module
public import Http1Engine.Effect.Http1.EncodeResponse
import all FictionetEngineHttp1.Groups.rules_Http1_server_interim
@[expose] public section

/-! # Effect lemma for `rules.Http1.server_interim` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerInterimEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.server_interim`. -/
inductive ServerInterimRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (facts : fields.Facts) (head : H)
    (response : rules.ResponseMessage) (room : B)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | badKind
      (hkind : response.kind ≠ .None)
      (hres : res = (false, s))
  | notAllowed
      (hkind : response.kind = .None)
      (hall : connection.Rules.interim_allowed s.rules facts.connection.close = ok false)
      (hres : res = (false, s))
  | encodeNone
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hkind : response.kind = .None)
      (hall : connection.Rules.interim_allowed s.rules facts.connection.close = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head
        { response with kind := .None } room facts.connection.close = ok (none, s1))
      (hres : res = (false, s1))
  | sentClose
      (bytes : fictionet_core.byte_stream.octets.Octets B)
      (s1 s2 s3 s4 s5 s6 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (hkind : response.kind = .None)
      (hall : connection.Rules.interim_allowed s.rules facts.connection.close = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head
        { response with kind := .None } room facts.connection.close = ok (some bytes, s1))
      (hs2 : (if exchange.expect.continue_due && (response.status != 100#u16)
        then rules.Http1.continue_now aR aM cB hH kK cC s1 exchange else ok s1) = ok s2)
      (hint : connection.Rules.interim_sent s2.rules response.status facts.connection.close = ok r)
      (hact : rules.Http1.active aR aM cB hH kK cC { s2 with rules := r } = ok s3)
      (hsend : rules.Http1.send aR aM cB hH kK cC s3 (Wire.Octets bytes false) = ok s4)
      (hcl : facts.connection.close = true)
      (hhc : rules.Http1.half_close aR aM cB hH kK cC s4 = ok s5)
      (hfc : rules.Http1.finish_closure aR aM cB hH kK cC s5 false = ok s6)
      (hres : res = (true, s6))
  | sentKeep
      (bytes : fictionet_core.byte_stream.octets.Octets B)
      (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (hkind : response.kind = .None)
      (hall : connection.Rules.interim_allowed s.rules facts.connection.close = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head
        { response with kind := .None } room facts.connection.close = ok (some bytes, s1))
      (hs2 : (if exchange.expect.continue_due && (response.status != 100#u16)
        then rules.Http1.continue_now aR aM cB hH kK cC s1 exchange else ok s1) = ok s2)
      (hint : connection.Rules.interim_sent s2.rules response.status facts.connection.close = ok r)
      (hact : rules.Http1.active aR aM cB hH kK cC { s2 with rules := r } = ok s3)
      (hsend : rules.Http1.send aR aM cB hH kK cC s3 (Wire.Octets bytes false) = ok s4)
      (hcl : facts.connection.close = false)
      (hres : res = (true, s4))

/-- Exact two-way effect lemma for `rules.Http1.server_interim`. -/
theorem server_interim_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (facts : fields.Facts) (head : H)
    (response : rules.ResponseMessage) (room : B)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.server_interim aR aM cB hH kK cC s exchange facts head response room = ok res ↔
    ServerInterimRun aR aM cB hH kK cC s exchange facts head response room res := by
  constructor
  · intro h
    unfold rules.Http1.server_interim at h
    ok_simp h
    obtain ⟨bk, h⟩ := h
    obtain ⟨b, hbk, h⟩ := h
    cases hk : response.kind with
    | Tunnel | Switched | Chunked | UntilClose | Length _ =>
      rw [hk] at hbk; simp only [ok_eq_ok, Prod.mk.injEq] at hbk
      obtain ⟨rfl, rfl⟩ := hbk
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .badKind (by simp [hk]) h.symm
    | None =>
      rw [hk] at hbk; simp only [ok_eq_ok, Prod.mk.injEq] at hbk
      obtain ⟨rfl, rfl⟩ := hbk
      simp only [↓reduceIte] at h
      ok_simp h
      obtain ⟨b1, hall, h⟩ := h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
        exact .notAllowed hk hall h.symm
      | true =>
        simp only [↓reduceIte] at h; ok_simp h
        obtain ⟨o, h⟩ := h
        obtain ⟨s1, henc, h⟩ := h
        cases o with
        | none => ok_simp h; exact .encodeNone s1 hk hall henc h.symm
        | some bytes =>
          ok_simp h
          obtain ⟨s2, hs2, h⟩ := h
          obtain ⟨r, hint, h⟩ := h
          obtain ⟨s3, hact, h⟩ := h
          obtain ⟨s4, hsend, h⟩ := h
          cases hcl : facts.connection.close with
          | true =>
            rw [hcl] at h; simp only [↓reduceIte] at h; ok_simp h
            obtain ⟨s5, hhc, h⟩ := h
            obtain ⟨s6, hfc, h⟩ := h
            exact .sentClose bytes s1 s2 s3 s4 s5 s6 r hk hall henc hs2 hint hact hsend hcl hhc hfc h.symm
          | false =>
            rw [hcl] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
            exact .sentKeep bytes s1 s2 s3 s4 r hk hall henc hs2 hint hact hsend hcl h.symm
  · intro h
    unfold rules.Http1.server_interim
    cases h with
    | badKind hkind hres =>
      cases hk : response.kind with
      | None => exact absurd hk hkind
      | Tunnel | Switched | Chunked | UntilClose | Length _ => simp [hres]
    | notAllowed hkind hall hres =>
      simp [hkind, hall, hres]
    | encodeNone s1 hkind hall henc hres =>
      simp [hkind, hall, henc, hres]
    | sentClose bytes s1 s2 s3 s4 s5 s6 r hkind hall henc hs2 hint hact hsend hcl hhc hfc hres =>
      simp [-Bool.and_eq_true, hkind, hall, henc, hs2, hint, hact, hsend]
      simp [hcl, hhc, hfc, hres]
    | sentKeep bytes s1 s2 s3 s4 r hkind hall henc hs2 hint hact hsend hcl hres =>
      simp [-Bool.and_eq_true, hkind, hall, henc, hs2, hint, hact, hsend]
      simp [hcl, hres]

/-- Interim commit data from `server_interim`. -/
structure RespondInterimData (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (exchange : connection.Info)
    (closes : Bool) (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r : connection.Rules PENDING) : Prop where
  status_1xx : 100 ≤ response.status.val ∧ response.status.val ≤ 199
  ne_101 : response.status.val ≠ 101
  allowed : connection.Rules.interim_allowed s.rules closes = ok true
  core1 : SameCore s s1
  user1 : s1.user = s.user
  cont_step :
    (exchange.expect.continue_due = true ∧ response.status ≠ 100#u16 ∧
      rules.Http1.continue_now aR aM cB hH kK cC s1 exchange = ok s2) ∨
    ((exchange.expect.continue_due = false ∨ response.status.val = 100) ∧ s2 = s1)
  interim_sent : connection.Rules.interim_sent s2.rules response.status closes = ok r
  active : rules.Http1.active aR aM cB hH kK cC { s2 with rules := r } = ok s3
  send : ∃ bytes, rules.Http1.send aR aM cB hH kK cC s3 (Wire.Octets bytes false) = ok s4
  after : (closes = true ∧ ∃ s5, rules.Http1.half_close aR aM cB hH kK cC s4 = ok s5 ∧
      rules.Http1.finish_closure aR aM cB hH kK cC s5 false = ok s') ∨
    (closes = false ∧ s' = s4)

/-- Summary outcome of `rules.Http1.server_interim`. -/
inductive ServerInterimOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (exchange : connection.Info) (done : Bool) : Prop where
  | refused (hd : done = false) (sc : SameCore s s') (hu : s'.user = s.user)
  | sent (hd : done = true) (closes : Bool)
      (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : connection.Rules PENDING)
      (h : RespondInterimData aR aM cB hH kK cC s s' response exchange closes s1 s2 s3 s4 r)

private theorem cont_step_of_if (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (response : rules.ResponseMessage)
    (hs2 : (if exchange.expect.continue_due && (response.status != 100#u16)
      then rules.Http1.continue_now aR aM cB hH kK cC s1 exchange else ok s1) = ok s2) :
    (exchange.expect.continue_due = true ∧ response.status ≠ 100#u16 ∧
      rules.Http1.continue_now aR aM cB hH kK cC s1 exchange = ok s2) ∨
    ((exchange.expect.continue_due = false ∨ response.status.val = 100) ∧ s2 = s1) := by
  split at hs2
  · rename_i hcd
    simp only [Bool.and_eq_true, bne_iff_ne] at hcd
    exact Or.inl ⟨hcd.1, hcd.2, hs2⟩
  · rename_i hncd
    ok_simp hs2
    by_cases h100 : response.status = 100#u16
    · exact Or.inr ⟨Or.inr (by rw [h100]; rfl), hs2.symm⟩
    · simp [h100] at hncd; exact Or.inr ⟨Or.inl hncd, hs2.symm⟩

theorem server_interim_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (facts : fields.Facts) (head : H)
    (response : rules.ResponseMessage) (room : B)
    (h1xx : 100 ≤ response.status.val ∧ response.status.val ≤ 199)
    (hne101 : response.status.val ≠ 101) (done : Bool)
    (h : rules.Http1.server_interim aR aM cB hH kK cC s exchange facts head response room = ok (done, s')) :
    ServerInterimOutcome aR aM cB hH kK cC s s' response exchange done := by
  cases (server_interim_iff aR aM cB hH kK cC s exchange facts head response room (done, s')).mp h with
  | badKind _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | notAllowed _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | encodeNone s1 _ _ henc hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head _ room _ (none, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl sc1 hu1
  | sentClose bytes s1 s2 s3 s4 s5 s6 r _ hall henc hs2 hint hact hsend hcl hhc hfc hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head _ room _ (some bytes, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .sent rfl facts.connection.close s1 s2 s3 s4 r {
      status_1xx := h1xx, ne_101 := hne101, allowed := hall
      core1 := sc1, user1 := hu1
      cont_step := cont_step_of_if aR aM cB hH kK cC s1 s2 exchange response hs2
      interim_sent := hint, active := hact, send := ⟨bytes, hsend⟩
      after := Or.inl ⟨hcl, s5, hhc, hfc⟩
    }
  | sentKeep bytes s1 s2 s3 s4 r _ hall henc hs2 hint hact hsend hcl hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head _ room _ (some bytes, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .sent rfl facts.connection.close s1 s2 s3 s' r {
      status_1xx := h1xx, ne_101 := hne101, allowed := hall
      core1 := sc1, user1 := hu1
      cont_step := cont_step_of_if aR aM cB hH kK cC s1 s2 exchange response hs2
      interim_sent := hint, active := hact, send := ⟨bytes, hsend⟩
      after := Or.inr ⟨hcl, rfl⟩
    }

end ServerInterimEffect

end Http1EngineRuns
