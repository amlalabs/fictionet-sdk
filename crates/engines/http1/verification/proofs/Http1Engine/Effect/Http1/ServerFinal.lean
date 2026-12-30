module
public import Http1Engine.Effect.Http1.EncodeResponse
public import Http1Engine.Effect.Http1.SendError
import all FictionetEngineHttp1.Groups.rules_Http1_server_final
import all FictionetEngineHttp1.Groups.rules_closes_response
@[expose] public section

/-! # Effect lemma for `rules.Http1.server_final` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok bind_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerFinalEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure closing flag computed by `rules.Http1.server_final` for a valid final response. -/
def serverFinalCloses (exchange : connection.Info) (facts : fields.Facts)
    (response : rules.ResponseMessage) (drain : Bool) : Bool :=
  exchange.close || (!drain && !exchange.received) || facts.connection.close ||
    (match response.kind with | .UntilClose => true | _ => false) ||
    (facts.coded && (response.version.minor == 0#u8))

/-- Exact branch relation for `rules.Http1.server_final`. -/
inductive ServerFinalRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (facts : fields.Facts) (head : H)
    (response : rules.ResponseMessage) (room : B) (drain : Bool)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | badKind
      (hkind : response.kind = .Tunnel ∨ response.kind = .Switched)
      (hres : res = (false, s))
  | resetNonZero
      (len : U64)
      (h205 : response.status = 205#u16)
      (hkind : response.kind = .Length len)
      (hne : len ≠ 0#u64)
      (hres : res = (false, s))
  | notAllowed
      (hkind : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched)
      (h205ok : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64)
      (hall : connection.Rules.final_allowed s.rules
        (serverFinalCloses exchange facts response drain) = ok false)
      (hres : res = (false, s))
  | encodeNone
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hkind : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched)
      (h205ok : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64)
      (hall : connection.Rules.final_allowed s.rules
        (serverFinalCloses exchange facts response drain) = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head response room
        (serverFinalCloses exchange facts response drain) = ok (none, s1))
      (hres : res = (false, s1))
  | sent
      (bytes : fictionet_core.byte_stream.octets.Octets B)
      (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (number : U64) (r : connection.Rules PENDING)
      (hkind : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched)
      (h205ok : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64)
      (hall : connection.Rules.final_allowed s.rules
        (serverFinalCloses exchange facts response drain) = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head response room
        (serverFinalCloses exchange facts response drain) = ok (some bytes, s1))
      (hnum : connection.Rules.impl.first s1.rules = ok number)
      (hfs : connection.Rules.final_sent s1.rules
        (serverFinalCloses exchange facts response drain) = ok r)
      (hres_conn : rules.Http1.resume_after_connect aR aM cB hH kK cC { s1 with rules := r }
        (match exchange.asked with | .Connect => true | _ => false) = ok s2)
      (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC s2 = ok s3)
      (hsr : rules.Http1.start_response aR aM cB hH kK cC s3 number
        (serverFinalCloses exchange facts response drain) response.kind
        (response.status != 205#u16) bytes = ok s4)
      (hres : res = (true, s4))

private theorem server_final_tail_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (facts : fields.Facts) (head : H)
    (response : rules.ResponseMessage) (room : B) (drain : Bool)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hkind : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched)
    (h205ok : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64) :
    (do
      let cl := serverFinalCloses exchange facts response drain
      let b1 ← connection.Rules.final_allowed s.rules cl
      if b1 then
        let (o, self1) ← rules.Http1.encode_response aR aM cB hH kK cC s head response room cl
        match o with
        | none => ok (false, self1)
        | some bytes =>
          let number ← connection.Rules.impl.first self1.rules
          let r ← connection.Rules.final_sent self1.rules cl
          match exchange.asked with
          | .Head =>
            let self2 ← rules.Http1.resume_after_connect aR aM cB hH kK cC { self1 with rules := r } false
            let self3 ← rules.Http1.drop_oldest aR aM cB hH kK cC self2
            let self4 ← rules.Http1.start_response aR aM cB hH kK cC self3 number cl
              response.kind (response.status != 205#u16) bytes
            ok (true, self4)
          | .Connect =>
            let self2 ← rules.Http1.resume_after_connect aR aM cB hH kK cC { self1 with rules := r } true
            let self3 ← rules.Http1.drop_oldest aR aM cB hH kK cC self2
            let self4 ← rules.Http1.start_response aR aM cB hH kK cC self3 number cl
              response.kind (response.status != 205#u16) bytes
            ok (true, self4)
          | .Other =>
            let self2 ← rules.Http1.resume_after_connect aR aM cB hH kK cC { self1 with rules := r } false
            let self3 ← rules.Http1.drop_oldest aR aM cB hH kK cC self2
            let self4 ← rules.Http1.start_response aR aM cB hH kK cC self3 number cl
              response.kind (response.status != 205#u16) bytes
            ok (true, self4)
      else ok (false, s)) = ok res ↔
    ServerFinalRun aR aM cB hH kK cC s exchange facts head response room drain res := by
  constructor
  · intro h
    ok_simp h
    obtain ⟨b1, hall, h⟩ := h
    cases b1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .notAllowed hkind h205ok hall h.symm
    | true =>
      simp only [↓reduceIte] at h; ok_simp h
      obtain ⟨o, h⟩ := h
      obtain ⟨s1, henc, h⟩ := h
      cases o with
      | none => ok_simp h; exact .encodeNone s1 hkind h205ok hall henc h.symm
      | some bytes =>
        obtain ⟨num, hnum, h⟩ := bind_eq_ok.mp h
        obtain ⟨r, hfs, h⟩ := bind_eq_ok.mp h
        cases ha : exchange.asked <;> (
          rw [ha] at h
          obtain ⟨s2, hrc, h⟩ := bind_eq_ok.mp h
          obtain ⟨s3, hdrop, h⟩ := bind_eq_ok.mp h
          obtain ⟨s4, hsr, h⟩ := bind_eq_ok.mp h
          exact .sent bytes s1 s2 s3 s4 num r hkind h205ok hall henc hnum hfs
            (by rw [ha]; exact hrc) hdrop hsr (ok_eq_ok.mp h).symm)
  · intro h
    cases h with
    | badKind hbk _ => rcases hbk with hbk | hbk; exact absurd hbk hkind.1; exact absurd hbk hkind.2
    | resetNonZero len h205 hk hne _ => exact absurd (h205ok h205 len hk) hne
    | notAllowed _ _ hall hres => dsimp only; rw [hall]; simp [hres]
    | encodeNone s1 _ _ hall henc hres =>
      dsimp only; rw [hall]; simp only [bind_ok, ↓reduceIte]; rw [henc]; simp [hres]
    | sent bytes s1 s2 s3 s4 num r _ _ hall henc hnum hfs hrc hdrop hsr hres =>
      cases ha : exchange.asked <;> (
        rw [ha] at hrc
        simp [hall, henc, hnum, hfs, hrc, hdrop, hsr, hres])

theorem closes_response_body (exchange : connection.Info) (facts : fields.Facts)
    (kind : fictionet_proto_http1.http1.head.BodyKind)
    (version : fictionet_proto_http1.http1.start.Version) (drain : Bool) :
    rules.closes_response exchange facts kind version drain =
      ok (exchange.close || (!drain && !exchange.received) || facts.connection.close ||
        (match kind with | .UntilClose => true | _ => false) || (facts.coded && (version.minor == 0#u8))) := by
  cases hex : exchange.close <;> cases drain <;> cases hr : exchange.received <;>
    simp [rules.closes_response, hex, hr]
  all_goals
    cases hc : facts.connection.close <;> cases kind <;> cases hcode : facts.coded <;>
      simp [*]
  all_goals
    split <;> simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]

/-- The response builder and the room check use the same closing flag. -/
theorem closes_response_eq (exchange : connection.Info) (facts : fields.Facts)
    (response : rules.ResponseMessage) (drain : Bool) :
    rules.closes_response exchange facts response.kind response.version drain =
      ok (serverFinalCloses exchange facts response drain) :=
  closes_response_body exchange facts response.kind response.version drain

/-- Exact two-way effect lemma for `rules.Http1.server_final`. -/
theorem server_final_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (facts : fields.Facts) (head : H)
    (response : rules.ResponseMessage) (room : B) (drain : Bool)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain = ok res ↔
    ServerFinalRun aR aM cB hH kK cC s exchange facts head response room drain res := by
  have bad (kind : response.kind = .Tunnel ∨ response.kind = .Switched)
      (effect : rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain =
        ok (false, s)) :
      rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain = ok res ↔
      ServerFinalRun aR aM cB hH kK cC s exchange facts head response room drain res := by
    rw [effect, ok_eq_ok]
    constructor
    · intro eq
      exact .badKind kind eq.symm
    · intro run
      cases run with
      | badKind _ eq => exact eq.symm
      | resetNonZero _ _ hk _ _ => rcases kind with hk' | hk' <;> rw [hk'] at hk <;> cases hk
      | notAllowed ne _ _ _ | encodeNone _ ne _ _ _ _ | sent _ _ _ _ _ _ _ ne _ _ _ _ _ _ _ _ _ =>
        exact (kind.elim ne.1 ne.2).elim
  by_cases tunnel : response.kind = .Tunnel
  · exact bad (.inl tunnel) (by simp [rules.Http1.server_final, tunnel])
  by_cases switched : response.kind = .Switched
  · exact bad (.inr switched) (by simp [rules.Http1.server_final, switched])
  by_cases reset : ∃ len, response.status = 205#u16 ∧ response.kind = .Length len ∧ len ≠ 0#u64
  · obtain ⟨len, status, kind, nonzero⟩ := reset
    have effect : rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain =
        ok (false, s) := by
      have positive : len.val ≠ 0 := fun eq =>
        nonzero (UScalar.eq_of_val_eq (by simpa using eq))
      simp [rules.Http1.server_final, status, kind, positive]
    rw [effect, ok_eq_ok]
    constructor
    · intro eq
      exact .resetNonZero len status kind nonzero eq.symm
    · intro run
      cases run with
      | badKind invalid _ => exact (invalid.elim tunnel switched).elim
      | resetNonZero _ _ _ _ eq => exact eq.symm
      | notAllowed _ valid _ _ | encodeNone _ _ valid _ _ _ | sent _ _ _ _ _ _ _ _ valid _ _ _ _ _ _ _ _ =>
        exact (nonzero (valid status len kind)).elim
  · have valid : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64 := by
      intro status len kind
      by_contra nonzero
      exact reset ⟨len, status, kind, nonzero⟩
    have tail := server_final_tail_iff aR aM cB hH kK cC s exchange facts head response room drain res
      ⟨tunnel, switched⟩ valid
    cases kind : response.kind with
    | Tunnel => exact (tunnel kind).elim
    | Switched => exact (switched kind).elim
    | Length len =>
      by_cases status : response.status = 205#u16
      · have zero := valid status len kind
        simp only [rules.Http1.server_final, kind, status, zero, closes_response_body, serverFinalCloses,
          bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] at ⊢ tail
        exact tail
      · simp only [rules.Http1.server_final, kind, status, closes_response_body, serverFinalCloses,
          bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] at ⊢ tail
        exact tail
    | None | Chunked | UntilClose =>
      by_cases status : response.status = 205#u16 <;>
        simp only [rules.Http1.server_final, kind, status, closes_response_body, serverFinalCloses,
          bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true] at ⊢ tail <;>
        exact tail

/-- Final response commit data from `server_final`. -/
structure RespondFinalData (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (exchange : connection.Info)
    (cl : Bool) (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r : connection.Rules PENDING) where
  not_1xx : ¬ (100 ≤ response.status.val ∧ response.status.val ≤ 199)
  not_tunnel : exchange.asked = .Connect → ¬ (200 ≤ response.status.val ∧ response.status.val ≤ 299)
  close_imp : exchange.close = true → cl = true
  allowed : connection.Rules.final_allowed s.rules cl = ok true
  core1 : SameCore s s1
  user1 : s1.user = s.user
  final_sent : connection.Rules.final_sent s1.rules cl = ok r
  resume : ∃ connect, rules.Http1.resume_after_connect aR aM cB hH kK cC { s1 with rules := r } connect = ok s2
  drop : rules.Http1.drop_oldest aR aM cB hH kK cC s2 = ok s3
  start : StartRespCall aR aM cB hH kK cC s3 s' cl

/-- Summary outcome of `rules.Http1.server_final`. -/
inductive ServerFinalOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (exchange : connection.Info) (done : Bool) : Prop where
  | refused (hd : done = false) (sc : SameCore s s') (hu : s'.user = s.user)
  | sent (hd : done = true) (cl : Bool)
      (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : connection.Rules PENDING)
      (h : RespondFinalData aR aM cB hH kK cC s s' response exchange cl s1 s2 s3 r)

theorem server_final_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (facts : fields.Facts) (head : H)
    (response : rules.ResponseMessage) (room : B) (drain : Bool)
    (hnot1xx : ¬ (100 ≤ response.status.val ∧ response.status.val ≤ 199))
    (hntun : exchange.asked = .Connect → ¬ (200 ≤ response.status.val ∧ response.status.val ≤ 299))
    (done : Bool)
    (h : rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain = ok (done, s')) :
    ServerFinalOutcome aR aM cB hH kK cC s s' response exchange done := by
  cases (server_final_iff aR aM cB hH kK cC s exchange facts head response room drain (done, s')).mp h with
  | badKind _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | resetNonZero _ _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | notAllowed _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | encodeNone s1 _ _ _ henc hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head response room _ (none, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl sc1 hu1
  | sent bytes s1 s2 s3 s4 num r _ _ hall henc _ hfs hrc hdrop hsr hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head response room _ (some bytes, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .sent rfl (serverFinalCloses exchange facts response drain) s1 s2 s3 r {
      not_1xx := hnot1xx, not_tunnel := hntun
      close_imp := fun hc => by unfold serverFinalCloses; simp [hc]
      allowed := hall, core1 := sc1, user1 := hu1, final_sent := hfs
      resume := ⟨_, hrc⟩, drop := hdrop
      start := { number := num, kind := response.kind, ca := response.status != 205#u16,
                 bytes := bytes, call := hsr }
    }

end ServerFinalEffect

end Http1EngineRuns
