module
public import Http1Engine.Effect.Http1.EncodeResponse
public import Http1Engine.Effect.Http1.SendError
import all FictionetEngineHttp1.Groups.rules_Http1_server_final
@[expose] public section

/-! # Effect lemma for `rules.Http1.server_final` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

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
        ok_simp h
        obtain ⟨num, hnum, h⟩ := h
        obtain ⟨r, hfs, h⟩ := h
        cases ha : exchange.asked <;> (
          rw [ha] at h; ok_simp h
          obtain ⟨s2, hrc, h⟩ := h
          obtain ⟨s3, hdrop, h⟩ := h
          obtain ⟨s4, hsr, h⟩ := h
          exact .sent bytes s1 s2 s3 s4 num r hkind h205ok hall henc hnum hfs
            (by rw [ha]; exact hrc) hdrop hsr h.symm)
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

/-- Exact two-way effect lemma for `rules.Http1.server_final`. -/
theorem server_final_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (facts : fields.Facts) (head : H)
    (response : rules.ResponseMessage) (room : B) (drain : Bool)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain = ok res ↔
    ServerFinalRun aR aM cB hH kK cC s exchange facts head response room drain res := by
  have hrv : ({ response with version := response.version } : rules.ResponseMessage) = response := rfl
  have htail_mp : ∀ (cl : Bool),
      cl = serverFinalCloses exchange facts response drain →
      response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched →
      (response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64) →
      (do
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
        else ok (false, s)) = ok res →
      ServerFinalRun aR aM cB hH kK cC s exchange facts head response room drain res := by
    intro cl hcl hne h205ok h
    subst hcl
    exact (server_final_tail_iff aR aM cB hH kK cC s exchange facts head response room drain res hne h205ok).mp h
  have htail_mpr : ∀ (cl : Bool),
      cl = serverFinalCloses exchange facts response drain →
      response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched →
      (response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64) →
      ServerFinalRun aR aM cB hH kK cC s exchange facts head response room drain res →
      (do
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
        else ok (false, s)) = ok res := by
    intro cl hcl hne h205ok h
    subst hcl
    exact (server_final_tail_iff aR aM cB hH kK cC s exchange facts head response room drain res hne h205ok).mpr h
  have hearly_mp : ∀ (early : Bool),
      (if drain = true then ok false else if exchange.received = true then ok false else ok true) = ok early →
      early = (!drain && !exchange.received) := by
    intro early hearly
    cases hdr : drain <;> cases hrec : exchange.received <;> simp [hdr, hrec] at hearly ⊢ <;>
      exact hearly
  constructor
  · intro h
    unfold rules.Http1.server_final at h
    ok_simp h
    obtain ⟨kind, h⟩ := h
    obtain ⟨b, hkb, h⟩ := h
    cases hk : response.kind with
    | Tunnel =>
      rw [hk] at hkb; simp only [ok_eq_ok, Prod.mk.injEq] at hkb
      obtain ⟨rfl, rfl⟩ := hkb; simp only [↓reduceIte, ok_eq_ok] at h
      exact .badKind (Or.inl hk) h.symm
    | Switched =>
      rw [hk] at hkb; simp only [ok_eq_ok, Prod.mk.injEq] at hkb
      obtain ⟨rfl, rfl⟩ := hkb; simp only [↓reduceIte, ok_eq_ok] at h
      exact .badKind (Or.inr hk) h.symm
    | None =>
      rw [hk] at hkb; simp only [ok_eq_ok, Prod.mk.injEq] at hkb
      obtain ⟨rfl, rfl⟩ := hkb; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hne : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched := by simp [hk]
      have h205ok : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64 := by
        intro _ _ hkl; rw [hk] at hkl; cases hkl
      by_cases h205 : response.status = 205#u16
      · rw [ite_eq_left h205] at h; ok_simp h
        obtain ⟨early, hearly, h⟩ := h; obtain ⟨v, h⟩ := h; obtain ⟨cl, hvcl, h⟩ := h
        have hearly_eq := hearly_mp early hearly; subst hearly_eq
        have hvc : v = response.version ∧ cl = serverFinalCloses exchange facts response drain := by
          unfold serverFinalCloses; rw [hk]
          cases hexc : exchange.close with
          | true => simp [hexc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
          | false =>
            cases hc1 : (!drain && !exchange.received) with
            | true => simp [hexc, hc1] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
            | false =>
              cases hfcl : facts.connection.close with
              | true => simp [hexc, hc1, hfcl] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
              | false =>
                cases hfc : facts.coded with
                | false => simp [hexc, hc1, hfcl, hfc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
                | true =>
                  simp only [hexc, hc1, hfcl, hfc, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false, Bool.true_and] at hvcl ⊢
                  ok_simp hvcl; obtain ⟨b1, hb1, hp⟩ := hvcl; simp only [Prod.mk.injEq] at hp
                  by_cases hm : response.version.minor = 0#u8
                  · split at hb1
                    · simp only [ok_eq_ok] at hb1; exact ⟨hp.1.symm, by rw [← hp.2, ← hb1, hm]; rfl⟩
                    · exfalso; clear h htail_mp htail_mpr hearly_mp hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · split at hb1
                    · exfalso; exact hm ‹_›
                    · simp only [ok_eq_ok] at hb1; exact ⟨hp.1.symm, by rw [← hp.2, ← hb1]; simp [hm]⟩
        obtain ⟨rfl, rfl⟩ := hvc
        rw [hrv] at h; rw [← hk] at h
        exact htail_mp _ rfl hne h205ok (by rw [Http1EngineLengthBody.bind_eq_ok]; exact h)
      · rw [ite_eq_right h205] at h; ok_simp h
        obtain ⟨early, hearly, h⟩ := h; obtain ⟨v, h⟩ := h; obtain ⟨k1, h⟩ := h; obtain ⟨cl, hvcl, h⟩ := h
        have hearly_eq := hearly_mp early hearly; subst hearly_eq
        have hvc : v = response.version ∧ k1 = .None ∧ cl = serverFinalCloses exchange facts response drain := by
          unfold serverFinalCloses; rw [hk]
          cases hexc : exchange.close with
          | true => simp [hexc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
          | false =>
            cases hc1 : (!drain && !exchange.received) with
            | true => simp [hexc, hc1] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
            | false =>
              cases hfcl : facts.connection.close with
              | true => simp [hexc, hc1, hfcl] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
              | false =>
                simp only [hexc, hc1, hfcl, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false] at hvcl ⊢
                ok_simp hvcl; obtain ⟨b1, hb1, hvcl⟩ := hvcl; subst hb1
                simp only [Bool.false_eq_true, ↓reduceIte] at hvcl
                obtain ⟨v1, hvcl⟩ := hvcl; obtain ⟨b2, hb2, hp⟩ := hvcl; simp only [Prod.mk.injEq] at hp
                cases hfc : facts.coded with
                | false =>
                  simp only [hfc, Bool.false_eq_true, ↓reduceIte, bind_ok, ok_eq_ok, Prod.mk.injEq, Bool.false_and] at hb2 ⊢
                  exact ⟨hp.1.symm.trans hb2.1.symm, hp.2.1.symm, hp.2.2.symm.trans hb2.2.symm⟩
                | true =>
                  simp only [hfc, ↓reduceIte, Bool.true_and] at hb2 ⊢; ok_simp hb2
                  obtain ⟨b3, hb3, hp2⟩ := hb2; simp only [Prod.mk.injEq] at hp2
                  by_cases hm : response.version.minor = 0#u8
                  · split at hb3
                    · simp only [ok_eq_ok] at hb3
                      exact ⟨hp.1.symm.trans hp2.1.symm, hp.2.1.symm, by rw [← hp.2.2, ← hp2.2, ← hb3, hm]; rfl⟩
                    · exfalso; clear h htail_mp htail_mpr hearly_mp hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · split at hb3
                    · exfalso; exact hm ‹_›
                    · simp only [ok_eq_ok] at hb3
                      exact ⟨hp.1.symm.trans hp2.1.symm, hp.2.1.symm, by rw [← hp.2.2, ← hp2.2, ← hb3]; simp [hm]⟩
        obtain ⟨rfl, rfl, rfl⟩ := hvc
        rw [hrv] at h; rw [← hk] at h
        exact htail_mp _ rfl hne h205ok (by rw [Http1EngineLengthBody.bind_eq_ok]; exact h)
    | Chunked =>
      rw [hk] at hkb; simp only [ok_eq_ok, Prod.mk.injEq] at hkb
      obtain ⟨rfl, rfl⟩ := hkb; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hne : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched := by simp [hk]
      have h205ok : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64 := by
        intro _ _ hkl; rw [hk] at hkl; cases hkl
      by_cases h205 : response.status = 205#u16
      · rw [ite_eq_left h205] at h; ok_simp h
        obtain ⟨early, hearly, h⟩ := h; obtain ⟨v, h⟩ := h; obtain ⟨cl, hvcl, h⟩ := h
        have hearly_eq := hearly_mp early hearly; subst hearly_eq
        have hvc : v = response.version ∧ cl = serverFinalCloses exchange facts response drain := by
          unfold serverFinalCloses; rw [hk]
          cases hexc : exchange.close with
          | true => simp [hexc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
          | false =>
            cases hc1 : (!drain && !exchange.received) with
            | true => simp [hexc, hc1] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
            | false =>
              cases hfcl : facts.connection.close with
              | true => simp [hexc, hc1, hfcl] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
              | false =>
                cases hfc : facts.coded with
                | false => simp [hexc, hc1, hfcl, hfc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
                | true =>
                  simp only [hexc, hc1, hfcl, hfc, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false, Bool.true_and] at hvcl ⊢
                  ok_simp hvcl; obtain ⟨b1, hb1, hp⟩ := hvcl; simp only [Prod.mk.injEq] at hp
                  by_cases hm : response.version.minor = 0#u8
                  · split at hb1
                    · simp only [ok_eq_ok] at hb1; exact ⟨hp.1.symm, by rw [← hp.2, ← hb1, hm]; rfl⟩
                    · exfalso; clear h htail_mp htail_mpr hearly_mp hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · split at hb1
                    · exfalso; exact hm ‹_›
                    · simp only [ok_eq_ok] at hb1; exact ⟨hp.1.symm, by rw [← hp.2, ← hb1]; simp [hm]⟩
        obtain ⟨rfl, rfl⟩ := hvc
        rw [hrv] at h; rw [← hk] at h
        exact htail_mp _ rfl hne h205ok (by rw [Http1EngineLengthBody.bind_eq_ok]; exact h)
      · rw [ite_eq_right h205] at h; ok_simp h
        obtain ⟨early, hearly, h⟩ := h; obtain ⟨v, h⟩ := h; obtain ⟨k1, h⟩ := h; obtain ⟨cl, hvcl, h⟩ := h
        have hearly_eq := hearly_mp early hearly; subst hearly_eq
        have hvc : v = response.version ∧ k1 = .Chunked ∧ cl = serverFinalCloses exchange facts response drain := by
          unfold serverFinalCloses; rw [hk]
          cases hexc : exchange.close with
          | true => simp [hexc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
          | false =>
            cases hc1 : (!drain && !exchange.received) with
            | true => simp [hexc, hc1] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
            | false =>
              cases hfcl : facts.connection.close with
              | true => simp [hexc, hc1, hfcl] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
              | false =>
                simp only [hexc, hc1, hfcl, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false] at hvcl ⊢
                ok_simp hvcl; obtain ⟨b1, hb1, hvcl⟩ := hvcl; subst hb1
                simp only [Bool.false_eq_true, ↓reduceIte] at hvcl
                obtain ⟨v1, hvcl⟩ := hvcl; obtain ⟨b2, hb2, hp⟩ := hvcl; simp only [Prod.mk.injEq] at hp
                cases hfc : facts.coded with
                | false =>
                  simp only [hfc, Bool.false_eq_true, ↓reduceIte, bind_ok, ok_eq_ok, Prod.mk.injEq, Bool.false_and] at hb2 ⊢
                  exact ⟨hp.1.symm.trans hb2.1.symm, hp.2.1.symm, hp.2.2.symm.trans hb2.2.symm⟩
                | true =>
                  simp only [hfc, ↓reduceIte, Bool.true_and] at hb2 ⊢; ok_simp hb2
                  obtain ⟨b3, hb3, hp2⟩ := hb2; simp only [Prod.mk.injEq] at hp2
                  by_cases hm : response.version.minor = 0#u8
                  · split at hb3
                    · simp only [ok_eq_ok] at hb3
                      exact ⟨hp.1.symm.trans hp2.1.symm, hp.2.1.symm, by rw [← hp.2.2, ← hp2.2, ← hb3, hm]; rfl⟩
                    · exfalso; clear h htail_mp htail_mpr hearly_mp hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · split at hb3
                    · exfalso; exact hm ‹_›
                    · simp only [ok_eq_ok] at hb3
                      exact ⟨hp.1.symm.trans hp2.1.symm, hp.2.1.symm, by rw [← hp.2.2, ← hp2.2, ← hb3]; simp [hm]⟩
        obtain ⟨rfl, rfl, rfl⟩ := hvc
        rw [hrv] at h; rw [← hk] at h
        exact htail_mp _ rfl hne h205ok (by rw [Http1EngineLengthBody.bind_eq_ok]; exact h)
    | UntilClose =>
      rw [hk] at hkb; simp only [ok_eq_ok, Prod.mk.injEq] at hkb
      obtain ⟨rfl, rfl⟩ := hkb; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hne : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched := by simp [hk]
      have h205ok : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64 := by
        intro _ _ hkl; rw [hk] at hkl; cases hkl
      have hcl_t : serverFinalCloses exchange facts response drain = true := by
        unfold serverFinalCloses; simp [hk]
      by_cases h205 : response.status = 205#u16
      · rw [ite_eq_left h205] at h
        rw [← hk] at h
        exact htail_mp true hcl_t.symm hne h205ok h
      · rw [ite_eq_right h205] at h; ok_simp h
        obtain ⟨early, hearly, h⟩ := h; obtain ⟨v, h⟩ := h; obtain ⟨k1, h⟩ := h; obtain ⟨cl, hvcl, h⟩ := h
        have hearly_eq := hearly_mp early hearly; subst hearly_eq
        have hvc : v = response.version ∧ k1 = .UntilClose ∧ cl = true := by
          cases hexc : exchange.close with
          | true => simp [hexc] at hvcl; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
          | false =>
            cases hc1 : (!drain && !exchange.received) with
            | true => simp [hexc, hc1] at hvcl; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
            | false =>
              cases hfcl : facts.connection.close with
              | true => simp [hexc, hc1, hfcl] at hvcl; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
              | false =>
                simp only [hexc, hc1, hfcl, Bool.false_eq_true, ↓reduceIte] at hvcl
                ok_simp hvcl; obtain ⟨b1, hb1, hvcl⟩ := hvcl; subst hb1
                simp only [↓reduceIte] at hvcl
                obtain ⟨v1, hvcl⟩ := hvcl; obtain ⟨b2, hb2, hp⟩ := hvcl
                simp only [ok_eq_ok, Prod.mk.injEq] at hb2 hp
                exact ⟨hp.1.symm.trans hb2.1.symm, hp.2.1.symm, hp.2.2.symm.trans hb2.2.symm⟩
        obtain ⟨rfl, rfl, rfl⟩ := hvc
        rw [hrv] at h; rw [← hk] at h
        exact htail_mp true hcl_t.symm hne h205ok (by rw [Http1EngineLengthBody.bind_eq_ok]; exact h)
    | Length len =>
      rw [hk] at hkb; simp only [ok_eq_ok, Prod.mk.injEq] at hkb
      obtain ⟨rfl, rfl⟩ := hkb; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hne : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched := by simp [hk]
      by_cases h205 : response.status = 205#u16
      · rw [ite_eq_left h205] at h
        by_cases hlen : len = 0#u64
        · have hbne : (len != 0#u64) = false := by simp [hlen]
          simp only [hbne, Bool.false_eq_true, ↓reduceIte] at h; ok_simp h
          have h205ok : response.status = 205#u16 → ∀ l, response.kind = .Length l → l = 0#u64 := by
            intro _ l hkl; rw [hk] at hkl; cases hkl; exact hlen
          obtain ⟨early, hearly, h⟩ := h; obtain ⟨v, h⟩ := h; obtain ⟨cl, hvcl, h⟩ := h
          have hearly_eq := hearly_mp early hearly; subst hearly_eq
          have hvc : v = response.version ∧ cl = serverFinalCloses exchange facts response drain := by
            unfold serverFinalCloses; rw [hk]
            cases hexc : exchange.close with
            | true => simp [hexc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
            | false =>
              cases hc1 : (!drain && !exchange.received) with
              | true => simp [hexc, hc1] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
              | false =>
                cases hfcl : facts.connection.close with
                | true => simp [hexc, hc1, hfcl] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
                | false =>
                  cases hfc : facts.coded with
                  | false => simp [hexc, hc1, hfcl, hfc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2⟩
                  | true =>
                    simp only [hexc, hc1, hfcl, hfc, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false, Bool.true_and] at hvcl ⊢
                    ok_simp hvcl; obtain ⟨b1, hb1, hp⟩ := hvcl; simp only [Prod.mk.injEq] at hp
                    by_cases hm : response.version.minor = 0#u8
                    · split at hb1
                      · simp only [ok_eq_ok] at hb1; exact ⟨hp.1.symm, by rw [← hp.2, ← hb1, hm]; rfl⟩
                      · exfalso; clear h htail_mp htail_mpr hearly_mp hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                    · split at hb1
                      · exfalso; exact hm ‹_›
                      · simp only [ok_eq_ok] at hb1; exact ⟨hp.1.symm, by rw [← hp.2, ← hb1]; simp [hm]⟩
          obtain ⟨rfl, rfl⟩ := hvc
          rw [hrv] at h; rw [← hk] at h
          exact htail_mp _ rfl hne h205ok (by rw [Http1EngineLengthBody.bind_eq_ok]; exact h)
        · have hbne : (len != 0#u64) = true := bne_iff_ne.mpr hlen
          simp only [hbne, ↓reduceIte, ok_eq_ok] at h
          exact .resetNonZero len h205 hk hlen h.symm
      · rw [ite_eq_right h205] at h; ok_simp h
        have h205ok : response.status = 205#u16 → ∀ l, response.kind = .Length l → l = 0#u64 := by
          intro h'; exact absurd h' h205
        obtain ⟨early, hearly, h⟩ := h; obtain ⟨v, h⟩ := h; obtain ⟨k1, h⟩ := h; obtain ⟨cl, hvcl, h⟩ := h
        have hearly_eq := hearly_mp early hearly; subst hearly_eq
        have hvc : v = response.version ∧ k1 = .Length len ∧ cl = serverFinalCloses exchange facts response drain := by
          unfold serverFinalCloses; rw [hk]
          cases hexc : exchange.close with
          | true => simp [hexc] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
          | false =>
            cases hc1 : (!drain && !exchange.received) with
            | true => simp [hexc, hc1] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
            | false =>
              cases hfcl : facts.connection.close with
              | true => simp [hexc, hc1, hfcl] at hvcl ⊢; exact ⟨hvcl.1.symm, hvcl.2.1.symm, hvcl.2.2⟩
              | false =>
                simp only [hexc, hc1, hfcl, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false] at hvcl ⊢
                ok_simp hvcl; obtain ⟨b1, hb1, hvcl⟩ := hvcl; subst hb1
                simp only [Bool.false_eq_true, ↓reduceIte] at hvcl
                obtain ⟨v1, hvcl⟩ := hvcl; obtain ⟨b2, hb2, hp⟩ := hvcl; simp only [Prod.mk.injEq] at hp
                cases hfc : facts.coded with
                | false =>
                  simp only [hfc, Bool.false_eq_true, ↓reduceIte, bind_ok, ok_eq_ok, Prod.mk.injEq, Bool.false_and] at hb2 ⊢
                  exact ⟨hp.1.symm.trans hb2.1.symm, hp.2.1.symm, hp.2.2.symm.trans hb2.2.symm⟩
                | true =>
                  simp only [hfc, ↓reduceIte, Bool.true_and] at hb2 ⊢; ok_simp hb2
                  obtain ⟨b3, hb3, hp2⟩ := hb2; simp only [Prod.mk.injEq] at hp2
                  by_cases hm : response.version.minor = 0#u8
                  · split at hb3
                    · simp only [ok_eq_ok] at hb3
                      exact ⟨hp.1.symm.trans hp2.1.symm, hp.2.1.symm, by rw [← hp.2.2, ← hp2.2, ← hb3, hm]; rfl⟩
                    · exfalso; clear h htail_mp htail_mpr hearly_mp hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · split at hb3
                    · exfalso; exact hm ‹_›
                    · simp only [ok_eq_ok] at hb3
                      exact ⟨hp.1.symm.trans hp2.1.symm, hp.2.1.symm, by rw [← hp.2.2, ← hp2.2, ← hb3]; simp [hm]⟩
        obtain ⟨rfl, rfl, rfl⟩ := hvc
        rw [hrv] at h; rw [← hk] at h
        exact htail_mp _ rfl hne h205ok (by rw [Http1EngineLengthBody.bind_eq_ok]; exact h)
  · intro h
    unfold rules.Http1.server_final
    have hrv_k : ∀ k, response.kind = k →
        ({ response with version := response.version, kind := k } : rules.ResponseMessage) = response :=
      fun k hk => by subst hk; rfl
    have hearly_m : (if drain = true then ok false else if exchange.received = true then ok false else ok true) =
        ok (!drain && !exchange.received) := by
      cases drain <;> cases exchange.received <;> rfl
    cases hk : response.kind with
    | Tunnel =>
      cases h with
      | badKind _ hres => simp [hres]
      | resetNonZero _ _ hkl _ _ => rw [hk] at hkl; cases hkl
      | notAllowed hne _ _ _ | encodeNone _ hne _ _ _ _ | sent _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ _ _ =>
        exact absurd hk hne.1
    | Switched =>
      cases h with
      | badKind _ hres => simp [hres]
      | resetNonZero _ _ hkl _ _ => rw [hk] at hkl; cases hkl
      | notAllowed hne _ _ _ | encodeNone _ hne _ _ _ _ | sent _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ _ _ =>
        exact absurd hk hne.2
    | UntilClose =>
      have hne : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched := by simp [hk]
      have h205ok : response.status = 205#u16 → ∀ len, response.kind = .Length len → len = 0#u64 := by
        intro _ _ hkl; rw [hk] at hkl; cases hkl
      have hcl_t : serverFinalCloses exchange facts response drain = true := by unfold serverFinalCloses; simp [hk]
      have hgo := htail_mpr true hcl_t.symm hne h205ok h
      rw [hk] at hgo
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      by_cases h205 : response.status = 205#u16
      · rw [ite_eq_left h205]; exact hgo
      · rw [ite_eq_right h205, hearly_m]; simp only [bind_ok]
        cases hexc : exchange.close with
        | true => simp only [↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]; exact hgo
        | false =>
          cases hc1 : (!drain && !exchange.received) with
          | true => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]; exact hgo
          | false =>
            cases hfcl : facts.connection.close with
            | true => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]; exact hgo
            | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]; exact hgo
    | None | Chunked =>
      have hne : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched := by simp [hk]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      by_cases h205 : response.status = 205#u16
      · rw [ite_eq_left h205]
        have h205ok : response.status = 205#u16 → ∀ l, response.kind = .Length l → l = 0#u64 := by
          intro _ l hkl; rw [hk] at hkl; cases hkl
        rw [hearly_m]; simp only [bind_ok]
        have hcl_eval := fun cl (hc : cl = serverFinalCloses exchange facts response drain) => by
          have := htail_mpr cl hc hne h205ok h; rw [hk] at this; exact this
        cases hexc : exchange.close with
        | true =>
          simp only [↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
          exact hcl_eval true (by unfold serverFinalCloses; simp [hexc])
        | false =>
          cases hc1 : (!drain && !exchange.received) with
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
            exact hcl_eval true (by unfold serverFinalCloses; simp [hexc, hc1])
          | false =>
            cases hfcl : facts.connection.close with
            | true =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
              exact hcl_eval true (by unfold serverFinalCloses; simp [hexc, hc1, hfcl])
            | false =>
              cases hfc : facts.coded with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
                exact hcl_eval false (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc])
              | true =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hm : response.version.minor = 0#u8
                · split
                  · simp only [bind_ok, uncurry_apply_pair, hrv_k _ hk]
                    exact hcl_eval true (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc, hm])
                  · exfalso; clear hcl_eval h htail_mp htail_mpr hearly_mp hearly_m hrv_k hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                · split
                  · exfalso; clear hcl_eval h htail_mp htail_mpr hearly_mp hearly_m hrv_k hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · simp only [bind_ok, uncurry_apply_pair, hrv_k _ hk]
                    exact hcl_eval false (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc, hm])
      · have h205ok : response.status = 205#u16 → ∀ l, response.kind = .Length l → l = 0#u64 := by
          intro h'; exact absurd h' h205
        rw [ite_eq_right h205, hearly_m]; simp only [bind_ok]
        have hcl_eval := fun cl (hc : cl = serverFinalCloses exchange facts response drain) => by
          have := htail_mpr cl hc hne h205ok h; rw [hk] at this; exact this
        cases hexc : exchange.close with
        | true =>
          simp only [↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
          exact hcl_eval true (by unfold serverFinalCloses; simp [hexc])
        | false =>
          cases hc1 : (!drain && !exchange.received) with
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
            exact hcl_eval true (by unfold serverFinalCloses; simp [hexc, hc1])
          | false =>
            cases hfcl : facts.connection.close with
            | true =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
              exact hcl_eval true (by unfold serverFinalCloses; simp [hexc, hc1, hfcl])
            | false =>
              cases hfc : facts.coded with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
                exact hcl_eval false (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc])
              | true =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hm : response.version.minor = 0#u8
                · split
                  · simp only [bind_ok, uncurry_apply_pair, hrv_k _ hk]
                    exact hcl_eval true (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc, hm])
                  · exfalso; clear hcl_eval h htail_mp htail_mpr hearly_mp hearly_m hrv_k hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                · split
                  · exfalso; clear hcl_eval h htail_mp htail_mpr hearly_mp hearly_m hrv_k hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · simp only [bind_ok, uncurry_apply_pair, hrv_k _ hk]
                    exact hcl_eval false (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc, hm])
    | Length len =>
      have hne : response.kind ≠ .Tunnel ∧ response.kind ≠ .Switched := by simp [hk]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      by_cases h205 : response.status = 205#u16
      · rw [ite_eq_left h205]
        by_cases hlen : len = 0#u64
        · have hbne : (len != 0#u64) = false := by simp [hlen]
          simp only [hbne, Bool.false_eq_true, ↓reduceIte]
          have h205ok : response.status = 205#u16 → ∀ l, response.kind = .Length l → l = 0#u64 := by
            intro _ l hkl; rw [hk] at hkl; cases hkl; exact hlen
          rw [hearly_m]; simp only [bind_ok]
          have hcl_eval := fun cl (hc : cl = serverFinalCloses exchange facts response drain) => by
            have := htail_mpr cl hc hne h205ok h; rw [hk] at this; exact this
          cases hexc : exchange.close with
          | true =>
            simp only [↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
            exact hcl_eval true (by unfold serverFinalCloses; simp [hexc])
          | false =>
            cases hc1 : (!drain && !exchange.received) with
            | true =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
              exact hcl_eval true (by unfold serverFinalCloses; simp [hexc, hc1])
            | false =>
              cases hfcl : facts.connection.close with
              | true =>
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
                exact hcl_eval true (by unfold serverFinalCloses; simp [hexc, hc1, hfcl])
              | false =>
                cases hfc : facts.coded with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
                  exact hcl_eval false (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc])
                | true =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  by_cases hm : response.version.minor = 0#u8
                  · split
                    · simp only [bind_ok, uncurry_apply_pair, hrv_k _ hk]
                      exact hcl_eval true (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc, hm])
                    · exfalso; clear hcl_eval h htail_mp htail_mpr hearly_mp hearly_m hrv_k hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · split
                    · exfalso; clear hcl_eval h htail_mp htail_mpr hearly_mp hearly_m hrv_k hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                    · simp only [bind_ok, uncurry_apply_pair, hrv_k _ hk]
                      exact hcl_eval false (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc, hm])
        · have hbne : (len != 0#u64) = true := bne_iff_ne.mpr hlen
          simp only [hbne, ↓reduceIte]
          cases h with
          | resetNonZero _ _ _ _ hres => exact congrArg ok hres.symm
          | badKind hbk _ => rcases hbk with hbk | hbk <;> rw [hk] at hbk <;> cases hbk
          | notAllowed _ hok _ _ | encodeNone _ _ hok _ _ _ | sent _ _ _ _ _ _ _ _ hok _ _ _ _ _ _ _ _ =>
            exact absurd (hok h205 len hk) hlen
      · have h205ok : response.status = 205#u16 → ∀ l, response.kind = .Length l → l = 0#u64 := by
          intro h'; exact absurd h' h205
        rw [ite_eq_right h205, hearly_m]; simp only [bind_ok]
        have hcl_eval := fun cl (hc : cl = serverFinalCloses exchange facts response drain) => by
          have := htail_mpr cl hc hne h205ok h; rw [hk] at this; exact this
        cases hexc : exchange.close with
        | true =>
          simp only [↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
          exact hcl_eval true (by unfold serverFinalCloses; simp [hexc])
        | false =>
          cases hc1 : (!drain && !exchange.received) with
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
            exact hcl_eval true (by unfold serverFinalCloses; simp [hexc, hc1])
          | false =>
            cases hfcl : facts.connection.close with
            | true =>
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
              exact hcl_eval true (by unfold serverFinalCloses; simp [hexc, hc1, hfcl])
            | false =>
              cases hfc : facts.coded with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hrv_k _ hk]
                exact hcl_eval false (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc])
              | true =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hm : response.version.minor = 0#u8
                · split
                  · simp only [bind_ok, uncurry_apply_pair, hrv_k _ hk]
                    exact hcl_eval true (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc, hm])
                  · exfalso; clear hcl_eval h htail_mp htail_mpr hearly_mp hearly_m hrv_k hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                · split
                  · exfalso; clear hcl_eval h htail_mp htail_mpr hearly_mp hearly_m hrv_k hrv; simp_all [show (0#8#uscalar : U8) = 0#u8 from rfl]
                  · simp only [bind_ok, uncurry_apply_pair, hrv_k _ hk]
                    exact hcl_eval false (by unfold serverFinalCloses; simp [hk, hexc, hc1, hfcl, hfc, hm])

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
