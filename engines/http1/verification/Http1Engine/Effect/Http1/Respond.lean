module
public import Http1Engine.Effect.Http1.ServerUpgrade
public import Http1Engine.Effect.Http1.ServerInterim
public import Http1Engine.Effect.Http1.ServerTunnel
public import Http1Engine.Effect.Http1.ServerFinal
import all FictionetEngineHttp1.Groups.rules_Http1_respond
@[expose] public section

/-! # Effect lemma for `rules.Http1.respond` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section RespondEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.respond`. -/
inductive RespondRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (response : rules.ResponseMessage) (room : B) (drain : Bool)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | notReady
      (hbad : s.server = false ∨ s.write ≠ .Ready)
      (hres : res = (false, s))
  | noOldest
      (hsrv : s.server = true) (hw : s.write = .Ready)
      (hold : connection.Rules.oldest s.rules = ok none)
      (hres : res = (false, s))
  | upgrade
      (hsrv : s.server = true) (hw : s.write = .Ready)
      (exchange : connection.Info) (facts : fields.Facts)
      (hold : connection.Rules.oldest s.rules = ok (some exchange))
      (hfacts : fields.facts_of hH head = ok facts)
      (h101 : response.status = 101#u16)
      (hcall : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room = ok res)
  | interim
      (hsrv : s.server = true) (hw : s.write = .Ready)
      (exchange : connection.Info) (facts : fields.Facts)
      (hold : connection.Rules.oldest s.rules = ok (some exchange))
      (hfacts : fields.facts_of hH head = ok facts)
      (hne101 : response.status ≠ 101#u16)
      (h1xx : 100 ≤ response.status.val ∧ response.status.val ≤ 199)
      (hcall : rules.Http1.server_interim aR aM cB hH kK cC s exchange facts head response room = ok res)
  | tunnel
      (hsrv : s.server = true) (hw : s.write = .Ready)
      (exchange : connection.Info) (facts : fields.Facts)
      (hold : connection.Rules.oldest s.rules = ok (some exchange))
      (hfacts : fields.facts_of hH head = ok facts)
      (hnot1xx : ¬ (100 ≤ response.status.val ∧ response.status.val ≤ 199))
      (hconn : exchange.asked = .Connect)
      (h2xx : 200 ≤ response.status.val ∧ response.status.val ≤ 299)
      (hcall : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room = ok res)
  | final
      (hsrv : s.server = true) (hw : s.write = .Ready)
      (exchange : connection.Info) (facts : fields.Facts)
      (hold : connection.Rules.oldest s.rules = ok (some exchange))
      (hfacts : fields.facts_of hH head = ok facts)
      (hnot1xx : ¬ (100 ≤ response.status.val ∧ response.status.val ≤ 199))
      (hntun : exchange.asked = .Connect → ¬ (200 ≤ response.status.val ∧ response.status.val ≤ 299))
      (hcall : rules.Http1.server_final aR aM cB hH kK cC s exchange facts head response room drain = ok res)

private theorem range_u16_eq (st lo hi : U16) :
    (if lo <= st then if st <= hi then ok true else ok false else ok false) =
    ok (decide (lo.val ≤ st.val ∧ st.val ≤ hi.val)) := by
  by_cases h1 : lo ≤ st
  · by_cases h2 : st ≤ hi
    · have hv1 : lo.val ≤ st.val := (UScalar.le_equiv _ _).mp h1
      have hv2 : st.val ≤ hi.val := (UScalar.le_equiv _ _).mp h2
      simp [h1, h2, hv1, hv2]
    · have hv2 : ¬ (st.val ≤ hi.val) := fun h => h2 ((UScalar.le_equiv _ _).mpr h)
      simp [h1, h2, hv2]
  · have hv1 : ¬ (lo.val ≤ st.val) := fun h => h1 ((UScalar.le_equiv _ _).mpr h)
    simp [h1, hv1]

/-- Exact two-way effect lemma for `rules.Http1.respond`. -/
theorem respond_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (response : rules.ResponseMessage) (room : B) (drain : Bool)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.respond aR aM cB hH kK cC s head response room drain = ok res ↔
    RespondRun aR aM cB hH kK cC s head response room drain res := by
  have hsr : ∀ w0, w0 = s.write →
      ({ s with write := w0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s :=
    fun w0 hw0 => by subst hw0; rfl
  constructor
  · intro h
    unfold rules.Http1.respond at h
    cases hw : s.write with
    | Body _ | Ended =>
      rw [hw] at h
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true, decide_true,
        Bool.or_true, ↓reduceIte, ok_eq_ok, hsr _ hw.symm] at h
      exact .notReady (Or.inr (by simp [hw])) h.symm
    | Ready =>
      rw [hw] at h
      simp only [bind_ok, uncurry_apply_pair, not_true_eq_false, decide_false, Bool.or_false,
        hsr _ hw.symm] at h
      cases hsrv : s.server with
      | false =>
        rw [hsrv] at h
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, ↓reduceIte, ok_eq_ok] at h
        exact .notReady (Or.inl hsrv) h.symm
      | true =>
        rw [hsrv] at h
        simp only [not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at h
        ok_simp h
        obtain ⟨o, hold, h⟩ := h
        cases o with
        | none => ok_simp h; exact .noOldest hsrv hw hold h.symm
        | some exchange =>
          ok_simp h; obtain ⟨facts, hfacts, h⟩ := h
          by_cases h101 : response.status = 101#u16
          · rw [ite_eq_left h101] at h
            exact .upgrade hsrv hw exchange facts hold hfacts h101 h
          · rw [ite_eq_right h101] at h
            rw [range_u16_eq] at h; simp only [bind_ok] at h
            by_cases h1xx : 100 ≤ response.status.val ∧ response.status.val ≤ 199
            · have hd : decide ((100#u16).val ≤ response.status.val ∧ response.status.val ≤ (199#u16).val) = true := by
                simpa using h1xx
              rw [hd] at h; simp only [↓reduceIte] at h
              exact .interim hsrv hw exchange facts hold hfacts h101 h1xx h
            · have hd : decide ((100#u16).val ≤ response.status.val ∧ response.status.val ≤ (199#u16).val) = false := by
                simpa using h1xx
              rw [hd] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
              rw [range_u16_eq] at h; simp only [bind_ok] at h
              cases ha : exchange.asked with
              | Connect =>
                rw [ha] at h; simp only [bind_ok, uncurry_apply_pair, Bool.true_and] at h
                have hea : ({ exchange with asked := .Connect } : connection.Info) = exchange := by rw [← ha]
                rw [hea] at h
                by_cases h2xx : 200 ≤ response.status.val ∧ response.status.val ≤ 299
                · have hd2 : decide ((200#u16).val ≤ response.status.val ∧ response.status.val ≤ (299#u16).val) = true := by
                    simpa using h2xx
                  rw [hd2] at h; simp only [↓reduceIte] at h
                  exact .tunnel hsrv hw exchange facts hold hfacts h1xx ha h2xx h
                · have hd2 : decide ((200#u16).val ≤ response.status.val ∧ response.status.val ≤ (299#u16).val) = false := by
                    simpa using h2xx
                  rw [hd2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                  exact .final hsrv hw exchange facts hold hfacts h1xx (fun _ => h2xx) h
              | Head =>
                rw [ha] at h; simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
                have hea : ({ exchange with asked := .Head } : connection.Info) = exchange := by rw [← ha]
                rw [hea] at h
                exact .final hsrv hw exchange facts hold hfacts h1xx (fun hc => by rw [ha] at hc; cases hc) h
              | Other =>
                rw [ha] at h; simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
                have hea : ({ exchange with asked := .Other } : connection.Info) = exchange := by rw [← ha]
                rw [hea] at h
                exact .final hsrv hw exchange facts hold hfacts h1xx (fun hc => by rw [ha] at hc; cases hc) h
  · intro h
    have hsr_srv : ∀ b w0, s.server = b → s.write = w0 →
        ({ s with server := b, write := w0 } : Http1 B H K C HEAD LINES PENDING USER WIRE) = s :=
      fun b w0 hb hw0 => by subst hb; subst hw0; rfl
    unfold rules.Http1.respond
    cases h with
    | notReady hbad hres =>
      cases hw : s.write with
      | Body _ | Ended =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_false_eq_true, decide_true,
          Bool.or_true, ↓reduceIte, hsr _ hw.symm, hres]
      | Ready =>
        have hsrv : s.server = false := hbad.resolve_right (by simp [hw])
        simp only [bind_ok, uncurry_apply_pair, hsrv, Bool.false_eq_true, not_false_eq_true, decide_true,
          Bool.true_or, ↓reduceIte, hsr_srv _ _ hsrv hw, hres]
    | noOldest hsrv hw hold hres =>
      rw [hw]
      simp only [bind_ok, uncurry_apply_pair, hsrv, not_true_eq_false, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hsr_srv _ _ hsrv hw]
      rw [hold]; simp [hres]
    | upgrade hsrv hw exchange facts hold hfacts h101 hcall =>
      rw [hw]
      simp only [bind_ok, uncurry_apply_pair, hsrv, not_true_eq_false, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hsr_srv _ _ hsrv hw]
      rw [hold]; simp only [bind_ok]; rw [hfacts]; simp only [bind_ok, ite_eq_left h101]
      exact hcall
    | interim hsrv hw exchange facts hold hfacts hne101 h1xx hcall =>
      rw [hw]
      simp only [bind_ok, uncurry_apply_pair, hsrv, not_true_eq_false, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hsr_srv _ _ hsrv hw]
      rw [hold]; simp only [bind_ok]; rw [hfacts]; simp only [bind_ok, ite_eq_right hne101, range_u16_eq]
      have hd : decide ((100#u16).val ≤ response.status.val ∧ response.status.val ≤ (199#u16).val) = true := by
        simpa using h1xx
      simp only [hd, ↓reduceIte]; exact hcall
    | tunnel hsrv hw exchange facts hold hfacts hnot1xx hconn h2xx hcall =>
      have hne101 : response.status ≠ 101#u16 := fun h => hnot1xx (by rw [h]; decide)
      rw [hw]
      simp only [bind_ok, uncurry_apply_pair, hsrv, not_true_eq_false, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hsr_srv _ _ hsrv hw]
      rw [hold]; simp only [bind_ok]; rw [hfacts]; simp only [bind_ok, ite_eq_right hne101, range_u16_eq]
      have hd1 : decide ((100#u16).val ≤ response.status.val ∧ response.status.val ≤ (199#u16).val) = false := by
        simpa using hnot1xx
      have hd2 : decide ((200#u16).val ≤ response.status.val ∧ response.status.val ≤ (299#u16).val) = true := by
        simpa using h2xx
      simp only [hd1, bind_ok, Bool.false_eq_true, ↓reduceIte, hd2, hconn,
        uncurry_apply_pair, Bool.and_self]
      exact hcall
    | final hsrv hw exchange facts hold hfacts hnot1xx hntun hcall =>
      have hne101 : response.status ≠ 101#u16 := fun h => hnot1xx (by rw [h]; decide)
      rw [hw]
      simp only [bind_ok, uncurry_apply_pair, hsrv, not_true_eq_false, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, hsr_srv _ _ hsrv hw]
      rw [hold]; simp only [bind_ok]; rw [hfacts]; simp only [bind_ok, ite_eq_right hne101, range_u16_eq]
      have hd1 : decide ((100#u16).val ≤ response.status.val ∧ response.status.val ≤ (199#u16).val) = false := by
        simpa using hnot1xx
      simp only [hd1, Bool.false_eq_true, ↓reduceIte]
      cases ha : exchange.asked with
      | Connect =>
        have hd2 : decide ((200#u16).val ≤ response.status.val ∧ response.status.val ≤ (299#u16).val) = false := by
          simpa using hntun ha
        have hea : ({ exchange with asked := .Connect } : connection.Info) = exchange := by rw [← ha]
        simp only [hd2, bind_ok, uncurry_apply_pair, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hea]
        exact hcall
      | Head =>
        have hea : ({ exchange with asked := .Head } : connection.Info) = exchange := by rw [← ha]
        simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hea]
        exact hcall
      | Other =>
        have hea : ({ exchange with asked := .Other } : connection.Info) = exchange := by rw [← ha]
        simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hea]
        exact hcall

/-- Outcome of `rules.Http1.respond` on a server state. -/
inductive RespondOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (done : Bool) : Prop where
  | refused (hd : done = false) (sc : SameCore s s') (hu : s'.user = s.user)
  | upgrade (hd : done = true) (hw : s.write = .Ready) (exchange : connection.Info)
      (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : connection.Rules PENDING)
      (h : RespondUpgradeData aR aM cB hH kK cC s s' response s1 s2 s3 r)
  | interim (hd : done = true) (hw : s.write = .Ready) (exchange : connection.Info)
      (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (closes : Bool) (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (h : RespondInterimData aR aM cB hH kK cC s s' response exchange closes s1 s2 s3 s4 r)
  | tunnel (hd : done = true) (hw : s.write = .Ready) (exchange : connection.Info)
      (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE) (r : connection.Rules PENDING)
      (h : RespondTunnelData aR aM cB hH kK cC s s' response exchange s1 s2 s3 r)
  | final (hd : done = true) (hw : s.write = .Ready) (exchange : connection.Info)
      (ho : connection.Rules.oldest s.rules = ok (some exchange))
      (cl : Bool) (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (h : RespondFinalData aR aM cB hH kK cC s s' response exchange cl s1 s2 s3 r)

/-- Client `respond` is a no-op returning `false`. -/
theorem respond_client_noop (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hcl : s.server = false) (head : H) (resp : rules.ResponseMessage) (room : B)
    (drain done : Bool)
    (h : rules.Http1.respond aR aM cB hH kK cC s head resp room drain = ok (done, s')) :
    done = false ∧ s' = s := by
  cases (respond_iff aR aM cB hH kK cC s head resp room drain (done, s')).mp h with
  | notReady _ hres =>
    simp only [Prod.mk.injEq] at hres; exact ⟨hres.1, hres.2⟩
  | noOldest hsrv _ _ _ => rw [hcl] at hsrv; cases hsrv
  | upgrade hsrv _ _ _ _ _ _ _ => rw [hcl] at hsrv; cases hsrv
  | interim hsrv _ _ _ _ _ _ _ _ => rw [hcl] at hsrv; cases hsrv
  | tunnel hsrv _ _ _ _ _ _ _ _ _ => rw [hcl] at hsrv; cases hsrv
  | final hsrv _ _ _ _ _ _ _ _ => rw [hcl] at hsrv; cases hsrv

theorem respond_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (head : H) (response : rules.ResponseMessage)
    (room : B) (drain done : Bool)
    (h : rules.Http1.respond aR aM cB hH kK cC s head response room drain = ok (done, s')) :
    RespondOutcome aR aM cB hH kK cC s s' response done := by
  cases (respond_iff aR aM cB hH kK cC s head response room drain (done, s')).mp h with
  | notReady _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | noOldest _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | upgrade _ hw exchange facts hold _ h101 hcall =>
    cases server_upgrade_effect aR aM cB hH kK cC s s' facts head response room h101 done hcall with
    | refused hd sc hu => exact .refused hd sc hu
    | upgraded hd s1 s2 s3 r hdata => exact .upgrade hd hw exchange hold s1 s2 s3 r hdata
  | interim _ hw exchange facts hold _ hne101 h1xx hcall =>
    have hne101v : response.status.val ≠ 101 := fun e =>
      hne101 (UScalar.eq_of_val_eq (by simpa using e))
    cases server_interim_effect aR aM cB hH kK cC s s' exchange facts head response room h1xx hne101v done hcall with
    | refused hd sc hu => exact .refused hd sc hu
    | sent hd closes s1 s2 s3 s4 r hdata => exact .interim hd hw exchange hold closes s1 s2 s3 s4 r hdata
  | tunnel _ hw exchange _ hold _ _ hconn h2xx hcall =>
    cases server_tunnel_effect aR aM cB hH kK cC s s' exchange head response room hconn h2xx done hcall with
    | refused hd sc hu => exact .refused hd sc hu
    | tunneled hd s1 s2 s3 r hdata => exact .tunnel hd hw exchange hold s1 s2 s3 r hdata
  | final _ hw exchange facts hold _ hnot1xx hntun hcall =>
    cases server_final_effect aR aM cB hH kK cC s s' exchange facts head response room drain hnot1xx hntun done hcall with
    | refused hd sc hu => exact .refused hd sc hu
    | sent hd cl s1 s2 s3 r hdata => exact .final hd hw exchange hold cl s1 s2 s3 r hdata

end RespondEffect

end Http1EngineRuns
