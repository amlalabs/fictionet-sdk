module
public import Http1Engine.Effect.Proto.DecoderHead
public import Http1Engine.Effect.Http1.ClientUpgrade
public import Http1Engine.Effect.Http1.ClientInvalidUpgrade
public import Http1Engine.Effect.Http1.ClientInterim
public import Http1Engine.Effect.Http1.ClientTunnel
public import Http1Engine.Effect.Http1.ClientFinal
import all FictionetEngineHttp1.Groups.rules_Http1_response_head
@[expose] public section

/-! # Effect lemma for `rules.Http1.response_head` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed Benign)

namespace Http1EngineRuns

set_option autoImplicit false

section ResponseHeadEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.response_head`. -/
inductive ResponseHeadRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | idle
      (hold : connection.Rules.oldest s.rules = ok none)
      (hs' : s' = s)
  | upgrade
      (info : connection.Info) (modern sel : Bool)
      (hold : connection.Rules.oldest s.rules = ok (some info))
      (hmod : fictionet_proto_http1.http1.start.Version.at_least_11 s.decoder.response.version = ok modern)
      (h101 : s.decoder.response.status = 101#u16)
      (hsel : rules.Http1.selects_offered aR aM cB hH kK cC s = ok sel)
      (hok : (((info.upgrade && s.decoder.response.connection_upgrade) && s.decoder.response.upgrade) && sel) = true)
      (hcall : rules.Http1.client_upgrade aR aM cB hH kK cC s = ok s')
  | invalidUpgrade
      (info : connection.Info) (modern sel : Bool)
      (hold : connection.Rules.oldest s.rules = ok (some info))
      (hmod : fictionet_proto_http1.http1.start.Version.at_least_11 s.decoder.response.version = ok modern)
      (h101 : s.decoder.response.status = 101#u16)
      (hsel : rules.Http1.selects_offered aR aM cB hH kK cC s = ok sel)
      (hbad : (((info.upgrade && s.decoder.response.connection_upgrade) && s.decoder.response.upgrade) && sel) = false)
      (hcall : rules.Http1.client_invalid_upgrade aR aM cB hH kK cC s = ok s')
  | interim
      (info : connection.Info) (modern : Bool)
      (hold : connection.Rules.oldest s.rules = ok (some info))
      (hmod : fictionet_proto_http1.http1.start.Version.at_least_11 s.decoder.response.version = ok modern)
      (hne101 : s.decoder.response.status ≠ 101#u16)
      (h1xx : 100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199)
      (hcall : rules.Http1.client_interim aR aM cB hH kK cC s s.decoder.response.status
        modern s.decoder.response.connection_close
        (s.decoder.response.transfer_encoding && decide (s.decoder.response.version.minor = 0#u8))
        s.decoder.response.after = ok s')
  | tunnel
      (info : connection.Info) (modern : Bool)
      (hold : connection.Rules.oldest s.rules = ok (some info))
      (hmod : fictionet_proto_http1.http1.start.Version.at_least_11 s.decoder.response.version = ok modern)
      (hne101 : s.decoder.response.status ≠ 101#u16)
      (hnot1xx : ¬ (100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199))
      (htun : s.decoder.response.kind = .Tunnel)
      (hcall : rules.Http1.client_tunnel aR aM cB hH kK cC s s.decoder.response.status = ok s')
  | final
      (info : connection.Info) (modern : Bool)
      (hold : connection.Rules.oldest s.rules = ok (some info))
      (hmod : fictionet_proto_http1.http1.start.Version.at_least_11 s.decoder.response.version = ok modern)
      (hne101 : s.decoder.response.status ≠ 101#u16)
      (hnot1xx : ¬ (100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199))
      (hntun : s.decoder.response.kind ≠ .Tunnel)
      (hcall : rules.Http1.client_final aR aM cB hH kK cC s info s.decoder.response.status
        s.decoder.response.kind modern
        (((afterIsClose s.decoder.response.after) ||
          s.decoder.response.connection_close) ||
          (s.decoder.response.transfer_encoding && decide (s.decoder.response.version.minor = 0#u8)))
        s.decoder.response.connection_close = ok s')

private theorem range_1xx_eq (st : U16) :
    (if 100#u16 <= st then if st <= 199#u16 then ok true else ok false else ok false) =
    ok (decide (100 ≤ st.val ∧ st.val ≤ 199)) := by
  by_cases h1 : 100#u16 ≤ st
  · by_cases h2 : st ≤ 199#u16
    · have hv1 : 100 ≤ st.val := (UScalar.le_equiv _ _).mp h1
      have hv2 : st.val ≤ 199 := (UScalar.le_equiv _ _).mp h2
      simp [h1, h2, hv1, hv2]
    · have hv2 : ¬ (st.val ≤ 199) := fun h => h2 ((UScalar.le_equiv _ _).mpr h)
      simp [h1, h2, hv2]
  · have hv1 : ¬ (100 ≤ st.val) := fun h => h1 ((UScalar.le_equiv _ _).mpr h)
    simp [h1, hv1]

/-- Exact two-way effect lemma for `rules.Http1.response_head`. -/
theorem response_head_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.response_head aR aM cB hH kK cC s = ok s' ↔
    ResponseHeadRun aR aM cB hH kK cC s s' := by
  have hfaulty_eq : (if s.decoder.response.transfer_encoding = true then
      ok (decide (s.decoder.response.version.minor = 0#u8)) else ok false) =
      ok (s.decoder.response.transfer_encoding && decide (s.decoder.response.version.minor = 0#u8)) := by
    cases s.decoder.response.transfer_encoding <;> rfl
  constructor
  · intro h
    unfold rules.Http1.response_head at h
    rw [decoder_response_head_eq, bind_ok] at h; ok_simp h
    obtain ⟨o, hold, h⟩ := h
    cases o with
    | none => ok_simp h; exact .idle hold h.symm
    | some info =>
      dsimp only at h; ok_simp h
      obtain ⟨modern, hmod, h⟩ := h
      obtain ⟨faulty, hfaulty, h⟩ := h
      rw [hfaulty_eq, ok_eq_ok] at hfaulty; subst hfaulty
      by_cases h101 : s.decoder.response.status = 101#u16
      · rw [ite_eq_left h101] at h; ok_simp h
        obtain ⟨sel, hsel, h⟩ := h
        cases hok : (((info.upgrade && s.decoder.response.connection_upgrade) && s.decoder.response.upgrade) && sel) with
        | true =>
          rw [hok] at h; simp only [↓reduceIte] at h
          exact .upgrade info modern sel hold hmod h101 hsel hok h
        | false =>
          rw [hok] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact .invalidUpgrade info modern sel hold hmod h101 hsel hok h
      · rw [ite_eq_right h101, range_1xx_eq, bind_ok] at h
        by_cases h1xx : 100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199
        · simp only [h1xx, and_self, decide_true, ↓reduceIte] at h
          exact .interim info modern hold hmod h101 h1xx h
        · simp only [h1xx, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          cases hk : s.decoder.response.kind with
          | Tunnel =>
            rw [hk] at h; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at h
            exact .tunnel info modern hold hmod h101 h1xx hk h
          | None | Switched | Chunked | UntilClose | Length _ =>
            rw [hk] at h
            simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
            cases ha : s.decoder.response.after <;> (
              rw [ha] at h; simp only [bind_ok] at h
              exact .final info modern hold hmod h101 h1xx (by simp [hk])
                (by rw [hk, ha]; exact h))
  · intro h
    unfold rules.Http1.response_head
    rw [decoder_response_head_eq, bind_ok]
    cases h with
    | idle hold hs' => rw [hold]; simp [hs']
    | upgrade info modern sel hold hmod h101 hsel hok hcall =>
      rw [hold]; simp only [bind_ok]; rw [hmod]; simp only [bind_ok]
      rw [hfaulty_eq]; simp only [bind_ok]; rw [ite_eq_left h101]
      rw [hsel]; simp only [bind_ok, hok, ↓reduceIte]; exact hcall
    | invalidUpgrade info modern sel hold hmod h101 hsel hbad hcall =>
      rw [hold]; simp only [bind_ok]; rw [hmod]; simp only [bind_ok]
      rw [hfaulty_eq]; simp only [bind_ok]; rw [ite_eq_left h101]
      rw [hsel]; simp only [bind_ok, hbad, Bool.false_eq_true, ↓reduceIte]; exact hcall
    | interim info modern hold hmod hne101 h1xx hcall =>
      rw [hold]; simp only [bind_ok]; rw [hmod]; simp only [bind_ok]
      rw [hfaulty_eq]; simp only [bind_ok]; rw [ite_eq_right hne101, range_1xx_eq]
      simp only [bind_ok, h1xx, and_self, decide_true, ↓reduceIte]; exact hcall
    | tunnel info modern hold hmod hne101 hnot1xx htun hcall =>
      rw [hold]; simp only [bind_ok]; rw [hmod]; simp only [bind_ok]
      rw [hfaulty_eq]; simp only [bind_ok]; rw [ite_eq_right hne101, range_1xx_eq]
      simp only [bind_ok, hnot1xx, decide_false, Bool.false_eq_true, ↓reduceIte, htun,
        uncurry_apply_pair]; exact hcall
    | final info modern hold hmod hne101 hnot1xx hntun hcall =>
      rw [hold]; simp only [bind_ok]; rw [hmod]; simp only [bind_ok]
      rw [hfaulty_eq]; simp only [bind_ok]; rw [ite_eq_right hne101, range_1xx_eq]
      simp only [bind_ok, hnot1xx, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases hk : s.decoder.response.kind with
      | Tunnel => exact absurd hk hntun
      | None | Switched | Chunked | UntilClose | Length _ =>
        simp only [hk] at hcall
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        cases ha : s.decoder.response.after <;> (
          simp only [ha, afterIsClose] at hcall
          simp only [bind_ok]; exact hcall)

/-- Top-level outcome of `rules.Http1.response_head` when `oldest = some info`. -/
inductive ClientResponseHeadOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (info : connection.Info) : Prop where
  | upgrade (h : ClientUpgradePost aR aM cB hH kK cC s s')
  | invalidUpgrade (status_101 : s.decoder.response.status = 101#u16)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (core : SameCore s s1)
      (hclose : rules.Http1.close aR aM cB hH kK cC s1 = ok s')
      (user_push : ∃ es, Pushed s.user s1.user es ∧ ∀ e ∈ es, NoRespEvt e ∧ Benign e)
  | interim (h : ClientInterimPost aR aM cB hH kK cC s s')
  | tunnel (h : ClientTunnelPost aR aM cB hH kK cC s s')
  | final (h : ClientFinalPost aR aM cB hH kK cC s s' info)

/-- General outcome of `rules.Http1.response_head` (including `oldest = none`). -/
inductive ResponseHeadGeneralOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | idle (hold : connection.Rules.oldest s.rules = ok none) (eq : s' = s)
  | handled (info : connection.Info) (hold : connection.Rules.oldest s.rules = ok (some info))
      (out : ClientResponseHeadOutcome aR aM cB hH kK cC s s' info)

theorem client_response_head_general (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.response_head aR aM cB hH kK cC s = ok s') :
    ResponseHeadGeneralOutcome aR aM cB hH kK cC s s' := by
  have hfaulty : (s.decoder.response.transfer_encoding && decide (s.decoder.response.version.minor = 0#u8)) = true ↔
      (s.decoder.response.transfer_encoding = true ∧ s.decoder.response.version.minor.val = 0) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by simp [h2]⟩, fun ⟨h1, h2⟩ => ⟨h1, UScalar.eq_of_val_eq h2⟩⟩
  cases (response_head_iff aR aM cB hH kK cC s s').mp h with
  | idle hold hs' => exact .idle hold hs'
  | upgrade info _ _ hold _ h101 _ _ hcall =>
    obtain ⟨hp⟩ := client_upgrade_effect aR aM cB hH kK cC s s' h101 hcall
    exact .handled info hold (.upgrade hp)
  | invalidUpgrade info _ _ hold _ h101 _ _ hcall =>
    obtain ⟨s1, sc1, hcl, hpush⟩ := client_invalid_upgrade_effect aR aM cB hH kK cC s s' hcall
    exact .handled info hold (.invalidUpgrade h101 s1 sc1 hcl hpush)
  | interim info modern hold _ hne101 h1xx hcall =>
    obtain ⟨hp⟩ := client_interim_effect aR aM cB hH kK cC s s' modern _ hne101 h1xx hfaulty hcall
    exact .handled info hold (.interim hp)
  | tunnel info _ hold _ hne101 hnot1xx htun hcall =>
    obtain ⟨hp⟩ := client_tunnel_effect aR aM cB hH kK cC s s' hne101 hnot1xx htun hcall
    exact .handled info hold (.tunnel hp)
  | final info modern hold _ hne101 hnot1xx hntun hcall =>
    have haf : (match s.decoder.response.after with | .Close => true | _ => false) = true ↔
        s.decoder.response.after = .Close := by cases s.decoder.response.after <;> simp
    obtain ⟨hp⟩ := client_final_effect aR aM cB hH kK cC s s' info modern _ _ hne101 hnot1xx hntun
      hfaulty haf hcall
    exact .handled info hold (.final hp)

theorem client_response_head_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (info : connection.Info) (hold : connection.Rules.oldest s.rules = ok (some info))
    (h : rules.Http1.response_head aR aM cB hH kK cC s = ok s') :
    ClientResponseHeadOutcome aR aM cB hH kK cC s s' info := by
  cases client_response_head_general aR aM cB hH kK cC s s' h with
  | idle h0 _ => rw [hold] at h0; cases Result.ok_injective h0
  | handled info' h0 out =>
    rw [hold] at h0
    have heq := Option.some.inj (Result.ok_injective h0)
    subst heq; exact out

end ResponseHeadEffect

end Http1EngineRuns
