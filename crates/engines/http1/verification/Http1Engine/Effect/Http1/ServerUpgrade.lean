module
public import Http1Engine.Effect.Http1.EncodeResponse
import all FictionetEngineHttp1.Groups.rules_Http1_server_upgrade
@[expose] public section

/-! # Effect lemma for `rules.Http1.server_upgrade` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerUpgradeEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.server_upgrade`. -/
inductive ServerUpgradeRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (facts : fields.Facts) (head : H) (response : rules.ResponseMessage) (room : B)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | badPrecond
      (hbad : (!(facts.connection.upgrade && facts.protocols) ||
        !(match response.kind with | .Switched => true | _ => false)) = true)
      (hres : res = (false, s))
  | notSelected
      (hup : facts.connection.upgrade = true)
      (hpro : facts.protocols = true)
      (hkind : response.kind = .Switched)
      (hsel : rules.Http1.response_selects_offered aR aM cB hH kK cC s head = ok false)
      (hres : res = (false, s))
  | notAllowed
      (hup : facts.connection.upgrade = true)
      (hpro : facts.protocols = true)
      (hkind : response.kind = .Switched)
      (hsel : rules.Http1.response_selects_offered aR aM cB hH kK cC s head = ok true)
      (hall : connection.Rules.upgrade_allowed s.rules = ok false)
      (hres : res = (false, s))
  | encodeNone
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hup : facts.connection.upgrade = true)
      (hpro : facts.protocols = true)
      (hkind : response.kind = .Switched)
      (hsel : rules.Http1.response_selects_offered aR aM cB hH kK cC s head = ok true)
      (hall : connection.Rules.upgrade_allowed s.rules = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head
        { response with kind := .Switched } room false = ok (none, s1))
      (hres : res = (false, s1))
  | sent
      (bytes : fictionet_core.byte_stream.octets.Octets B)
      (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (number : U64) (r : connection.Rules PENDING)
      (hup : facts.connection.upgrade = true)
      (hpro : facts.protocols = true)
      (hkind : response.kind = .Switched)
      (hsel : rules.Http1.response_selects_offered aR aM cB hH kK cC s head = ok true)
      (hall : connection.Rules.upgrade_allowed s.rules = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head
        { response with kind := .Switched } room false = ok (some bytes, s1))
      (hnum : connection.Rules.impl.first s1.rules = ok number)
      (hsw : connection.Rules.switched s1.rules = ok r)
      (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC { s1 with rules := r } = ok s2)
      (hsend : rules.Http1.send aR aM cB hH kK cC s2 (Wire.Octets bytes false) = ok s3)
      (hand : Handoff) (hhand_num : hand.number = number) (hhand_tun : hand.tunnel = false)
      (hho : rules.Http1.hand_over aR aM cB hH kK cC s3 hand = ok s4)
      (hres : res = (true, s4))

/-- Exact two-way effect lemma for `rules.Http1.server_upgrade`. -/
theorem server_upgrade_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (facts : fields.Facts) (head : H) (response : rules.ResponseMessage) (room : B)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room = ok res ↔
    ServerUpgradeRun aR aM cB hH kK cC s facts head response room res := by
  constructor
  · intro h
    unfold rules.Http1.server_upgrade at h
    ok_simp h
    obtain ⟨bk, h⟩ := h
    obtain ⟨b, hbk, h⟩ := h
    cases hk : response.kind with
    | None | Tunnel | Chunked | UntilClose | Length _ =>
      rw [hk] at hbk; simp only [ok_eq_ok, Prod.mk.injEq] at hbk
      obtain ⟨rfl, rfl⟩ := hbk
      simp at h
      exact .badPrecond (by simp [hk]) h.symm
    | Switched =>
      rw [hk] at hbk; simp only [ok_eq_ok, Prod.mk.injEq] at hbk
      obtain ⟨rfl, rfl⟩ := hbk
      cases hup : facts.connection.upgrade <;> cases hpro : facts.protocols
      · simp [hup, hpro] at h
        exact .badPrecond (by simp [hk, hup, hpro]) h.symm
      · simp [hup, hpro] at h
        exact .badPrecond (by simp [hk, hup, hpro]) h.symm
      · simp [hup, hpro] at h
        exact .badPrecond (by simp [hk, hup, hpro]) h.symm
      · simp only [hup, hpro, Bool.and_self, not_true_eq_false, decide_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte] at h
        ok_simp h
        obtain ⟨b1, hsel, h⟩ := h
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
          exact .notSelected hup hpro hk hsel h.symm
        | true =>
          simp only [↓reduceIte] at h; ok_simp h
          obtain ⟨b2, hall, h⟩ := h
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
            exact .notAllowed hup hpro hk hsel hall h.symm
          | true =>
            simp only [↓reduceIte] at h; ok_simp h
            obtain ⟨o, h⟩ := h
            obtain ⟨s1, henc, h⟩ := h
            cases o with
            | none =>
              ok_simp h
              exact .encodeNone s1 hup hpro hk hsel hall henc h.symm
            | some bytes =>
              ok_simp h
              obtain ⟨num, hnum, h⟩ := h
              obtain ⟨r, hsw, h⟩ := h
              obtain ⟨s2, hdrop, h⟩ := h
              obtain ⟨s3, hsend, h⟩ := h
              obtain ⟨s4, hho, h⟩ := h
              exact .sent bytes s1 s2 s3 s4 num r hup hpro hk hsel hall henc hnum hsw hdrop hsend _ rfl rfl hho h.symm
  · intro h
    unfold rules.Http1.server_upgrade
    cases h with
    | badPrecond hbad hres =>
      cases hk : response.kind <;> cases hup : facts.connection.upgrade <;> cases hpro : facts.protocols <;>
        simp [hk, hup, hpro] at hbad ⊢ <;> simp [hres]
    | notSelected hup hpro hkind hsel hres =>
      simp [hkind, hup, hpro, hsel, hres]
    | notAllowed hup hpro hkind hsel hall hres =>
      simp [hkind, hup, hpro, hsel, hall, hres]
    | encodeNone s1 hup hpro hkind hsel hall henc hres =>
      simp [hkind, hup, hpro, hsel, hall, henc, hres]
    | sent bytes s1 s2 s3 s4 num r hup hpro hkind hsel hall henc hnum hsw hdrop hsend hand hhn hht hho hres =>
      cases hand with | mk hn' ht' =>
      simp only at hhn hht; subst hn' ht'
      simp [hkind, hup, hpro, hsel, hall, henc, hnum, hsw, hdrop, hsend, hho, hres]

/-- Upgrade commit data from `server_upgrade`. -/
structure RespondUpgradeData (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r : connection.Rules PENDING) : Prop where
  status_101 : response.status = 101#u16
  upgrade_allowed : connection.Rules.upgrade_allowed s.rules = ok true
  core1 : SameCore s s1
  user1 : s1.user = s.user
  switched : connection.Rules.switched s1.rules = ok r
  drop : rules.Http1.drop_oldest aR aM cB hH kK cC { s1 with rules := r } = ok s2
  send : ∃ bytes, rules.Http1.send aR aM cB hH kK cC s2 (Wire.Octets bytes false) = ok s3
  hand_over : ∃ hand, rules.Http1.hand_over aR aM cB hH kK cC s3 hand = ok s'

/-- Summary outcome of `rules.Http1.server_upgrade`. -/
inductive ServerUpgradeOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (done : Bool) : Prop where
  | refused (hd : done = false) (sc : SameCore s s') (hu : s'.user = s.user)
  | upgraded (hd : done = true) (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (h : RespondUpgradeData aR aM cB hH kK cC s s' response s1 s2 s3 r)

theorem server_upgrade_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (facts : fields.Facts) (head : H) (response : rules.ResponseMessage) (room : B)
    (h101 : response.status = 101#u16) (done : Bool)
    (h : rules.Http1.server_upgrade aR aM cB hH kK cC s facts head response room = ok (done, s')) :
    ServerUpgradeOutcome aR aM cB hH kK cC s s' response done := by
  cases (server_upgrade_iff aR aM cB hH kK cC s facts head response room (done, s')).mp h with
  | badPrecond _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | notSelected _ _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | notAllowed _ _ _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | encodeNone s1 _ _ _ _ _ henc hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head _ room false (none, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl sc1 hu1
  | sent bytes s1 s2 s3 s4 _ r _ _ _ _ hall henc _ hsw hdrop hsend hand _ _ hho hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head _ room false (some bytes, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .upgraded rfl s1 s2 s3 r {
      status_101 := h101, upgrade_allowed := hall, core1 := sc1, user1 := hu1
      switched := hsw, drop := hdrop, send := ⟨bytes, hsend⟩, hand_over := ⟨hand, hho⟩
    }

end ServerUpgradeEffect

end Http1EngineRuns
