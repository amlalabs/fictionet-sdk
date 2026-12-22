module
public import Http1Engine.Effect.Http1.Emit
import all FictionetEngineHttp1.Groups.rules_Http1_client_upgrade
@[expose] public section

/-! # Effect lemma for `rules.Http1.client_upgrade` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed Benign)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientUpgradeEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.client_upgrade`. -/
inductive ClientUpgradeRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | handOver
      (number : U64) (r : connection.Rules PENDING)
      (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hnum : connection.Rules.impl.first s.rules = ok number)
      (hsw : connection.Rules.switched s.rules = ok r)
      (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r } = ok s1)
      (hemit : rules.Http1.emit aR aM cB hH kK cC s1 (Event.Interim number 101#u16 101#u16) = ok s2)
      (hw : s2.write = .Ready)
      (hand : Handoff) (hhand_num : hand.number = number) (hhand_tun : hand.tunnel = false)
      (hho : rules.Http1.hand_over aR aM cB hH kK cC { s2 with read := .Paused } hand = ok s')
  | pending
      (number : U64) (r : connection.Rules PENDING)
      (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hnum : connection.Rules.impl.first s.rules = ok number)
      (hsw : connection.Rules.switched s.rules = ok r)
      (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r } = ok s1)
      (hemit : rules.Http1.emit aR aM cB hH kK cC s1 (Event.Interim number 101#u16 101#u16) = ok s2)
      (hw : s2.write ≠ .Ready)
      (hand : Handoff) (hhand_num : hand.number = number) (hhand_tun : hand.tunnel = false)
      (hs' : s' = { s2 with read := .Paused, pending_handoff := some hand })

/-- Exact two-way effect lemma for `rules.Http1.client_upgrade`. -/
theorem client_upgrade_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.client_upgrade aR aM cB hH kK cC s = ok s' ↔
    ClientUpgradeRun aR aM cB hH kK cC s s' := by
  constructor
  · intro h
    unfold rules.Http1.client_upgrade at h
    ok_simp h
    obtain ⟨num, hnum, h⟩ := h
    obtain ⟨r, hsw, h⟩ := h
    obtain ⟨s1, hdrop, h⟩ := h
    obtain ⟨s2, hemit, h⟩ := h
    obtain ⟨w, h⟩ := h
    obtain ⟨b, hwb, h⟩ := h
    cases hw : s2.write with
    | Ready =>
      rw [hw] at hwb; simp only [ok_eq_ok, Prod.mk.injEq] at hwb
      obtain ⟨rfl, rfl⟩ := hwb
      simp only [↓reduceIte] at h
      have hs2w : ({ s2 with read := .Paused, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) =
          { s2 with read := .Paused } := by rw [← hw]
      rw [hs2w] at h
      exact .handOver num r s1 s2 hnum hsw hdrop hemit hw _ rfl rfl h
    | Body _ | Ended =>
      rw [hw] at hwb; simp only [ok_eq_ok, Prod.mk.injEq] at hwb
      obtain ⟨rfl, rfl⟩ := hwb
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      rw [← hw] at h
      exact .pending num r s1 s2 hnum hsw hdrop hemit (by simp [hw]) _ rfl rfl h.symm
  · intro h
    unfold rules.Http1.client_upgrade
    cases h with
    | handOver num r s1 s2 hnum hsw hdrop hemit hw hand hhn hht hho =>
      have hs2w : ({ s2 with read := .Paused, write := .Ready } : Http1 B H K C HEAD LINES PENDING USER WIRE) =
          { s2 with read := .Paused } := by rw [← hw]
      cases hand with | mk hn' ht' =>
      simp only at hhn hht; subst hn' ht'
      simp [hnum, hsw, hdrop, hemit, hw, hs2w, hho]
    | pending num r s1 s2 hnum hsw hdrop hemit hw hand hhn hht hs' =>
      cases hand with | mk hn' ht' =>
      simp only at hhn hht; subst hn' ht'
      cases hw' : s2.write with
      | Ready => exact absurd hw' hw
      | Body _ | Ended =>
        simp [hnum, hsw, hdrop, hemit, hw', hs']

/-- Tail of `client_upgrade` after emitting `Interim 101`. -/
inductive ClientUpgradeTail (s2 s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | handOver (hand : Handoff)
      (hho : rules.Http1.hand_over aR aM cB hH kK cC { s2 with read := .Paused } hand = ok s')
  | pending (hand : Handoff)
      (eq : s' = { s2 with read := .Paused, pending_handoff := some hand })

/-- Postcondition of `response_head` on a valid 101 upgrade. -/
structure ClientUpgradePost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  status_101 : s.decoder.response.status = 101#u16
  r_sw : connection.Rules PENDING
  switched : connection.Rules.switched s.rules = ok r_sw
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  drop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r_sw } = ok s1
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  core12 : SameCore s1 s2
  push12 : ClientHeadPush s1 s2 none (some 101#u16)
  push12_benign : ∀ e ∈ push12.es, Benign e
  tail : ClientUpgradeTail aR aM cB hH kK cC s2 s'

theorem client_upgrade_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h101 : s.decoder.response.status = 101#u16)
    (h : rules.Http1.client_upgrade aR aM cB hH kK cC s = ok s') :
    Nonempty (ClientUpgradePost aR aM cB hH kK cC s s') := by
  have mkPush : ∀ {num : U64} {s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE},
      rules.Http1.emit aR aM cB hH kK cC s1 (Event.Interim num 101#u16 101#u16) = ok s2 →
      SameCore s1 s2 ∧ ∃ p : ClientHeadPush s1 s2 none (some 101#u16), ∀ e ∈ p.es, Benign e := by
    intro num s1 s2 hemit
    obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC s1 _ s2 hemit
    refine ⟨sc2, ?_⟩
    rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
    · exact ⟨{ es := [Event.Interim num 101#u16 101#u16], pushed := hp2,
               on_resp := fun _ _ _ hm => by simp at hm,
               on_interim := fun _ _ _ hm => by simp at hm; exact congrArg some hm.2.1.symm },
             by simp [Benign]⟩
    · exact ⟨{ es := [], pushed := hp2,
               on_resp := fun _ _ _ hm => (by cases hm),
               on_interim := fun _ _ _ hm => by cases hm }, by simp⟩
  cases (client_upgrade_iff aR aM cB hH kK cC s s').mp h with
  | handOver num r_sw s1 s2 _ hsw hdrop hemit _ hand _ _ hho =>
    obtain ⟨sc2, p12, hp12_b⟩ := mkPush hemit
    exact ⟨{ status_101 := h101, r_sw := r_sw, switched := hsw, s1 := s1, drop := hdrop,
             s2 := s2, core12 := sc2, push12 := p12, push12_benign := hp12_b,
             tail := .handOver hand hho }⟩
  | pending num r_sw s1 s2 _ hsw hdrop hemit _ hand _ _ hs' =>
    obtain ⟨sc2, p12, hp12_b⟩ := mkPush hemit
    exact ⟨{ status_101 := h101, r_sw := r_sw, switched := hsw, s1 := s1, drop := hdrop,
             s2 := s2, core12 := sc2, push12 := p12, push12_benign := hp12_b,
             tail := .pending hand hs' }⟩

end ClientUpgradeEffect

end Http1EngineRuns
