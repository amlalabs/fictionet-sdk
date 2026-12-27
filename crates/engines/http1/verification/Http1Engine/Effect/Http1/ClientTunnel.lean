module
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Rules.First
import all FictionetEngineHttp1.Groups.rules_Http1_client_tunnel
@[expose] public section

/-! # Effect lemma for `rules.Http1.client_tunnel` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientTunnelEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact witness structure for `rules.Http1.client_tunnel`. -/
structure ClientTunnelRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (status : U16) where
  num : U64
  r : connection.Rules PENDING
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hnum : connection.Rules.impl.first s.rules = ok num
  hsw : connection.Rules.switched s.rules = ok r
  hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r } = ok s1
  hemit : rules.Http1.emit aR aM cB hH kK cC { s1 with read := .Paused }
    (Event.ResponseHead num status status) = ok s2
  hand : Handoff
  hhand_num : hand.number = num
  hhand_tun : hand.tunnel = true
  hho : rules.Http1.hand_over aR aM cB hH kK cC s2 hand = ok s'

/-- Exact two-way effect lemma for `rules.Http1.client_tunnel`. -/
theorem client_tunnel_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (status : U16) :
    rules.Http1.client_tunnel aR aM cB hH kK cC s status = ok s' ↔
    Nonempty (ClientTunnelRun aR aM cB hH kK cC s s' status) := by
  constructor
  · intro h
    unfold rules.Http1.client_tunnel at h
    ok_simp h
    obtain ⟨num, hnum, h⟩ := h
    obtain ⟨r, hsw, h⟩ := h
    obtain ⟨s1, hdrop, h⟩ := h
    obtain ⟨s2, hemit, hho⟩ := h
    exact ⟨{ num := num, r := r, s1 := s1, s2 := s2, hnum := hnum, hsw := hsw,
             hdrop := hdrop, hemit := hemit, hand := _, hhand_num := rfl, hhand_tun := rfl, hho := hho }⟩
  · intro ⟨t⟩
    cases t with | mk num r s1 s2 hnum hsw hdrop hemit hand hhn hht hho =>
    unfold rules.Http1.client_tunnel
    rw [hnum]; simp only [bind_ok]; rw [hsw]; simp only [bind_ok]
    rw [hdrop]; simp only [bind_ok]; rw [hemit]; simp only [bind_ok]
    cases hand with | mk hn' ht' =>
    simp only at hhn hht; subst hn' ht'; exact hho

/-- Postcondition of `response_head` on a CONNECT tunnel response. -/
structure ClientTunnelPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  status_ne_101 : s.decoder.response.status ≠ 101#u16
  not_1xx : ¬ (100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199)
  kind_tunnel : s.decoder.response.kind = .Tunnel
  r_sw : connection.Rules PENDING
  switched : connection.Rules.switched s.rules = ok r_sw
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  drop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r_sw } = ok s1
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  core12 : SameCore { s1 with read := .Paused } s2
  push12 : ClientHeadPush s1 s2 (some s.decoder.response.status) none
  push12_exact : push12.es = [] ∨
    push12.es = [Event.ResponseHead s.rules.first s.decoder.response.status s.decoder.response.status]
  hand : Handoff
  hand_over : rules.Http1.hand_over aR aM cB hH kK cC s2 hand = ok s'

theorem client_tunnel_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hne101 : s.decoder.response.status ≠ 101#u16)
    (hnot1xx : ¬ (100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199))
    (htun : s.decoder.response.kind = .Tunnel)
    (h : rules.Http1.client_tunnel aR aM cB hH kK cC s s.decoder.response.status = ok s') :
    Nonempty (ClientTunnelPost aR aM cB hH kK cC s s') := by
  obtain ⟨t⟩ := (client_tunnel_iff aR aM cB hH kK cC s s' s.decoder.response.status).mp h
  cases t with | mk num r s1 s2 hnum hsw hdrop hemit hand hhn hht hho =>
  have hnum_eq : num = s.rules.first := by
    rw [Http1EngineRules.rules_first_eq, ok_eq_ok] at hnum; exact hnum.symm
  subst hnum_eq
  obtain ⟨sc2, hp2⟩ := emit_core aR aM cB hH kK cC { s1 with read := .Paused } _ s2 hemit
  have hpush12 : ∃ p : ClientHeadPush s1 s2 (some s.decoder.response.status) none,
      p.es = [] ∨ p.es = [Event.ResponseHead s.rules.first s.decoder.response.status s.decoder.response.status] := by
    rcases hp2 with ⟨-, hp2⟩ | ⟨-, hp2⟩
    · exact ⟨{ es := [Event.ResponseHead s.rules.first s.decoder.response.status s.decoder.response.status],
               pushed := hp2,
               on_resp := fun _ _ _ hm => by simp at hm; exact congrArg some hm.2.1.symm,
               on_interim := fun _ _ _ hm => by simp at hm }, Or.inr rfl⟩
    · exact ⟨{ es := [], pushed := hp2,
               on_resp := fun _ _ _ hm => (by cases hm),
               on_interim := fun _ _ _ hm => by cases hm }, Or.inl rfl⟩
  obtain ⟨p12, hp12_ex⟩ := hpush12
  exact ⟨{
    status_ne_101 := hne101, not_1xx := hnot1xx, kind_tunnel := htun
    r_sw := r, switched := hsw, s1 := s1, drop := hdrop, s2 := s2
    core12 := sc2, push12 := p12, push12_exact := hp12_ex, hand := hand, hand_over := hho
  }⟩

end ClientTunnelEffect

end Http1EngineRuns
