module
public import Http1Engine.Effect.Http1.EncodeResponse
import all FictionetEngineHttp1.Groups.rules_Http1_server_tunnel
@[expose] public section

/-! # Effect lemma for `rules.Http1.server_tunnel` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerTunnelEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.server_tunnel`. -/
inductive ServerTunnelRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (response : rules.ResponseMessage) (room : B)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | refused
      (b1 : Bool)
      (hall : connection.Rules.tunnel_allowed s.rules = ok b1)
      (hbad : (!(match response.kind with | .Tunnel => true | _ => false) || !b1) = true)
      (hres : res = (false, s))
  | encodeNone
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hkind : response.kind = .Tunnel)
      (hall : connection.Rules.tunnel_allowed s.rules = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head
        { response with kind := .Tunnel } room false = ok (none, s1))
      (hres : res = (false, s1))
  | sent
      (bytes : fictionet_core.byte_stream.octets.Octets B)
      (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (number : U64) (r : connection.Rules PENDING)
      (hkind : response.kind = .Tunnel)
      (hall : connection.Rules.tunnel_allowed s.rules = ok true)
      (henc : rules.Http1.encode_response aR aM cB hH kK cC s head
        { response with kind := .Tunnel } room false = ok (some bytes, s1))
      (hnum : connection.Rules.impl.first s1.rules = ok number)
      (hsw : connection.Rules.switched s1.rules = ok r)
      (hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC { s1 with rules := r } = ok s2)
      (hsend : rules.Http1.send aR aM cB hH kK cC s2 (Wire.Octets bytes false) = ok s3)
      (hand : Handoff) (hhand_num : hand.number = number) (hhand_tun : hand.tunnel = true)
      (hho : rules.Http1.hand_over aR aM cB hH kK cC s3 hand = ok s4)
      (hres : res = (true, s4))

/-- Exact two-way effect lemma for `rules.Http1.server_tunnel`. -/
theorem server_tunnel_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (response : rules.ResponseMessage) (room : B)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.server_tunnel aR aM cB hH kK cC s head response room = ok res ↔
    ServerTunnelRun aR aM cB hH kK cC s head response room res := by
  constructor
  · intro h
    unfold rules.Http1.server_tunnel at h
    ok_simp h
    obtain ⟨bk, h⟩ := h
    obtain ⟨b, hbk, h⟩ := h
    cases hk : response.kind with
    | None | Switched | Chunked | UntilClose | Length _ =>
      rw [hk] at hbk; simp only [ok_eq_ok, Prod.mk.injEq] at hbk
      obtain ⟨rfl, rfl⟩ := hbk
      obtain ⟨b1, hall, h⟩ := h
      simp at h
      exact .refused b1 hall (by simp [hk]) h.symm
    | Tunnel =>
      rw [hk] at hbk; simp only [ok_eq_ok, Prod.mk.injEq] at hbk
      obtain ⟨rfl, rfl⟩ := hbk
      obtain ⟨b1, hall, h⟩ := h
      cases b1 with
      | false =>
        simp at h
        exact .refused false hall (by simp [hk]) h.symm
      | true =>
        simp only [not_true_eq_false, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
        ok_simp h
        obtain ⟨o, h⟩ := h
        obtain ⟨s1, henc, h⟩ := h
        cases o with
        | none => ok_simp h; exact .encodeNone s1 hk hall henc h.symm
        | some bytes =>
          ok_simp h
          obtain ⟨num, hnum, h⟩ := h
          obtain ⟨r, hsw, h⟩ := h
          obtain ⟨s2, hdrop, h⟩ := h
          obtain ⟨s3, hsend, h⟩ := h
          obtain ⟨s4, hho, h⟩ := h
          exact .sent bytes s1 s2 s3 s4 num r hk hall henc hnum hsw hdrop hsend _ rfl rfl hho h.symm
  · intro h
    unfold rules.Http1.server_tunnel
    cases h with
    | refused b1 hall hbad hres =>
      cases hk : response.kind <;> cases b1 <;> simp [hk] at hbad ⊢ <;> simp [hall, hres]
    | encodeNone s1 hkind hall henc hres =>
      simp [hkind, hall, henc, hres]
    | sent bytes s1 s2 s3 s4 num r hkind hall henc hnum hsw hdrop hsend hand hhn hht hho hres =>
      cases hand with | mk hn' ht' =>
      simp only at hhn hht; subst hn' ht'
      simp [hkind, hall, henc, hnum, hsw, hdrop, hsend, hho, hres]

/-- Tunnel commit data from `server_tunnel`. -/
structure RespondTunnelData (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (exchange : connection.Info)
    (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (r : connection.Rules PENDING) : Prop where
  asked_connect : exchange.asked = .Connect
  status_2xx : 200 ≤ response.status.val ∧ response.status.val ≤ 299
  tunnel_allowed : connection.Rules.tunnel_allowed s.rules = ok true
  core1 : SameCore s s1
  user1 : s1.user = s.user
  switched : connection.Rules.switched s1.rules = ok r
  drop : rules.Http1.drop_oldest aR aM cB hH kK cC { s1 with rules := r } = ok s2
  send : ∃ bytes, rules.Http1.send aR aM cB hH kK cC s2 (Wire.Octets bytes false) = ok s3
  hand_over : ∃ hand, rules.Http1.hand_over aR aM cB hH kK cC s3 hand = ok s'

/-- Summary outcome of `rules.Http1.server_tunnel`. -/
inductive ServerTunnelOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (response : rules.ResponseMessage) (exchange : connection.Info) (done : Bool) : Prop where
  | refused (hd : done = false) (sc : SameCore s s') (hu : s'.user = s.user)
  | tunneled (hd : done = true) (s1 s2 s3 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (r : connection.Rules PENDING)
      (h : RespondTunnelData aR aM cB hH kK cC s s' response exchange s1 s2 s3 r)

theorem server_tunnel_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (head : H) (response : rules.ResponseMessage) (room : B)
    (hconn : exchange.asked = .Connect)
    (h2xx : 200 ≤ response.status.val ∧ response.status.val ≤ 299) (done : Bool)
    (h : rules.Http1.server_tunnel aR aM cB hH kK cC s head response room = ok (done, s')) :
    ServerTunnelOutcome aR aM cB hH kK cC s s' response exchange done := by
  cases (server_tunnel_iff aR aM cB hH kK cC s head response room (done, s')).mp h with
  | refused _ _ _ hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl SameCore.of_rfl rfl
  | encodeNone s1 _ _ henc hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head _ room false (none, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .refused rfl sc1 hu1
  | sent bytes s1 s2 s3 s4 _ r _ hall henc _ hsw hdrop hsend hand _ _ hho hres =>
    obtain ⟨sc1, hu1⟩ := encode_response_core aR aM cB hH kK cC s head _ room false (some bytes, s1) henc
    simp only [Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    exact .tunneled rfl s1 s2 s3 r {
      asked_connect := hconn, status_2xx := h2xx, tunnel_allowed := hall
      core1 := sc1, user1 := hu1, switched := hsw, drop := hdrop
      send := ⟨bytes, hsend⟩, hand_over := ⟨hand, hho⟩
    }

end ServerTunnelEffect

end Http1EngineRuns
