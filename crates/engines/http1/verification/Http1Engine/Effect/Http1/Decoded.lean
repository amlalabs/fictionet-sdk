module
public import Http1Engine.Effect.Http1.ReceiveEnd
public import Http1Engine.Effect.Http1.BodyFailure
import all FictionetEngineHttp1.Groups.rules_Http1_decoded
@[expose] public section

/-! # Effect lemma for `rules.Http1.decoded` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section DecodedEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Unified pure outcome of `rules.Http1.decoded`. -/
inductive DecodedOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_proto_http1.http1.decoder.Event) (base : Usize) : Prop where
  | reqHead (hev : ev = .RequestHead)
      (h : rules.Http1.server_head aR aM cB hH kK cC { s with head_at := base } = ok s')
  | rejHead (err : fictionet_proto_http1.http1.head.RequestError)
      (hev : ev = .RejectedHead err)
      (h : rules.Http1.server_rejected aR aM cB hH kK cC
        { s with head_at := base, visible_fields := none } err = ok s')
  | respHead (hev : ev = .ResponseHead)
      (h : rules.Http1.response_head aR aM cB hH kK cC
        { s with head_at := base, visible_fields := none } = ok s')
  | rejResp (framing : Option fictionet_proto_http1.http1.head.FramingError)
      (hev : ev = .RejectedResponse framing)
      (h : rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok s')
  | contentBody (sp : fictionet_codec.parse.Span) (hev : ev = .Content sp)
      (rd : Receiving) (hrd : s.read = .Body rd)
      (i i1 : Usize) (hi : base + sp.start = ok i) (hi1 : base + sp.«end» = ok i1)
      (c : fictionet_codec.parse.Span) (hcs : c.start = i) (hce : c.«end» = i1)
      (b : Bool)
      (h : rules.Http1.receive_data aR aM cB hH kK cC
        { s with read := .Body rd, carry := some c } rd = ok (b, s'))
  | contentOther (sp : fictionet_codec.parse.Span) (hev : ev = .Content sp)
      (hnb : ∀ rd, s.read ≠ .Body rd) (eq : s' = s)
  | endBody (hev : ev = .EndBody) (rd : Receiving) (hrd : s.read = .Body rd)
      (h : rules.Http1.receive_end aR aM cB hH kK cC
        { s with head_at := base, visible_fields := none } rd = ok s')
  | endOther (hev : ev = .EndBody) (hnb : ∀ rd, s.read ≠ .Body rd)
      (eq : s' = { s with head_at := base, visible_fields := none })
  | brokenBody (err : fictionet_proto_http1.http1.head.RequestError)
      (hev : ev = .BrokenBody err) (rd : Receiving) (hrd : s.read = .Body rd)
      (h : rules.Http1.body_failure aR aM cB hH kK cC s rd err = ok s')
  | brokenOther (err : fictionet_proto_http1.http1.head.RequestError)
      (hev : ev = .BrokenBody err) (hnb : ∀ rd, s.read ≠ .Body rd) (eq : s' = s)

/-- Exact two-way effect lemma for `rules.Http1.decoded`. -/
theorem decoded_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_proto_http1.http1.decoder.Event) (base : Usize) :
    rules.Http1.decoded aR aM cB hH kK cC s ev base = ok s' ↔
    DecodedOutcome aR aM cB hH kK cC s s' ev base := by
  constructor
  · intro h
    unfold rules.Http1.decoded at h
    cases ev with
    | RequestHead => exact .reqHead rfl h
    | RejectedHead err => exact .rejHead err rfl h
    | ResponseHead => exact .respHead rfl h
    | RejectedResponse framing => exact .rejResp framing rfl h
    | Content sp =>
      dsimp only at h
      cases hr : s.read with
      | Body rd =>
        rw [hr] at h; ok_simp h
        obtain ⟨i, hi, h⟩ := h
        obtain ⟨i1, hi1, h⟩ := h
        obtain ⟨b_rd, h⟩ := h
        obtain ⟨s_rd, h_rd, h⟩ := h
        subst h
        exact .contentBody sp rfl rd hr i i1 hi hi1 _ rfl rfl b_rd h_rd
      | Head | Paused | Discard | Ended =>
        rw [hr] at h; ok_simp h
        exact .contentOther sp rfl (fun rd h' => by rw [hr] at h'; cases h') h.symm
    | EndBody =>
      dsimp only at h
      cases hr : s.read with
      | Body rd => rw [hr] at h; dsimp only at h; rw [← hr] at h; exact .endBody rfl rd hr h
      | Head | Paused | Discard | Ended =>
        rw [hr] at h; ok_simp h; rw [← hr] at h
        exact .endOther rfl (fun rd h' => by rw [hr] at h'; cases h') h.symm
    | BrokenBody err =>
      dsimp only at h
      cases hr : s.read with
      | Body rd => rw [hr] at h; dsimp only at h; exact .brokenBody err rfl rd hr h
      | Head | Paused | Discard | Ended =>
        rw [hr] at h; ok_simp h
        exact .brokenOther err rfl (fun rd h' => by rw [hr] at h'; cases h') h.symm
  · intro h
    unfold rules.Http1.decoded
    cases h with
    | reqHead hev h1 => subst hev; exact h1
    | rejHead err hev h1 => subst hev; exact h1
    | respHead hev h1 => subst hev; exact h1
    | rejResp framing hev h1 => subst hev; exact h1
    | contentBody sp hev rd hrd i i1 hi hi1 c hcs hce b h1 =>
      subst hev; simp only [hrd]; rw [hi]; simp only [bind_ok]; rw [hi1]; simp only [bind_ok]
      cases c; simp only at hcs hce; subst hcs hce
      rw [h1]; simp
    | contentOther sp hev hnb eq =>
      subst hev
      cases hr : s.read with
      | Body rd => exact absurd hr (hnb rd)
      | Head | Paused | Discard | Ended => simp [eq]
    | endBody hev rd hrd h1 => subst hev; simp only [hrd]; rw [← hrd]; exact h1
    | endOther hev hnb eq =>
      subst hev
      cases hr : s.read with
      | Body rd => exact absurd hr (hnb rd)
      | Head | Paused | Discard | Ended => simp [eq, ← hr]
    | brokenBody err hev rd hrd h1 => subst hev; simp only [hrd]; exact h1
    | brokenOther err hev hnb eq =>
      subst hev
      cases hr : s.read with
      | Body rd => exact absurd hr (hnb rd)
      | Head | Paused | Discard | Ended => simp [eq]

theorem decoded_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (ev : fictionet_proto_http1.http1.decoder.Event) (base : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s ev base = ok s') :
    DecodedOutcome aR aM cB hH kK cC s s' ev base :=
  (decoded_iff aR aM cB hH kK cC s s' ev base).mp h

theorem decoded_req_head_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s .RequestHead at0 = ok s') :
    rules.Http1.server_head aR aM cB hH kK cC { s with head_at := at0 } = ok s' := by
  match decoded_effect aR aM cB hH kK cC s s' .RequestHead at0 h with
  | .reqHead _ h1 => exact h1
  | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _ | .contentBody _ hc .. | .contentOther _ hc ..
  | .endBody hc .. | .endOther hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

theorem decoded_rej_head_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (err : fictionet_proto_http1.http1.head.RequestError) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s (.RejectedHead err) at0 = ok s') :
    rules.Http1.server_rejected aR aM cB hH kK cC { s with head_at := at0, visible_fields := none } err = ok s' := by
  match decoded_effect aR aM cB hH kK cC s s' (.RejectedHead err) at0 h with
  | .rejHead _ hc h1 => cases hc; exact h1
  | .reqHead hc _ | .respHead hc _ | .rejResp _ hc _ | .contentBody _ hc .. | .contentOther _ hc ..
  | .endBody hc .. | .endOther hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

theorem decoded_resp_head_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s .ResponseHead at0 = ok s') :
    rules.Http1.response_head aR aM cB hH kK cC { s with head_at := at0, visible_fields := none } = ok s' := by
  match decoded_effect aR aM cB hH kK cC s s' .ResponseHead at0 h with
  | .respHead _ h1 => exact h1
  | .reqHead hc _ | .rejHead _ hc _ | .rejResp _ hc _ | .contentBody _ hc .. | .contentOther _ hc ..
  | .endBody hc .. | .endOther hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

theorem decoded_rej_resp_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (err : Option fictionet_proto_http1.http1.head.FramingError) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s (.RejectedResponse err) at0 = ok s') :
    ∃ framing, rules.Http1.client_rejected aR aM cB hH kK cC s framing = ok s' := by
  match decoded_effect aR aM cB hH kK cC s s' (.RejectedResponse err) at0 h with
  | .rejResp framing _ h1 => exact ⟨framing, h1⟩
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .contentBody _ hc .. | .contentOther _ hc ..
  | .endBody hc .. | .endOther hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

theorem decoded_content_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (hrd : s.read = .Body rd)
    (sp : fictionet_codec.parse.Span) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s (.Content sp) at0 = ok s') :
    ∃ (c : fictionet_codec.parse.Span) (b : Bool),
      rules.Http1.receive_data aR aM cB hH kK cC
        { s with read := .Body rd, carry := some c } rd = ok (b, s') := by
  match decoded_effect aR aM cB hH kK cC s s' (.Content sp) at0 h with
  | .contentBody _ _ rd' hrd' _ _ _ _ c _ _ b h1 =>
    rw [hrd] at hrd'; cases hrd'; exact ⟨c, b, h1⟩
  | .contentOther _ _ hnb _ => exact absurd hrd (hnb rd)
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _ | .endBody hc ..
  | .endOther hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

theorem decoded_end_body_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (hrd : s.read = .Body rd) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s .EndBody at0 = ok s') :
    ∃ s_act tr,
      rules.Http1.active aR aM cB hH kK cC
        { s with head_at := at0, visible_fields := none } = ok s_act ∧
      rules.Http1.finish_receive aR aM cB hH kK cC s_act rd tr = ok s' := by
  match decoded_effect aR aM cB hH kK cC s s' .EndBody at0 h with
  | .endBody _ rd' hrd' h1 =>
    rw [hrd] at hrd'; cases hrd'
    exact receive_end_effect aR aM cB hH kK cC _ s' rd h1
  | .endOther _ hnb _ => exact absurd hrd (hnb rd)
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _ | .contentBody _ hc ..
  | .contentOther _ hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

theorem decoded_broken_body_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (rd : Receiving) (hrd : s.read = .Body rd)
    (err : fictionet_proto_http1.http1.head.RequestError) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s (.BrokenBody err) at0 = ok s') :
    ∃ reason status,
      rules.error_status reason = ok status ∧
      rules.Http1.fail_body aR aM cB hH kK cC { s with server := true, read := .Body rd } rd reason status = ok s' := by
  match decoded_effect aR aM cB hH kK cC s s' (.BrokenBody err) at0 h with
  | .brokenBody _ hc rd' hrd' h1 =>
    cases hc; rw [hrd] at hrd'; cases hrd'
    obtain ⟨hbf⟩ := body_failure_effect aR aM cB hH kK cC _ s' rd err h1
    exact ⟨hbf.reason, hbf.status, hbf.status_eq, by rw [← hsrv, ← hrd]; exact hbf.fail_body⟩
  | .brokenOther _ _ hnb _ => exact absurd hrd (hnb rd)
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _ | .contentBody _ hc ..
  | .contentOther _ hc .. | .endBody hc .. | .endOther hc .. => cases hc

theorem decoded_broken_body_client_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rd : Receiving) (hbd : s.read = .Body rd)
    (err : fictionet_proto_http1.http1.head.RequestError) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s (.BrokenBody err) at0 = ok s') :
    ∃ reason status,
      rules.Http1.fail_body aR aM cB hH kK cC { s with read := .Body rd } rd reason status = ok s' := by
  match decoded_effect aR aM cB hH kK cC s s' (.BrokenBody err) at0 h with
  | .brokenBody _ hc rd' hrd' h1 =>
    cases hc; rw [hbd] at hrd'; cases hrd'
    obtain ⟨hbf⟩ := body_failure_effect aR aM cB hH kK cC _ s' rd err h1
    exact ⟨hbf.reason, hbf.status, by rw [← hbd]; exact hbf.fail_body⟩
  | .brokenOther _ _ hnb _ => exact absurd hbd (hnb rd)
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _ | .contentBody _ hc ..
  | .contentOther _ hc .. | .endBody hc .. | .endOther hc .. => cases hc

theorem decoded_nonbody_end_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnd : s.read = .Discard ∨ s.read = .Ended) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s .EndBody at0 = ok s') :
    s' = { s with head_at := at0, visible_fields := none } := by
  match decoded_effect aR aM cB hH kK cC s s' .EndBody at0 h with
  | .endOther _ _ eq => exact eq
  | .endBody _ rd hrd _ => rcases hnd with h1 | h1 <;> (rw [h1] at hrd; cases hrd)
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _ | .contentBody _ hc ..
  | .contentOther _ hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

theorem decoded_nonbody_client_end_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hnb : ∀ rd, s.read ≠ .Body rd) (at0 : Usize)
    (h : rules.Http1.decoded aR aM cB hH kK cC s .EndBody at0 = ok s') :
    s' = { s with head_at := at0, visible_fields := none } := by
  match decoded_effect aR aM cB hH kK cC s s' .EndBody at0 h with
  | .endOther _ _ eq => exact eq
  | .endBody _ rd hrd _ => exact absurd hrd (hnb rd)
  | .reqHead hc _ | .rejHead _ hc _ | .respHead hc _ | .rejResp _ hc _ | .contentBody _ hc ..
  | .contentOther _ hc .. | .brokenBody _ hc .. | .brokenOther _ hc .. => cases hc

end DecodedEffect

end Http1EngineRuns
