module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Http1.DropOldest
public import Http1Engine.Effect.Http1.StopBody
public import Http1Engine.Effect.Rules.First
import all FictionetEngineHttp1.Groups.rules_Http1_client_final
@[expose] public section

/-! # Effect lemma for `rules.Http1.client_final` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed Benign)

namespace Http1EngineRuns

set_option autoImplicit false

section ClientFinalEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure check for `BodyKind.UntilClose`. -/
def kindIsUntilClose : fictionet_proto_http1.http1.head.BodyKind → Bool
  | .UntilClose => true
  | _ => false

/-- Field-wise specification of the `Receiving` record built by `client_final`. -/
structure ClientFinalRecvPost (num : U64) (exchange : connection.Info)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (closes explicit : Bool)
    (rd : Receiving) : Prop where
  number_eq : rd.number = num
  close_eq : rd.close = false
  to_close_eq : rd.to_close = kindIsUntilClose kind
  discard_eq : rd.discard = false
  connect_eq : rd.after.connect = false
  close_after_eq : rd.after.close_after = ((exchange.close || closes) || kindIsUntilClose kind)
  explicit_eq : rd.after.explicit = explicit

/-- Prefix state shared by both branches of `rules.Http1.client_final`. -/
structure ClientFinalPrefix (s s5 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (status : U16)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (modern closes : Bool) where
  num : U64
  r_fin : connection.Rules PENDING
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  s3 : Http1 B H K C HEAD LINES PENDING USER WIRE
  s4 : Http1 B H K C HEAD LINES PENDING USER WIRE
  eff : U16
  hnum : connection.Rules.impl.first s.rules = ok num
  hfin : connection.Rules.final_received s.rules ((exchange.close || closes) || kindIsUntilClose kind) = ok r_fin
  hdrop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r_fin } = ok s1
  hact : rules.Http1.active aR aM cB hH kK cC
    { s1 with connection := { s1.connection with peer11 := s1.connection.peer11 || modern } } = ok s2
  hstop : (if (exchange.close || closes) || kindIsUntilClose kind
    then rules.Http1.stop_body aR aM cB hH kK cC s2 else ok s2) = ok s3
  heff : rules.effective_status status = ok eff
  he1 : rules.Http1.emit aR aM cB hH kK cC s3 (Event.ResponseHead num status eff) = ok s4
  he2 : (if (status = 417#u16) && exchange.expect.expects
    then rules.Http1.emit aR aM cB hH kK cC s4 (Event.RepeatWithoutExpect num) else ok s4) = ok s5

/-- Exact branch relation for `rules.Http1.client_final`. -/
inductive ClientFinalRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (status : U16)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (modern closes explicit : Bool) : Prop where
  | empty
      (s5 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (p : ClientFinalPrefix aR aM cB hH kK cC s s5 exchange status kind modern closes)
      (hemp : rules.empty_body kind = ok true)
      (rd : Receiving) (hrd : ClientFinalRecvPost p.num exchange kind closes explicit rd)
      (hfin : rules.Http1.finish_receive aR aM cB hH kK cC s5 rd 0#usize = ok s')
  | body
      (s5 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (p : ClientFinalPrefix aR aM cB hH kK cC s s5 exchange status kind modern closes)
      (hemp : rules.empty_body kind = ok false)
      (rd : Receiving) (hrd : ClientFinalRecvPost p.num exchange kind closes explicit rd)
      (hs' : s' = { s5 with read := .Body rd })

/-- Exact two-way effect lemma for `rules.Http1.client_final`. -/
theorem client_final_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (exchange : connection.Info) (status : U16)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (modern closes explicit : Bool) :
    rules.Http1.client_final aR aM cB hH kK cC s exchange status kind modern closes explicit = ok s' ↔
    ClientFinalRun aR aM cB hH kK cC s s' exchange status kind modern closes explicit := by
  constructor
  · intro h
    unfold rules.Http1.client_final at h
    ok_simp h
    obtain ⟨num, hnum, h⟩ := h
    obtain ⟨tc, htc, h⟩ := h
    have htce : tc = kindIsUntilClose kind := by
      unfold kindIsUntilClose
      cases kind <;> exact (ok_eq_ok.mp htc).symm
    subst htce
    obtain ⟨r_fin, hfin_r, h⟩ := h
    obtain ⟨s1, hdrop, h⟩ := h
    obtain ⟨s2, hact, h⟩ := h
    obtain ⟨s3, hstop, h⟩ := h
    obtain ⟨eff, heff, h⟩ := h
    obtain ⟨s4, he1, h⟩ := h
    obtain ⟨s5, he2, h⟩ := h
    obtain ⟨emp, hemp, h⟩ := h
    let p : ClientFinalPrefix aR aM cB hH kK cC s s5 exchange status kind modern closes :=
      { num := num, r_fin := r_fin, s1 := s1, s2 := s2, s3 := s3, s4 := s4, eff := eff,
        hnum := hnum, hfin := hfin_r, hdrop := hdrop, hact := hact, hstop := hstop,
        heff := heff, he1 := he1, he2 := he2 }
    cases emp with
    | true =>
      simp only [↓reduceIte] at h
      exact .empty s5 p hemp _
        { number_eq := rfl, close_eq := rfl, to_close_eq := rfl, discard_eq := rfl
          connect_eq := rfl, close_after_eq := rfl, explicit_eq := rfl } h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .body s5 p hemp _
        { number_eq := rfl, close_eq := rfl, to_close_eq := rfl, discard_eq := rfl
          connect_eq := rfl, close_after_eq := rfl, explicit_eq := rfl } h.symm
  · intro h
    unfold rules.Http1.client_final
    cases h with
    | empty s5 p hemp rd hrd hfin =>
      have h1 := hrd.number_eq; have h2 := hrd.close_eq; have h3 := hrd.to_close_eq
      have h4 := hrd.discard_eq; have h5 := hrd.connect_eq; have h6 := hrd.close_after_eq
      have h7 := hrd.explicit_eq
      cases rd; cases ‹ReceiveBoundary›; simp only at h1 h2 h3 h4 h5 h6 h7
      simp only [h1, h2, h3, h4, h5, h6, h7] at hfin
      cases kind <;> (
        have hpfin := p.hfin; have hpstop := p.hstop
        simp only [kindIsUntilClose] at hpfin hpstop hfin
        rw [p.hnum]; simp only [bind_ok]; rw [hpfin]; simp only [bind_ok]
        rw [p.hdrop]; simp only [bind_ok]; rw [p.hact]; simp only [bind_ok]
        cases hc : (exchange.close || closes) <;> (
          simp only [hc, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpstop hfin ⊢
          rw [hpstop]; simp only [bind_ok]; rw [p.heff]; simp only [bind_ok]
          rw [p.he1]; simp only [bind_ok]; rw [p.he2]; simp only [bind_ok]
          rw [hemp]; simp only [bind_ok, ↓reduceIte]; exact hfin))
    | body s5 p hemp rd hrd hs' =>
      have h1 := hrd.number_eq; have h2 := hrd.close_eq; have h3 := hrd.to_close_eq
      have h4 := hrd.discard_eq; have h5 := hrd.connect_eq; have h6 := hrd.close_after_eq
      have h7 := hrd.explicit_eq
      cases rd; cases ‹ReceiveBoundary›; simp only at h1 h2 h3 h4 h5 h6 h7
      simp only [h1, h2, h3, h4, h5, h6, h7] at hs'
      cases kind <;> (
        have hpfin := p.hfin; have hpstop := p.hstop
        simp only [kindIsUntilClose] at hpfin hpstop hs'
        rw [p.hnum]; simp only [bind_ok]; rw [hpfin]; simp only [bind_ok]
        rw [p.hdrop]; simp only [bind_ok]; rw [p.hact]; simp only [bind_ok]
        cases hc : (exchange.close || closes) <;> (
          simp only [hc, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hpstop hs' ⊢
          rw [hpstop]; simp only [bind_ok]; rw [p.heff]; simp only [bind_ok]
          rw [p.he1]; simp only [bind_ok]; rw [p.he2]; simp only [bind_ok]
          rw [hemp]; simp [hs']))

/-- Empty-body tail of `client_final` (calls `finish_receive`). -/
structure ClientFinalEmpty (s s5 s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (close_after : Bool) where
  rd : Receiving
  number_eq : rd.number = s.rules.first
  discard_eq : rd.discard = false
  close_after_eq : rd.after.close_after = close_after
  finish : rules.Http1.finish_receive aR aM cB hH kK cC s5 rd 0#usize = ok s'

/-- Non-empty-body tail of `client_final` (opens `Read.Body`). -/
structure ClientFinalBody (s s5 s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (to_cl close_after : Bool) where
  rd : Receiving
  eq : s' = { s5 with read := .Body rd }
  number_eq : rd.number = s.rules.first
  discard_eq : rd.discard = false
  to_close_eq : rd.to_close = to_cl
  close_after_eq : rd.after.close_after = close_after

/-- Postcondition of `response_head` on an ordinary final response (not 1xx, not Tunnel). -/
structure ClientFinalPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (info : connection.Info) where
  status_ne_101 : s.decoder.response.status ≠ 101#u16
  not_1xx : ¬ (100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199)
  kind_ne_tunnel : s.decoder.response.kind ≠ .Tunnel
  modern : Bool
  faulty : Bool
  faulty_iff : faulty = true ↔
    (s.decoder.response.transfer_encoding = true ∧ s.decoder.response.version.minor.val = 0)
  after_close : Bool
  after_close_iff : after_close = true ↔ s.decoder.response.after = .Close
  to_cl : Bool
  to_cl_eq : to_cl = match s.decoder.response.kind with | .UntilClose => true | _ => false
  r_fin : connection.Rules PENDING
  final_recv : connection.Rules.final_received s.rules
    ((info.close || ((after_close || s.decoder.response.connection_close) || faulty)) || to_cl) = ok r_fin
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  drop : rules.Http1.drop_oldest aR aM cB hH kK cC { s with rules := r_fin } = ok s1
  s5 : Http1 B H K C HEAD LINES PENDING USER WIRE
  core15 : SameCore
    { s1 with write := s5.write,
              connection := { s1.connection with peer11 := s1.connection.peer11 || modern } } s5
  push15 : ClientHeadPush s1 s5 (some s.decoder.response.status) none
  eff : U16
  es_pre : List (Event B)
  es_head : List (Event B)
  es_post : List (Event B)
  push15_split : push15.es = es_pre ++ es_head ++ es_post
  pre_quiet : ∀ e ∈ es_pre, QuietEvt e
  post_quiet : ∀ e ∈ es_post, QuietEvt e
  pre_len : es_pre.length ≤ 1
  post_len : es_post.length ≤ 1
  head_cases : (s.user.len.val + es_pre.length < USER.val ∧
      es_head = [Event.ResponseHead s.rules.first s.decoder.response.status eff]) ∨
    (USER.val ≤ s.user.len.val + es_pre.length ∧ es_head = [])
  emp : Bool
  empty_body : rules.empty_body s.decoder.response.kind = ok emp
  on_empty : emp = true →
    Nonempty (ClientFinalEmpty aR aM cB hH kK cC s s5 s'
      ((info.close || ((after_close || s.decoder.response.connection_close) || faulty)) || to_cl))
  on_body : emp = false →
    Nonempty (ClientFinalBody s s5 s' to_cl
      ((info.close || ((after_close || s.decoder.response.connection_close) || faulty)) || to_cl))

private structure QuietPush1W (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  core : SameCore { s with write := s'.write } s'
  es : List (Event B)
  push : Pushed s.user s'.user es
  quiet : ∀ e ∈ es, QuietEvt e
  len_le : es.length ≤ 1

private structure QuietPush1 (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  core : SameCore s s'
  es : List (Event B)
  push : Pushed s.user s'.user es
  quiet : ∀ e ∈ es, QuietEvt e
  len_le : es.length ≤ 1

private structure ClientFinalMidSummary (s s1 s5 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (status : U16) (modern : Bool) where
  core15 : SameCore
    { s1 with write := s5.write,
              connection := { s1.connection with peer11 := s1.connection.peer11 || modern } } s5
  push15 : ClientHeadPush s1 s5 (some status) none
  eff : U16
  es_pre : List (Event B)
  es_head : List (Event B)
  es_post : List (Event B)
  push15_split : push15.es = es_pre ++ es_head ++ es_post
  pre_quiet : ∀ e ∈ es_pre, QuietEvt e
  post_quiet : ∀ e ∈ es_post, QuietEvt e
  pre_len : es_pre.length ≤ 1
  post_len : es_post.length ≤ 1
  head_cases : (s.user.len.val + es_pre.length < USER.val ∧
      es_head = [Event.ResponseHead s.rules.first status eff]) ∨
    (USER.val ≤ s.user.len.val + es_pre.length ∧ es_head = [])

private theorem client_final_prefix_summary
    (s s5 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (info : connection.Info) (status : U16)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (modern closes : Bool)
    (p : ClientFinalPrefix aR aM cB hH kK cC s s5 info status kind modern closes) :
    p.num = s.rules.first ∧
    Nonempty (ClientFinalMidSummary s p.s1 s5 status modern) := by
  have hnum_eq : p.num = s.rules.first := by
    have hn := p.hnum; rw [Http1EngineRules.rules_first_eq, ok_eq_ok] at hn; exact hn.symm
  have hdm := drop_oldest_meta aR aM cB hH kK cC { s with rules := p.r_fin } p.s1 p.hdrop
  obtain ⟨sc2, hu2⟩ := active_core aR aM cB hH kK cC _ p.s2 p.hact
  have ⟨hs3_c⟩ : Nonempty (QuietPush1W p.s2 p.s3) := by
    have hst := p.hstop
    cases hcond : ((info.close || closes) || kindIsUntilClose kind) with
    | true =>
      rw [hcond] at hst; simp only [↓reduceIte] at hst
      have hsb := stop_body_core aR aM cB hH kK cC p.s2 p.s3 hst
      obtain ⟨es3, hp3, hb3⟩ := hsb.user_quiet
      have hlen3 : es3.length ≤ 1 := by
        have := hp3.len; have := hsb.user_len_le; omega
      exact ⟨{
        core := { server := hsb.server, config := hsb.config, rules := hsb.rules, read := hsb.read,
                  write := rfl, connection := hsb.connection, decoder := hsb.decoder,
                  reading := hsb.reading, segment := hsb.segment, carry := hsb.carry,
                  below := hsb.below, exchanges := hsb.exchanges,
                  oldest := hsb.oldest, handoff := hsb.handoff }
        es := es3, push := hp3, quiet := hb3, len_le := hlen3
      }⟩
    | false =>
      rw [hcond] at hst; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hst
      have hsc : SameCore { p.s2 with write := p.s3.write } p.s3 := by
        rw [hst]; exact SameCore.refl _
      have hp : Pushed p.s2.user p.s3.user [] := congrArg Http1.user hst ▸ Pushed.refl p.s2.user
      exact ⟨{ core := hsc, es := [], push := hp, quiet := by simp, len_le := by simp }⟩
  obtain ⟨sc4, hp4⟩ := emit_core aR aM cB hH kK cC p.s3 _ p.s4 p.he1
  have ⟨hs5_c⟩ : Nonempty (QuietPush1 p.s4 s5) := by
    have he2 := p.he2
    split at he2
    · obtain ⟨sc5, hp5⟩ := emit_core aR aM cB hH kK cC p.s4 _ s5 he2
      rcases hp5 with ⟨-, hp5⟩ | ⟨-, hp5⟩
      · exact ⟨{ core := sc5, es := _, push := hp5, quiet := by simp [QuietEvt, Benign],
                 len_le := by simp }⟩
      · exact ⟨{ core := sc5, es := [], push := hp5, quiet := by simp, len_le := by simp }⟩
    · ok_simp he2
      have hsc : SameCore p.s4 s5 := by rw [he2]; exact SameCore.refl _
      have hp : Pushed p.s4.user s5.user [] := congrArg Http1.user he2 ▸ Pushed.refl p.s4.user
      exact ⟨{ core := hsc, es := [], push := hp, quiet := by simp, len_le := by simp }⟩
  have hsc45 := sc4.trans hs5_c.core
  have hcore15 : SameCore
      { p.s1 with write := s5.write,
                  connection := { p.s1.connection with peer11 := p.s1.connection.peer11 || modern } } s5 :=
    { server := hsc45.server.trans (hs3_c.core.server.trans sc2.server)
      config := hsc45.config.trans (hs3_c.core.config.trans sc2.config)
      rules := hsc45.rules.trans (hs3_c.core.rules.trans sc2.rules)
      read := hsc45.read.trans (hs3_c.core.read.trans sc2.read), write := rfl
      connection := hsc45.connection.trans (hs3_c.core.connection.trans sc2.connection)
      decoder := hsc45.decoder.trans (hs3_c.core.decoder.trans sc2.decoder)
      reading := hsc45.reading.trans (hs3_c.core.reading.trans sc2.reading)
      segment := hsc45.segment.trans (hs3_c.core.segment.trans sc2.segment)
      carry := hsc45.carry.trans (hs3_c.core.carry.trans sc2.carry)
      below := hsc45.below.trans (hs3_c.core.below.trans sc2.below)
      exchanges := hsc45.exchanges.trans (hs3_c.core.exchanges.trans sc2.exchanges)
      oldest := hsc45.oldest.trans (hs3_c.core.oldest.trans sc2.oldest)
      handoff := hsc45.handoff.trans (hs3_c.core.handoff.trans sc2.handoff) }
  have hs3_len : p.s3.user.len.val = s.user.len.val + hs3_c.es.length := by
    rw [hs3_c.push.len, hu2, hdm.user]
  have hp13 : Pushed p.s1.user p.s3.user hs3_c.es := hu2 ▸ hs3_c.push
  have hhead : ∃ es_h, Pushed p.s3.user p.s4.user es_h ∧
      ((s.user.len.val + hs3_c.es.length < USER.val ∧
        es_h = [Event.ResponseHead s.rules.first status p.eff]) ∨
       (USER.val ≤ s.user.len.val + hs3_c.es.length ∧ es_h = [])) := by
    rcases hp4 with ⟨hlt4, hp4⟩ | ⟨hge4, hp4⟩
    · exact ⟨_, hp4, Or.inl ⟨hs3_len ▸ hlt4, by rw [hnum_eq]⟩⟩
    · exact ⟨[], hp4, Or.inr ⟨hs3_len ▸ hge4, rfl⟩⟩
  obtain ⟨es_h, hp4', hhead_cases⟩ := hhead
  refine ⟨hnum_eq, ⟨{
    core15 := hcore15
    push15 := {
      es := hs3_c.es ++ es_h ++ hs5_c.es
      pushed := (hp13.trans hp4').trans hs5_c.push
      on_resp := fun _ _ _ hm => by
        rcases List.mem_append.mp hm with h12 | h3'
        · rcases List.mem_append.mp h12 with h1' | h2'
          · exact False.elim (noRespEvt_of_quiet (hs3_c.quiet _ h1'))
          · rcases hhead_cases with ⟨-, rfl⟩ | ⟨-, rfl⟩
            · simp at h2'; exact congrArg some h2'.2.1.symm
            · simp at h2'
        · exact False.elim (noRespEvt_of_quiet (hs5_c.quiet _ h3'))
      on_interim := fun _ _ _ hm => by
        rcases List.mem_append.mp hm with h12 | h3'
        · rcases List.mem_append.mp h12 with h1' | h2'
          · exact False.elim (noRespEvt_of_quiet (hs3_c.quiet _ h1'))
          · rcases hhead_cases with ⟨-, rfl⟩ | ⟨-, rfl⟩
            · simp at h2'
            · simp at h2'
        · exact False.elim (noRespEvt_of_quiet (hs5_c.quiet _ h3'))
    }
    eff := p.eff, es_pre := hs3_c.es, es_head := es_h, es_post := hs5_c.es
    push15_split := rfl, pre_quiet := hs3_c.quiet, post_quiet := hs5_c.quiet
    pre_len := hs3_c.len_le, post_len := hs5_c.len_le, head_cases := hhead_cases
  }⟩⟩

theorem client_final_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (info : connection.Info) (modern faulty after_close : Bool)
    (hne101 : s.decoder.response.status ≠ 101#u16)
    (hnot1xx : ¬ (100 ≤ s.decoder.response.status.val ∧ s.decoder.response.status.val ≤ 199))
    (hntun : s.decoder.response.kind ≠ .Tunnel)
    (hfaulty : faulty = true ↔
      (s.decoder.response.transfer_encoding = true ∧ s.decoder.response.version.minor.val = 0))
    (haf : after_close = true ↔ s.decoder.response.after = .Close)
    (h : rules.Http1.client_final aR aM cB hH kK cC s info s.decoder.response.status
      s.decoder.response.kind modern ((after_close || s.decoder.response.connection_close) || faulty)
      s.decoder.response.connection_close = ok s') :
    Nonempty (ClientFinalPost aR aM cB hH kK cC s s' info) := by
  cases (client_final_iff aR aM cB hH kK cC s s' info s.decoder.response.status
      s.decoder.response.kind modern ((after_close || s.decoder.response.connection_close) || faulty)
      s.decoder.response.connection_close).mp h with
  | empty s5 p hemp rd hrd hfin =>
    obtain ⟨hnum_eq, ⟨ms⟩⟩ :=
      client_final_prefix_summary aR aM cB hH kK cC s s5 info s.decoder.response.status
        s.decoder.response.kind modern _ p
    exact ⟨{
      status_ne_101 := hne101, not_1xx := hnot1xx, kind_ne_tunnel := hntun, modern := modern
      faulty := faulty, faulty_iff := hfaulty, after_close := after_close, after_close_iff := haf
      to_cl := kindIsUntilClose s.decoder.response.kind, to_cl_eq := by cases s.decoder.response.kind <;> rfl,
      r_fin := p.r_fin, final_recv := p.hfin
      s1 := p.s1, drop := p.hdrop, s5 := s5, core15 := ms.core15, push15 := ms.push15
      eff := ms.eff, es_pre := ms.es_pre, es_head := ms.es_head, es_post := ms.es_post
      push15_split := ms.push15_split, pre_quiet := ms.pre_quiet, post_quiet := ms.post_quiet
      pre_len := ms.pre_len, post_len := ms.post_len, head_cases := ms.head_cases
      emp := true, empty_body := hemp
      on_empty := fun _ => ⟨{ rd := rd, number_eq := hrd.number_eq.trans hnum_eq,
                              discard_eq := hrd.discard_eq, close_after_eq := hrd.close_after_eq,
                              finish := hfin }⟩
      on_body := fun hb => by cases hb
    }⟩
  | body s5 p hemp rd hrd hs' =>
    obtain ⟨hnum_eq, ⟨ms⟩⟩ :=
      client_final_prefix_summary aR aM cB hH kK cC s s5 info s.decoder.response.status
        s.decoder.response.kind modern _ p
    exact ⟨{
      status_ne_101 := hne101, not_1xx := hnot1xx, kind_ne_tunnel := hntun, modern := modern
      faulty := faulty, faulty_iff := hfaulty, after_close := after_close, after_close_iff := haf
      to_cl := kindIsUntilClose s.decoder.response.kind, to_cl_eq := by cases s.decoder.response.kind <;> rfl,
      r_fin := p.r_fin, final_recv := p.hfin
      s1 := p.s1, drop := p.hdrop, s5 := s5, core15 := ms.core15, push15 := ms.push15
      eff := ms.eff, es_pre := ms.es_pre, es_head := ms.es_head, es_post := ms.es_post
      push15_split := ms.push15_split, pre_quiet := ms.pre_quiet, post_quiet := ms.post_quiet
      pre_len := ms.pre_len, post_len := ms.post_len, head_cases := ms.head_cases
      emp := false, empty_body := hemp
      on_empty := fun ht => by cases ht
      on_body := fun _ => ⟨{ rd := rd, eq := hs', number_eq := hrd.number_eq.trans hnum_eq,
                             discard_eq := hrd.discard_eq, to_close_eq := hrd.to_close_eq,
                             close_after_eq := hrd.close_after_eq }⟩
    }⟩

end ClientFinalEffect

end Http1EngineRuns
