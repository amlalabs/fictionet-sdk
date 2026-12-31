module
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Http1.ReceivedRequest
public import Http1Engine.Effect.Rules.ReceiveRequest
public import Http1Engine.Effect.Rules.EndRequests
import all FictionetEngineHttp1.Groups.rules_Http1_server_rejected
@[expose] public section

/-! # Effect lemma for `rules.Http1.server_rejected` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerRejectedEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Field-wise specification of the `connection.Info` built by `server_rejected`. -/
structure ServerRejectedInfoPost (asked : fictionet_proto_http1.http1.head.Asked)
    (reason : fictionet_engine_http1.Error) (status : U16) (info : connection.Info) : Prop where
  asked_eq : info.asked = asked
  close_eq : info.close = true
  received_eq : info.received = true
  work_eq : info.work = .Waiting
  upgrade_eq : info.upgrade = false
  error_eq : info.error = some (reason, status)
  modern_eq : info.traits.modern = true
  safe_eq : info.traits.safe = false
  idempotent_eq : info.traits.idempotent = true
  continue_due_eq : info.expect.continue_due = false
  sent100_eq : info.expect.sent100 = false
  expects_eq : info.expect.expects = false

/-- Prefix data shared by all branches of `rules.Http1.server_rejected`. -/
structure ServerRejectedPrefix (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (err : fictionet_proto_http1.http1.head.RequestError) where
  reason : fictionet_engine_http1.Error
  status : U16
  rh : fictionet_proto_http1.http1.head.RequestHead
  oc : Slice U8
  s1 : Slice U8
  asked : fictionet_proto_http1.http1.head.Asked
  safe : Bool
  idem : Bool
  req : RequestFacts
  info : connection.Info
  o : Option U64
  rr : connection.Rules PENDING
  hreason : rules.error_for err = ok reason
  hst : rules.error_status reason = ok status
  hrh : fictionet_proto_http1.http1.decoder.Decoder.request_head s.decoder = ok rh
  hoct : Http1.octets aR aM cB hH kK cC s = ok oc
  hpart : fields.part oc rh.method.start rh.method.end = ok s1
  hmf : rules.method_facts s1 = ok (asked, safe, idem)
  hreq : rules.Http1.received_request aR aM cB hH kK cC s = ok req
  hinfo : ServerRejectedInfoPost asked reason status info
  hrr : connection.Rules.receive_request s.rules info = ok (o, rr)

/-- The ring and the row agree on the method. -/
theorem ServerRejectedPrefix.asks {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {err}
    (p : ServerRejectedPrefix aR aM cB hH kK cC s err) :
    ∃ safe idem, rules.method_facts (alloc.vec.Vec.deref p.req.method) = ok (p.info.asked, safe, idem) := by
  have head := p.hrh
  rw [decoder_request_head_eq] at head
  have part := p.hpart
  rw [← Result.ok_injective head] at part
  rw [received_request_method aR aM cB hH kK cC p.hreq p.hoct part, p.hinfo.asked_eq]
  exact ⟨_, _, p.hmf⟩

/-- Exact branch relation for `rules.Http1.server_rejected`. -/
inductive ServerRejectedRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (err : fictionet_proto_http1.http1.head.RequestError) : Prop where
  | overrun
      (p : ServerRejectedPrefix aR aM cB hH kK cC s err)
      (r1 : connection.Rules PENDING)
      (ho : p.o = none)
      (hend : connection.Rules.end_requests p.rr = ok r1)
      (hs' : s' = { s with read := .Discard, rules := r1, overrun := true })
  | insertNone
      (p : ServerRejectedPrefix aR aM cB hH kK cC s err)
      (number : U64) (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (ho : p.o = some number)
      (hins : rules.Http1.insert aR aM cB hH kK cC { s with rules := p.rr } number none = ok (none, s1))
      (hemit : rules.Http1.emit aR aM cB hH kK cC s1
        (.RequestRejected number p.status p.reason) = ok s2)
      (hs' : s' = { s2 with read := .Discard })
  | inserted
      (p : ServerRejectedPrefix aR aM cB hH kK cC s err)
      (number : U64) (row : Usize) (s1 s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (o2 : Option (Exchange H))
      (gmb : Option (Exchange H) → fictionet_core.table.Table U64 (Exchange H) PENDING)
      (ho : p.o = some number)
      (hins : rules.Http1.insert aR aM cB hH kK cC { s with rules := p.rr } number none = ok (some row, s1))
      (hgm : fictionet_core.table.Table.get_mut s1.exchanges row = ok (o2, gmb))
      (hemit : rules.Http1.emit aR aM cB hH kK cC
        { s1 with exchanges := o2.elim (gmb none) (fun ex => gmb (some { ex with request := p.req })) }
        (.RequestRejected number p.status p.reason) = ok s2)
      (hs' : s' = { s2 with read := .Discard })

/-- Exact two-way effect lemma for `rules.Http1.server_rejected`. -/
theorem server_rejected_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (err : fictionet_proto_http1.http1.head.RequestError) :
    rules.Http1.server_rejected aR aM cB hH kK cC s err = ok s' ↔
    ServerRejectedRun aR aM cB hH kK cC s s' err := by
  constructor
  · intro h
    unfold rules.Http1.server_rejected at h
    ok_simp h
    obtain ⟨reason, hreason, h⟩ := h
    obtain ⟨status, hst, h⟩ := h
    obtain ⟨rh, hrh, h⟩ := h
    obtain ⟨oc, hoct, h⟩ := h
    obtain ⟨s1_sl, hpart, h⟩ := h
    obtain ⟨asked, h⟩ := h
    obtain ⟨safe, h⟩ := h
    obtain ⟨idem, hmf, h⟩ := h
    obtain ⟨req, hreq, h⟩ := h
    obtain ⟨o, h⟩ := h
    obtain ⟨rr, hrr, h⟩ := h
    let p : ServerRejectedPrefix aR aM cB hH kK cC s err :=
      { reason := reason, status := status, rh := rh, oc := oc, s1 := s1_sl,
        asked := asked, safe := safe, idem := idem, req := req, info := _, o := o, rr := rr,
        hreason := hreason, hst := hst, hrh := hrh, hoct := hoct, hpart := hpart,
        hmf := hmf, hreq := hreq,
        hinfo := { asked_eq := rfl, close_eq := rfl, received_eq := rfl, work_eq := rfl
                   upgrade_eq := rfl, error_eq := rfl, modern_eq := rfl, safe_eq := rfl
                   idempotent_eq := rfl, continue_due_eq := rfl, sent100_eq := rfl, expects_eq := rfl }
        hrr := hrr }
    cases ho : o with
    | none =>
      rw [ho] at h; ok_simp h; obtain ⟨r1, hend, hs'⟩ := h
      exact .overrun p r1 ho hend hs'.symm
    | some number =>
      rw [ho] at h; ok_simp h
      obtain ⟨o1, h⟩ := h
      obtain ⟨st1, hins, h⟩ := h
      obtain ⟨mid, hmid, h⟩ := h
      cases o1 with
      | none =>
        ok_simp hmid
        subst mid
        obtain ⟨st2, hemit, hs'⟩ := h
        exact .insertNone p number st1 st2 ho hins hemit hs'.symm
      | some row =>
        ok_simp hmid
        obtain ⟨o2, hmid⟩ := hmid
        obtain ⟨gmb, hgm, hmid⟩ := hmid
        cases o2 with
        | none =>
          ok_simp hmid
          obtain ⟨table, htable, hmid⟩ := hmid
          subst table
          subst mid
          obtain ⟨st2, hemit, hs'⟩ := h
          exact .inserted p number row st1 st2 none gmb ho hins hgm hemit hs'.symm
        | some ex =>
          ok_simp hmid
          obtain ⟨table, htable, hmid⟩ := hmid
          subst table
          subst mid
          obtain ⟨st2, hemit, hs'⟩ := h
          exact .inserted p number row st1 st2 (some ex) gmb ho hins hgm hemit hs'.symm
  · intro h
    unfold rules.Http1.server_rejected
    cases h with
    | overrun p r1 ho hend hs' =>
      cases p with | mk reason status rh oc s1_sl asked safe idem req info o rr hreason hst hrh hoct hpart hmf hreq hinfo hrr =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.modern_eq; have h8 := hinfo.safe_eq; have h9 := hinfo.idempotent_eq
      have h10 := hinfo.continue_due_eq; have h11 := hinfo.sent100_eq; have h12 := hinfo.expects_eq
      cases info; cases ‹connection.RequestTraits›; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at hrr
      subst ho
      simp [hreason, hst, hrh, hoct, hpart, hmf, hreq, hrr, hend, hs']
    | insertNone p number st1 st2 ho hins hemit hs' =>
      cases p with | mk reason status rh oc s1_sl asked safe idem req info o rr hreason hst hrh hoct hpart hmf hreq hinfo hrr =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.modern_eq; have h8 := hinfo.safe_eq; have h9 := hinfo.idempotent_eq
      have h10 := hinfo.continue_due_eq; have h11 := hinfo.sent100_eq; have h12 := hinfo.expects_eq
      cases info; cases ‹connection.RequestTraits›; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at hrr
      subst ho
      simp [hreason, hst, hrh, hoct, hpart, hmf, hreq, hrr, hins, hemit, hs']
    | inserted p number row st1 st2 o2 gmb ho hins hgm hemit hs' =>
      cases p with | mk reason status rh oc s1_sl asked safe idem req info o rr hreason hst hrh hoct hpart hmf hreq hinfo hrr =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.modern_eq; have h8 := hinfo.safe_eq; have h9 := hinfo.idempotent_eq
      have h10 := hinfo.continue_due_eq; have h11 := hinfo.sent100_eq; have h12 := hinfo.expects_eq
      cases info; cases ‹connection.RequestTraits›; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at hrr
      subst ho
      cases o2 <;> dsimp only [Option.elim] at hemit <;>
        simp [hreason, hst, hrh, hoct, hpart, hmf, hreq, hrr, hins, hgm, hemit, hs']

/-- Witness data extracted from `rules.Http1.server_rejected`. -/
structure ServerRejectedData (PENDING : Usize) where
  reason : fictionet_engine_http1.Error
  status : U16
  info : connection.Info
  o : Option U64
  rr : connection.Rules PENDING

/-- Postcondition of the `get_mut` update in `server_rejected` after `insert` returns `some row`. -/
structure ServerRejGetMut (s_ins s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (row : Usize) (asked : fictionet_proto_http1.http1.head.Asked) where
  o2 : Option (Exchange H)
  gmb : Option (Exchange H) → fictionet_core.table.Table U64 (Exchange H) PENDING
  req : RequestFacts
  get_mut : fictionet_core.table.Table.get_mut s_ins.exchanges row = ok (o2, gmb)
  asks : ∃ safe idem, rules.method_facts (alloc.vec.Vec.deref req.method) = ok (asked, safe, idem)
  eq : s' = { s_ins with
    exchanges := o2.elim (gmb none) (fun ex => gmb (some { ex with request := req })) }

/-- Pure postcondition of `rules.Http1.server_rejected` when `receive_request` returns `some number`. -/
structure ServerRejectedSomeTail (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (rr : connection.Rules PENDING) (number : U64) (asked : fictionet_proto_http1.http1.head.Asked)
    (status : U16) (reason : fictionet_engine_http1.Error) where
  o1 : Option Usize
  s_ins : Http1 B H K C HEAD LINES PENDING USER WIRE
  s_before : Http1 B H K C HEAD LINES PENDING USER WIRE
  s_emit : Http1 B H K C HEAD LINES PENDING USER WIRE
  insert_call : rules.Http1.insert aR aM cB hH kK cC { s with rules := rr } number none = ok (o1, s_ins)
  on_none : o1 = none → s_before = s_ins
  on_some : ∀ row, o1 = some row → Nonempty (ServerRejGetMut s_ins s_before row asked)
  emit_call : rules.Http1.emit aR aM cB hH kK cC s_before
    (.RequestRejected number status reason) = ok s_emit
  eq : s' = { s_emit with read := .Discard }

theorem ServerRejectedSomeTail.emitted
    {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    {rr : connection.Rules PENDING} {number : U64} {asked} {status : U16} {reason : fictionet_engine_http1.Error}
    (t : ServerRejectedSomeTail aR aM cB hH kK cC s s' rr number asked status reason) :
    SameCore { t.s_before with read := .Discard } s' ∧
      ∃ es, Pushed t.s_before.user s'.user es ∧
        (es = [] ∨ es = [.RequestRejected number status reason]) := by
  obtain ⟨sc, hp⟩ := emit_core aR aM cB hH kK cC _ _ _ t.emit_call
  have framed : SameCore { t.s_before with read := .Discard } { t.s_emit with read := .Discard } := by
    cases sc
    constructor <;> first | assumption | rfl
  have user_eq := congrArg Http1.user t.eq
  change s'.user = t.s_emit.user at user_eq
  refine ⟨Eq.mpr (congrArg (SameCore { t.s_before with read := .Discard }) t.eq) framed, ?_⟩
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨_, user_eq.symm ▸ h, Or.inr rfl⟩
  · exact ⟨[], user_eq.symm ▸ h, Or.inl rfl⟩

/-- Full pure effect postcondition of `rules.Http1.server_rejected`. -/
structure ServerRejectedFullPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (err : fictionet_proto_http1.http1.head.RequestError)
    (d : ServerRejectedData PENDING) : Prop where
  reason : rules.error_for err = ok d.reason
  err_status : rules.error_status d.reason = ok d.status
  received_eq : d.info.received = true
  info_error : d.info.error = some (d.reason, d.status)
  info_work : d.info.work = connection.Work.Waiting
  info_sent100 : d.info.expect.sent100 = false
  info_close : d.info.close = true
  info_due : d.info.expect.continue_due = false
  receive_req : connection.Rules.receive_request s.rules d.info = ok (d.o, d.rr)
  on_none : d.o = none →
    ∃ r_end, connection.Rules.end_requests d.rr = ok r_end ∧
      s' = { s with read := .Discard, rules := r_end, overrun := true }
  on_some : ∀ number, d.o = some number →
    Nonempty (ServerRejectedSomeTail aR aM cB hH kK cC s s' d.rr number d.info.asked d.status d.reason)

private def rejDataOfPrefix (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (err : fictionet_proto_http1.http1.head.RequestError)
    (p : ServerRejectedPrefix aR aM cB hH kK cC s err) : ServerRejectedData PENDING :=
  { reason := p.reason, status := p.status, info := p.info, o := p.o, rr := p.rr }

theorem server_rejected_full_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (err : fictionet_proto_http1.http1.head.RequestError)
    (h : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok s') :
    ∃ d : ServerRejectedData PENDING,
      ServerRejectedFullPost aR aM cB hH kK cC s s' err d := by
  cases (server_rejected_iff aR aM cB hH kK cC s s' err).mp h with
  | overrun p r1 ho hend hs' =>
    refine ⟨rejDataOfPrefix aR aM cB hH kK cC s err p, {
      received_eq := p.hinfo.received_eq
      reason := p.hreason, err_status := p.hst, info_error := p.hinfo.error_eq, info_work := p.hinfo.work_eq
      info_sent100 := p.hinfo.sent100_eq, info_close := p.hinfo.close_eq
      info_due := p.hinfo.continue_due_eq, receive_req := p.hrr
      on_none := fun _ => ⟨r1, hend, hs'⟩
      on_some := fun _ h' => by dsimp only [rejDataOfPrefix] at h'; rw [ho] at h'; cases h'
    }⟩
  | insertNone p number s1 s2 ho hins hemit hs' =>
    refine ⟨rejDataOfPrefix aR aM cB hH kK cC s err p, {
      received_eq := p.hinfo.received_eq
      reason := p.hreason, err_status := p.hst, info_error := p.hinfo.error_eq, info_work := p.hinfo.work_eq
      info_sent100 := p.hinfo.sent100_eq, info_close := p.hinfo.close_eq
      info_due := p.hinfo.continue_due_eq, receive_req := p.hrr
      on_none := fun h' => by dsimp only [rejDataOfPrefix] at h'; rw [ho] at h'; cases h'
      on_some := fun num h' => by
        dsimp only [rejDataOfPrefix] at h'; rw [ho] at h'; simp only [Option.some.injEq] at h'; subst h'
        exact ⟨{ o1 := none, s_ins := s1, s_before := s1, s_emit := s2,
                 insert_call := hins, emit_call := hemit, eq := hs',
                 on_none := fun _ => rfl,
                 on_some := fun _ h'' => by cases h'' }⟩
    }⟩
  | inserted p number row s1 s2 o2 gmb ho hins hgm hemit hs' =>
    refine ⟨rejDataOfPrefix aR aM cB hH kK cC s err p, {
      received_eq := p.hinfo.received_eq
      reason := p.hreason, err_status := p.hst, info_error := p.hinfo.error_eq, info_work := p.hinfo.work_eq
      info_sent100 := p.hinfo.sent100_eq, info_close := p.hinfo.close_eq
      info_due := p.hinfo.continue_due_eq, receive_req := p.hrr
      on_none := fun h' => by dsimp only [rejDataOfPrefix] at h'; rw [ho] at h'; cases h'
      on_some := fun num h' => by
        dsimp only [rejDataOfPrefix] at h'; rw [ho] at h'; simp only [Option.some.injEq] at h'; subst h'
        exact ⟨{ o1 := some row, s_ins := s1, s_before := _, s_emit := s2,
                 insert_call := hins, emit_call := hemit, eq := hs',
                 on_none := (fun h'' => by cases h''),
                 on_some := fun rw' h'' => by
                   simp only [Option.some.injEq] at h''; subst h''
                   exact ⟨{ o2 := o2, gmb := gmb, req := p.req, get_mut := hgm, asks := p.asks, eq := rfl }⟩ }⟩
    }⟩

theorem server_rejected_stopped {s s' : Http1 B H K C HEAD LINES PENDING USER WIRE}
    (hsr : s.rules.stop_requests = true)
    (err : fictionet_proto_http1.http1.head.RequestError)
    (h : rules.Http1.server_rejected aR aM cB hH kK cC s err = ok s') :
    SameCore { s with read := .Discard } s' ∧ s'.user = s.user := by
  obtain ⟨d, hp⟩ := server_rejected_full_effect aR aM cB hH kK cC s s' err h
  obtain ⟨ho, hrr⟩ := Http1EngineRules.receive_request_stopped s.rules d.rr d.info d.o hsr hp.receive_req
  obtain ⟨r1, hr1, hs'⟩ := hp.on_none ho
  rw [hrr, Http1EngineRules.rules_end_requests_eq, ok_eq_ok] at hr1
  have hr1e : r1 = s.rules := by
    rw [← hr1]; cases hr0 : s.rules; rw [hr0] at hsr; simp only at hsr; subst hsr; rfl
  subst hr1e; subst hs'
  exact ⟨{ server := rfl, config := rfl, rules := rfl, read := rfl, write := rfl,
           connection := rfl, decoder := rfl, reading := rfl, segment := rfl,
           carry := rfl, below := rfl, exchanges := rfl, oldest := rfl, handoff := rfl }, rfl⟩

end ServerRejectedEffect

end Http1EngineRuns
