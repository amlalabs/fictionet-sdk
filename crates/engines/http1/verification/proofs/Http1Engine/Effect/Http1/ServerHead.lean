module
public import Http1Engine.Effect.Proto.DecoderHead
public import Http1Engine.Effect.Rules.AfterRequest
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Emit
public import Http1Engine.Effect.Http1.Insert
public import Http1Engine.Effect.Http1.ExposeRequestFields
public import Http1Engine.Effect.Http1.ReceivedRequest
import all FictionetEngineHttp1.Groups.rules_Http1_server_head
@[expose] public section

/-! # Effect lemma for `rules.Http1.server_head` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok Pushed)

namespace Http1EngineRuns

set_option autoImplicit false

section ServerHeadEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Pure predicate checking whether a request form is `Absolute`. -/
def formIsAbsolute : fictionet_proto_http1.http1.start.Form → Bool
  | .Absolute => true
  | _ => false

/-- Field-wise specification of the `connection.Info` built by `server_head`. -/
structure ServerHeadInfoPost (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (asked : fictionet_proto_http1.http1.head.Asked) (safe idem modern empty : Bool)
    (info : connection.Info) : Prop where
  asked_eq : info.asked = asked
  close_eq : info.close = s.decoder.request.close
  received_eq : info.received = empty
  work_eq : info.work = connection.Work.Waiting
  upgrade_eq : info.upgrade = s.decoder.request.connection_upgrade
  error_eq : info.error = none
  modern_eq : info.traits.modern = modern
  safe_eq : info.traits.safe = safe
  idempotent_eq : info.traits.idempotent = idem
  continue_due_eq : info.expect.continue_due = (modern && s.decoder.request.expect_continue && !empty)
  sent100_eq : info.expect.sent100 = false
  expects_eq : info.expect.expects = s.decoder.request.expect_continue

/-- Pure check for `Asked.Connect`. -/
def askedIsConnect : fictionet_proto_http1.http1.head.Asked → Bool
  | .Connect => true
  | _ => false

/-- Field-wise specification of the `Receiving` state installed by `server_head` for a body. -/
structure ServerHeadRecvPost (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (asked : fictionet_proto_http1.http1.head.Asked) (rd : Receiving) : Prop where
  number_eq : rd.number = number
  close_eq : rd.close = s.decoder.request.close
  to_close_eq : rd.to_close = false
  discard_eq : rd.discard = false
  connect_eq : rd.after.connect = askedIsConnect asked
  close_after_eq : rd.after.close_after = false
  explicit_eq : rd.after.explicit = false

/-- Prefix data shared by all branches of `rules.Http1.server_head`. -/
structure ServerHeadPrefix (s : Http1 B H K C HEAD LINES PENDING USER WIRE) where
  oc : Slice U8
  s1 : Slice U8
  asked : fictionet_proto_http1.http1.head.Asked
  safe : Bool
  idem : Bool
  modern : Bool
  empty : Bool
  info : connection.Info
  o : Option U64
  rr : connection.Rules PENDING
  hoct : Http1.octets aR aM cB hH kK cC s = ok oc
  hpart : fields.part oc s.decoder.request.method.start s.decoder.request.method.end = ok s1
  hmf : rules.method_facts s1 = ok (asked, safe, idem)
  hmod : fictionet_proto_http1.http1.start.Version.at_least_11 s.decoder.request.version = ok modern
  hemp : rules.empty_body s.decoder.request.kind = ok empty
  hinfo : ServerHeadInfoPost s asked safe idem modern empty info
  hrr : connection.Rules.receive_request s.rules info = ok (o, rr)

/-- Exact branch relation for `rules.Http1.server_head`. -/
inductive ServerHeadRun (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | overrun
      (p : ServerHeadPrefix aR aM cB hH kK cC s)
      (ho : p.o = none)
      (hs' : s' = { s with rules := p.rr, overrun := true })
  | insertNone
      (p : ServerHeadPrefix aR aM cB hH kK cC s) (number : U64)
      (ho : p.o = some number)
      (hins : rules.Http1.insert aR aM cB hH kK cC { s with rules := p.rr } number none = ok (none, s'))
  | accepted
      (p : ServerHeadPrefix aR aM cB hH kK cC s) (number : U64) (row : Usize)
      (s1 s2 s3 s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (req : RequestFacts) (o2 : Option (Exchange H))
      (gmb : Option (Exchange H) → fictionet_core.table.Table U64 (Exchange H) PENDING)
      (r1 : Read)
      (ho : p.o = some number)
      (hins : rules.Http1.insert aR aM cB hH kK cC { s with rules := p.rr } number none = ok (some row, s1))
      (hreq : rules.Http1.received_request aR aM cB hH kK cC s1 = ok req)
      (hgm : fictionet_core.table.Table.get_mut s1.exchanges row = ok (o2, gmb))
      (hexp : rules.Http1.expose_request_fields aR aM cB hH kK cC
        { s1 with exchanges := o2.elim (gmb none) (fun ex => gmb (some { ex with request := req })) }
        (formIsAbsolute s.decoder.request.form) = ok s2)
      (hr1 : (p.empty = true ∧ rules.after_request s.decoder.request.close (askedIsConnect p.asked) = ok r1) ∨
        (p.empty = false ∧ ∃ rd : Receiving, ServerHeadRecvPost s number p.asked rd ∧ r1 = .Body rd))
      (hact : rules.Http1.active aR aM cB hH kK cC
        { s2 with read := r1,
                  connection := { s2.connection with peer11 := s2.connection.peer11 || p.modern } } = ok s3)
      (he1 : rules.Http1.emit aR aM cB hH kK cC s3 (Event.RequestHead number) = ok s4)
      (he2 : (if p.empty then rules.Http1.emit aR aM cB hH kK cC s4 (Event.EndMessage number 0#usize)
        else ok s4) = ok s')

private theorem continue_due_eq (modern ec empty : Bool) :
    (if modern = true then if ec = true then ok (decide ¬empty = true) else ok false else ok false) =
    ok (modern && ec && !empty) := by
  cases modern <;> cases ec <;> cases empty <;> rfl

/-- Exact two-way effect lemma for `rules.Http1.server_head`. -/
theorem server_head_iff (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.server_head aR aM cB hH kK cC s = ok s' ↔
    ServerHeadRun aR aM cB hH kK cC s s' := by
  constructor
  · intro h
    unfold rules.Http1.server_head at h
    rw [decoder_request_head_eq, bind_ok] at h
    ok_simp h
    obtain ⟨oc, hoct, h⟩ := h
    obtain ⟨s1_sl, hpart, h⟩ := h
    obtain ⟨asked, h⟩ := h
    obtain ⟨safe, h⟩ := h
    obtain ⟨idem, hmf, h⟩ := h
    obtain ⟨modern, hmod, h⟩ := h
    obtain ⟨empty, hemp, h⟩ := h
    obtain ⟨conn, hconn, h⟩ := h
    have hce : conn = askedIsConnect asked := by
      unfold askedIsConnect
      cases asked <;> exact (ok_eq_ok.mp hconn).symm
    subst hce
    rw [continue_due_eq] at h
    obtain ⟨cd, hcd, h⟩ := h
    rw [ok_eq_ok] at hcd; subst hcd
    obtain ⟨o, h⟩ := h
    obtain ⟨rr, hrr, h⟩ := h
    let p : ServerHeadPrefix aR aM cB hH kK cC s :=
      { oc := oc, s1 := s1_sl, asked := asked, safe := safe, idem := idem, modern := modern,
        empty := empty, info := _, o := o, rr := rr, hoct := hoct, hpart := hpart, hmf := hmf,
        hmod := hmod, hemp := hemp,
        hinfo := { asked_eq := rfl, close_eq := rfl, received_eq := rfl, work_eq := rfl
                   upgrade_eq := rfl, error_eq := rfl, modern_eq := rfl, safe_eq := rfl
                   idempotent_eq := rfl, continue_due_eq := rfl, sent100_eq := rfl, expects_eq := rfl }
        hrr := hrr }
    cases ho : o with
    | none => rw [ho] at h; ok_simp h; exact .overrun p ho h.symm
    | some number =>
      rw [ho] at h; ok_simp h
      obtain ⟨o1, h⟩ := h
      obtain ⟨st1, hins, h⟩ := h
      cases o1 with
      | none => ok_simp h; subst h; exact .insertNone p number ho hins
      | some row =>
        ok_simp h
        obtain ⟨req, hreq, h⟩ := h
        obtain ⟨o2, h⟩ := h
        obtain ⟨gmb, hgm, h⟩ := h
        obtain ⟨ex_upd, hex_upd, h⟩ := h
        have heu : ex_upd = o2.elim (gmb none) (fun ex => gmb (some { ex with request := req })) := by
          cases o2 <;> exact (ok_eq_ok.mp hex_upd).symm
        subst heu
        cases hf : s.decoder.request.form <;> (
          rw [hf] at h; ok_simp h
          obtain ⟨st2, hexp, h⟩ := h
          obtain ⟨r1, hr1, h⟩ := h
          obtain ⟨st3, hact, h⟩ := h
          obtain ⟨st4, he1, he2⟩ := h
          have hr1' : (p.empty = true ∧ rules.after_request s.decoder.request.close (askedIsConnect p.asked) = ok r1) ∨
            (p.empty = false ∧ ∃ rd : Receiving, ServerHeadRecvPost s number p.asked rd ∧ r1 = .Body rd) := by
            cases hem : empty
            · rw [hem] at hr1; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hr1
              exact Or.inr ⟨hem, _,
                { number_eq := rfl, close_eq := rfl, to_close_eq := rfl,
                  discard_eq := rfl, connect_eq := rfl, close_after_eq := rfl, explicit_eq := rfl },
                hr1.symm⟩
            · rw [hem] at hr1; simp only [↓reduceIte] at hr1
              exact Or.inl ⟨hem, hr1⟩
          exact .accepted p number row st1 st2 st3 st4 req o2 gmb r1 ho hins hreq hgm
            (by rw [hf]; exact hexp) hr1' hact he1 he2)
  · intro h
    unfold rules.Http1.server_head
    rw [decoder_request_head_eq, bind_ok]
    cases h with
    | overrun p ho hs' =>
      cases p with | mk oc s1_sl asked safe idem modern empty info o rr hoct hpart hmf hmod hemp hinfo hrr =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.modern_eq; have h8 := hinfo.safe_eq; have h9 := hinfo.idempotent_eq
      have h10 := hinfo.continue_due_eq; have h11 := hinfo.sent100_eq; have h12 := hinfo.expects_eq
      cases info; cases ‹connection.RequestTraits›; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at hrr
      subst ho
      rw [hoct]; simp only [bind_ok]; rw [hpart]; simp only [bind_ok]
      rw [hmf]; simp only [bind_ok, uncurry_apply_pair]
      rw [hmod]; simp only [bind_ok]; rw [hemp]; simp only [bind_ok]
      cases asked <;> (
        simp only [bind_ok, continue_due_eq]
        rw [hrr]; simp only [bind_ok, uncurry_apply_pair, hs'])
    | insertNone p number ho hins =>
      cases p with | mk oc s1_sl asked safe idem modern empty info o rr hoct hpart hmf hmod hemp hinfo hrr =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.modern_eq; have h8 := hinfo.safe_eq; have h9 := hinfo.idempotent_eq
      have h10 := hinfo.continue_due_eq; have h11 := hinfo.sent100_eq; have h12 := hinfo.expects_eq
      cases info; cases ‹connection.RequestTraits›; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at hrr
      subst ho
      rw [hoct]; simp only [bind_ok]; rw [hpart]; simp only [bind_ok]
      rw [hmf]; simp only [bind_ok, uncurry_apply_pair]
      rw [hmod]; simp only [bind_ok]; rw [hemp]; simp only [bind_ok]
      cases asked <;> (
        simp only [bind_ok, continue_due_eq]
        rw [hrr]; simp only [bind_ok, uncurry_apply_pair]
        rw [hins]; simp only [bind_ok, uncurry_apply_pair])
    | accepted p number row st1 st2 st3 st4 req o2 gmb r1 ho hins hreq hgm hexp hr1 hact he1 he2 =>
      cases p with | mk oc s1_sl asked safe idem modern empty info o rr hoct hpart hmf hmod hemp hinfo hrr =>
      have h1 := hinfo.asked_eq; have h2 := hinfo.close_eq; have h3 := hinfo.received_eq
      have h4 := hinfo.work_eq; have h5 := hinfo.upgrade_eq; have h6 := hinfo.error_eq
      have h7 := hinfo.modern_eq; have h8 := hinfo.safe_eq; have h9 := hinfo.idempotent_eq
      have h10 := hinfo.continue_due_eq; have h11 := hinfo.sent100_eq; have h12 := hinfo.expects_eq
      cases info; cases ‹connection.RequestTraits›; cases ‹connection.ExpectState›
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12] at hrr
      simp only at hact
      subst ho
      rw [hoct]; simp only [bind_ok]; rw [hpart]; simp only [bind_ok]
      rw [hmf]; simp only [bind_ok, uncurry_apply_pair]
      rw [hmod]; simp only [bind_ok]; rw [hemp]; simp only [bind_ok]
      cases asked <;> (
        simp only [bind_ok, continue_due_eq]
        rw [hrr]; simp only [bind_ok, uncurry_apply_pair]
        rw [hins]; simp only [bind_ok, uncurry_apply_pair]
        rw [hreq]; simp only [bind_ok]
        rw [hgm]; simp only [bind_ok, uncurry_apply_pair]
        cases o2 <;> (
          simp only [bind_ok]
          simp only [Option.elim] at hexp
          cases hf : s.decoder.request.form <;> (
            dsimp only
            simp only [hf, formIsAbsolute] at hexp
            rw [hexp]; simp only [bind_ok]
            rcases hr1 with ⟨hem, ha⟩ | ⟨hem, rd, hrd, hr1b⟩
            · simp only [askedIsConnect] at hem ha
              cases empty with
              | false => cases hem
              | true =>
                simp only [↓reduceIte] at he2 ⊢; rw [ha]; simp only [bind_ok]
                rw [hact]; simp only [bind_ok]; rw [he1]; simp only [bind_ok]; exact he2
            · simp only at hem
              have r1a := hrd.number_eq; have r2a := hrd.close_eq; have r3a := hrd.to_close_eq
              have r4a := hrd.discard_eq; have r5a := hrd.connect_eq; have r6a := hrd.close_after_eq
              have r7a := hrd.explicit_eq
              cases rd; cases ‹ReceiveBoundary›; simp only [askedIsConnect] at r1a r2a r3a r4a r5a r6a r7a
              simp only [r1a, r2a, r3a, r4a, r5a, r6a, r7a] at hr1b
              subst hr1b
              cases empty with
              | true => cases hem
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at he2 ⊢
                rw [hact]; simp only [bind_ok]; rw [he1]; simp only [bind_ok]; exact he2)))

/-- Witness data extracted from `rules.Http1.server_head`. -/
structure ServerHeadFullData (PENDING : Usize) where
  oc : Slice U8
  s1 : Slice U8
  asked : fictionet_proto_http1.http1.head.Asked
  safe : Bool
  idem : Bool
  modern : Bool
  empty : Bool
  connect : Bool
  info : connection.Info
  o : Option U64
  rr : connection.Rules PENDING

/-- Body reading state installed by `server_head` when the request has a non-empty body. -/
structure HeadBodyRead (s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (number : U64) (close : Bool) where
  rd : Receiving
  read_eq : s'.read = .Body rd
  number_eq : rd.number = number
  close_eq : rd.close = close
  to_close_eq : rd.to_close = false
  discard_eq : rd.discard = false

/-- Pure postcondition of `rules.Http1.server_head` when `insert` succeeds on row `row`. -/
structure ServerHeadRowTail (s s_ins s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (d : ServerHeadFullData PENDING) (number : U64) (row : Usize) where
  o2 : Option (Exchange H)
  gmb : Option (Exchange H) → fictionet_core.table.Table U64 (Exchange H) PENDING
  req : RequestFacts
  get_mut : fictionet_core.table.Table.get_mut s_ins.exchanges row = ok (o2, gmb)
  version_eq : req.version = s.decoder.request.version
  method_eq : alloc.vec.Vec.deref req.method = d.s1
  t_upd : fictionet_core.table.Table U64 (Exchange H) PENDING
  t_upd_eq : t_upd = o2.elim (gmb none) (fun ex => gmb (some { ex with request := req }))
  exchanges_eq : s'.exchanges = t_upd
  oldest_eq : s'.oldest = s_ins.oldest
  server : s'.server = s.server
  config : s'.config = s.config
  rules : s'.rules = d.rr
  write : s'.write = s.write
  connection : s'.connection = { s.connection with peer11 := s.connection.peer11 || d.modern }
  decoder : s'.decoder = s.decoder
  reading : s'.reading = s.reading
  segment : s'.segment = s.segment
  carry : s'.carry = s.carry
  below : s'.below = s.below
  handoff : s'.pending_handoff = s.pending_handoff
  read_empty : d.empty = true → Http1EngineRules.AfterRequestOutcome s.decoder.request.close d.connect s'.read
  read_body : d.empty = false → Nonempty (HeadBodyRead s' number s.decoder.request.close)
  es1 : List (Event B)
  es2 : List (Event B)
  s4_user : fictionet_core.queue.Queue (Event B) USER
  push1 : Pushed s.user s4_user es1
  push2 : Pushed s4_user s'.user es2
  es1_cases : (s.user.len.val < USER.val ∧ es1 = [Event.RequestHead number]) ∨
    (USER.val ≤ s.user.len.val ∧ es1 = [])
  es2_cases : (d.empty = true ∧ ((s4_user.len.val < USER.val ∧ es2 = [Event.EndMessage number 0#usize]) ∨
      (USER.val ≤ s4_user.len.val ∧ es2 = []))) ∨
    (d.empty = false ∧ es2 = [])

/-- Pure postcondition of `rules.Http1.server_head` when `receive_request` returns `some number`. -/
structure ServerHeadSomeTail (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (d : ServerHeadFullData PENDING) (number : U64) where
  o1 : Option Usize
  s_ins : Http1 B H K C HEAD LINES PENDING USER WIRE
  insert_call : rules.Http1.insert aR aM cB hH kK cC { s with rules := d.rr } number none = ok (o1, s_ins)
  on_none : o1 = none → s' = s_ins
  on_some : ∀ row, o1 = some row →
    Nonempty (ServerHeadRowTail s s_ins s' d number row)

/-- Full pure effect postcondition of `rules.Http1.server_head`. -/
structure ServerHeadFullPost (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (d : ServerHeadFullData PENDING) : Prop where
  octets : Http1.octets aR aM cB hH kK cC s = ok d.oc
  method_part : fields.part d.oc s.decoder.request.method.start s.decoder.request.method.end = ok d.s1
  method_facts : rules.method_facts d.s1 = ok (d.asked, d.safe, d.idem)
  at_least_11 : fictionet_proto_http1.http1.start.Version.at_least_11 s.decoder.request.version =
    ok d.modern
  empty_body : rules.empty_body s.decoder.request.kind = ok d.empty
  receive_req : connection.Rules.receive_request s.rules d.info = ok (d.o, d.rr)
  asked_eq : d.info.asked = d.asked
  safe_eq : d.info.traits.safe = d.safe
  modern_eq : d.info.traits.modern = d.modern
  close_eq : d.info.close = s.decoder.request.close
  received_eq : d.info.received = d.empty
  error_eq : d.info.error = none
  work_eq : d.info.work = connection.Work.Waiting
  sent100_eq : d.info.expect.sent100 = false
  expects_eq : d.info.expect.expects = s.decoder.request.expect_continue
  upgrade_eq : d.info.upgrade = s.decoder.request.connection_upgrade
  due_iff : d.info.expect.continue_due = true ↔
    (d.info.traits.modern = true ∧ s.decoder.request.expect_continue = true ∧ d.empty = false)
  rules_after_eq :
    (d.o = none → s' = { s with rules := d.rr, overrun := true }) ∧
    (∀ number, d.o = some number →
      Nonempty (ServerHeadSomeTail aR aM cB hH kK cC s s' d number))

private def dataOfPrefix (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (p : ServerHeadPrefix aR aM cB hH kK cC s) : ServerHeadFullData PENDING :=
  { oc := p.oc, s1 := p.s1, asked := p.asked, safe := p.safe, idem := p.idem,
    modern := p.modern, empty := p.empty,
    connect := match p.asked with | .Connect => true | _ => false,
    info := p.info, o := p.o, rr := p.rr }

theorem server_head_full_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.server_head aR aM cB hH kK cC s = ok s') :
    ∃ d : ServerHeadFullData PENDING,
      ServerHeadFullPost aR aM cB hH kK cC s s' d := by
  have hdue : ∀ (m ec em : Bool), (m && ec && !em) = true ↔ (m = true ∧ ec = true ∧ em = false) := by
    intro m ec em; cases m <;> cases ec <;> cases em <;> simp
  cases (server_head_iff aR aM cB hH kK cC s s').mp h with
  | overrun p ho hs' =>
    refine ⟨dataOfPrefix aR aM cB hH kK cC s p, {
      octets := p.hoct, method_part := p.hpart, method_facts := p.hmf, at_least_11 := p.hmod
      empty_body := p.hemp, receive_req := p.hrr
      asked_eq := p.hinfo.asked_eq, safe_eq := p.hinfo.safe_eq, modern_eq := p.hinfo.modern_eq
      received_eq := p.hinfo.received_eq
      close_eq := p.hinfo.close_eq, error_eq := p.hinfo.error_eq, work_eq := p.hinfo.work_eq
      sent100_eq := p.hinfo.sent100_eq, expects_eq := p.hinfo.expects_eq, upgrade_eq := p.hinfo.upgrade_eq
      due_iff := by
        dsimp only [dataOfPrefix]; rw [p.hinfo.continue_due_eq, p.hinfo.modern_eq]
        exact hdue p.modern s.decoder.request.expect_continue p.empty
      rules_after_eq := ⟨fun _ => hs', fun _ h' => by dsimp only [dataOfPrefix] at h'; rw [ho] at h'; cases h'⟩
    }⟩
  | insertNone p number ho hins =>
    refine ⟨dataOfPrefix aR aM cB hH kK cC s p, {
      octets := p.hoct, method_part := p.hpart, method_facts := p.hmf, at_least_11 := p.hmod
      empty_body := p.hemp, receive_req := p.hrr
      asked_eq := p.hinfo.asked_eq, safe_eq := p.hinfo.safe_eq, modern_eq := p.hinfo.modern_eq
      received_eq := p.hinfo.received_eq
      close_eq := p.hinfo.close_eq, error_eq := p.hinfo.error_eq, work_eq := p.hinfo.work_eq
      sent100_eq := p.hinfo.sent100_eq, expects_eq := p.hinfo.expects_eq, upgrade_eq := p.hinfo.upgrade_eq
      due_iff := by
        dsimp only [dataOfPrefix]; rw [p.hinfo.continue_due_eq, p.hinfo.modern_eq]
        exact hdue p.modern s.decoder.request.expect_continue p.empty
      rules_after_eq := ⟨(fun h' => by dsimp only [dataOfPrefix] at h'; rw [ho] at h'; cases h'),
        (fun num h' => by
          dsimp only [dataOfPrefix] at h'; rw [ho] at h'; simp only [Option.some.injEq] at h'; subst h'
          exact ⟨{ o1 := none, s_ins := s', insert_call := hins, on_none := fun _ => rfl,
                   on_some := fun _ h'' => by cases h'' }⟩)⟩
    }⟩
  | accepted p number row s1 s2 s3 s4 req o2 gmb r1 ho hins hreq hgm hexp hr1 hact he1 he2 =>
    obtain ⟨hins_sc, hins_u⟩ :=
      http1_insert_sameCore aR aM cB hH kK cC { s with rules := p.rr } s1 number none (some row) hins
    obtain ⟨sc2, hu2⟩ := expose_request_fields_core aR aM cB hH kK cC _ _ s2 hexp
    obtain ⟨sc3, hu3⟩ := active_core aR aM cB hH kK cC _ s3 hact
    obtain ⟨sc4, hp4⟩ := emit_core aR aM cB hH kK cC s3 (Event.RequestHead number) s4 he1
    have hu30 : s3.user = s.user := hu3.trans (hu2.trans hins_u)
    have hfin : SameCore s4 s' ∧
        ∃ es2, Pushed s4.user s'.user es2 ∧
          ((p.empty = true ∧ ((s4.user.len.val < USER.val ∧ es2 = [Event.EndMessage number 0#usize]) ∨
              (USER.val ≤ s4.user.len.val ∧ es2 = []))) ∨
           (p.empty = false ∧ es2 = [])) := by
      cases hem : p.empty
      · simp only [hem, Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at he2; subst he2
        exact ⟨SameCore.refl _, [], Pushed.refl _, Or.inr ⟨rfl, rfl⟩⟩
      · simp only [hem, ↓reduceIte] at he2
        obtain ⟨sc5, hp5⟩ := emit_core aR aM cB hH kK cC s4 (Event.EndMessage number 0#usize) s' he2
        rcases hp5 with ⟨hlt5, hp5⟩ | ⟨hge5, hp5⟩
        · exact ⟨sc5, _, hp5, Or.inl ⟨rfl, Or.inl ⟨hlt5, rfl⟩⟩⟩
        · exact ⟨sc5, [], hp5, Or.inl ⟨rfl, Or.inr ⟨hge5, rfl⟩⟩⟩
    obtain ⟨sc5, es2, hp2, hes2⟩ := hfin
    have sc3' := sc4.trans sc5
    have h_es1 : ∃ es1, Pushed s.user s4.user es1 ∧
        ((s.user.len.val < USER.val ∧ es1 = [Event.RequestHead number]) ∨
         (USER.val ≤ s.user.len.val ∧ es1 = [])) := by
      rcases hp4 with ⟨hlt4, hp4⟩ | ⟨hge4, hp4⟩
      · exact ⟨_, hu30 ▸ hp4, Or.inl ⟨hu30 ▸ hlt4, rfl⟩⟩
      · exact ⟨[], hu30 ▸ hp4, Or.inr ⟨hu30 ▸ hge4, rfl⟩⟩
    obtain ⟨es1, hp1, hes1⟩ := h_es1
    refine ⟨dataOfPrefix aR aM cB hH kK cC s p, {
      octets := p.hoct, method_part := p.hpart, method_facts := p.hmf, at_least_11 := p.hmod
      empty_body := p.hemp, receive_req := p.hrr
      asked_eq := p.hinfo.asked_eq, safe_eq := p.hinfo.safe_eq, modern_eq := p.hinfo.modern_eq
      received_eq := p.hinfo.received_eq
      close_eq := p.hinfo.close_eq, error_eq := p.hinfo.error_eq, work_eq := p.hinfo.work_eq
      sent100_eq := p.hinfo.sent100_eq, expects_eq := p.hinfo.expects_eq, upgrade_eq := p.hinfo.upgrade_eq
      due_iff := by
        dsimp only [dataOfPrefix]; rw [p.hinfo.continue_due_eq, p.hinfo.modern_eq]
        exact hdue p.modern s.decoder.request.expect_continue p.empty
      rules_after_eq := ⟨(fun h' => by dsimp only [dataOfPrefix] at h'; rw [ho] at h'; cases h'),
        (fun num h' => by
          dsimp only [dataOfPrefix] at h'; rw [ho] at h'; simp only [Option.some.injEq] at h'; subst h'
          exact ⟨{
            o1 := some row, s_ins := s1, insert_call := hins
            on_none := (fun h'' => by cases h'')
            on_some := fun rw' h'' => by
              simp only [Option.some.injEq] at h''; subst h''
              exact ⟨{
                o2 := o2, gmb := gmb, req := req, get_mut := hgm
                version_eq := (received_request_version aR aM cB hH kK cC hreq).trans
                  (congrArg (·.request.version) hins_sc.decoder)
                method_eq := received_request_method aR aM cB hH kK cC hreq
                  ((http1_insert_octets aR aM cB hH kK cC hins).trans p.hoct)
                  (by rw [hins_sc.decoder]; exact p.hpart)
                t_upd := o2.elim (gmb none) (fun ex => gmb (some { ex with request := req }))
                t_upd_eq := rfl
                exchanges_eq := by rw [sc3'.exchanges, sc3.exchanges, sc2.exchanges]
                oldest_eq := by rw [sc3'.oldest, sc3.oldest, sc2.oldest]
                server := sc3'.server.trans (sc3.server.trans (sc2.server.trans hins_sc.server))
                config := sc3'.config.trans (sc3.config.trans (sc2.config.trans hins_sc.config))
                rules := sc3'.rules.trans (sc3.rules.trans (sc2.rules.trans hins_sc.rules))
                write := sc3'.write.trans (sc3.write.trans (sc2.write.trans hins_sc.write))
                connection := by
                  rw [sc3'.connection, sc3.connection]; dsimp only
                  rw [sc2.connection, hins_sc.connection]; rfl
                decoder := sc3'.decoder.trans (sc3.decoder.trans (sc2.decoder.trans hins_sc.decoder))
                reading := sc3'.reading.trans (sc3.reading.trans (sc2.reading.trans hins_sc.reading))
                segment := sc3'.segment.trans (sc3.segment.trans (sc2.segment.trans hins_sc.segment))
                carry := sc3'.carry.trans (sc3.carry.trans (sc2.carry.trans hins_sc.carry))
                below := sc3'.below.trans (sc3.below.trans (sc2.below.trans hins_sc.below))
                handoff := sc3'.handoff.trans (sc3.handoff.trans (sc2.handoff.trans hins_sc.handoff))
                read_empty := fun he => by
                  dsimp only [dataOfPrefix] at he ⊢
                  rcases hr1 with ⟨_, ha⟩ | ⟨hfalse, _⟩
                  · rw [sc3'.read, sc3.read]; exact Http1EngineRules.after_request_effect _ _ _ ha
                  · rw [he] at hfalse; cases hfalse
                read_body := fun he => by
                  dsimp only [dataOfPrefix] at he
                  rcases hr1 with ⟨htrue, _⟩ | ⟨_, rd, hrd, hr1b⟩
                  · rw [he] at htrue; cases htrue
                  · subst hr1b
                    exact ⟨{ rd := rd, read_eq := sc3'.read.trans sc3.read,
                             number_eq := hrd.number_eq, close_eq := hrd.close_eq,
                             to_close_eq := hrd.to_close_eq, discard_eq := hrd.discard_eq }⟩
                es1 := es1, es2 := es2, s4_user := s4.user
                push1 := hp1, push2 := hp2, es1_cases := hes1, es2_cases := hes2
              }⟩ }⟩)⟩
    }⟩

end ServerHeadEffect

end Http1EngineRuns
