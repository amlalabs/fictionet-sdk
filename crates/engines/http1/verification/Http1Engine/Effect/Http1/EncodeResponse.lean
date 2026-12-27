module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_ResponseMessage
@[expose] public section

/-! # Effect lemma for `rules.Http1.encode_response` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section EncodeResponseEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Tail of `rules.Http1.encode_response` once header lines are written. -/
inductive EncodeResponseTail (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (octets : Slice U8) (resp : rules.ResponseMessage) (closes : Bool)
    (as_mut_back : Slice U8 → B)
    (e0 : fictionet_proto_http1.http1.encoder.Encoder K LINES) (out0 : Slice U8)
    (res : Option (fictionet_core.byte_stream.octets.Octets B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noExchange
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok none)
      (hres : res = (none, { s with encoder := e0 }))
  | noRules
      (req : Exchange H)
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hold : connection.Rules.oldest s.rules = ok none)
      (hres : res = (none, { s with encoder := e0 }))
  | headErr
      (req : Exchange H) (ex : connection.Info)
      (date : Option (Array U8 29#usize)) (ctx : fictionet_proto_http1.http1.send.ServerSendCtx)
      (err : fictionet_proto_http1.http1.encoder.Refused)
      (e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES) (out3 : Slice U8)
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hold : connection.Rules.oldest s.rules = ok (some ex))
      (hdate : rules.Http1.date aR aM cB hH kK cC { s with encoder := e0 } = ok date)
      (hctx : rules.response_context req.request octets resp.context date closes ex.received = ok ctx)
      (hhead : fictionet_proto_http1.http1.encoder.Encoder.head kK e0 out0
        (fictionet_proto_http1.http1.send.SendContext.Response ctx) resp.kind =
        ok (.Err err, e2, out3))
      (hres : res = (none, { s with encoder := e2 }))
  | headOk
      (req : Exchange H) (ex : connection.Info)
      (date : Option (Array U8 29#usize)) (ctx : fictionet_proto_http1.http1.send.ServerSendCtx)
      (length : Usize) (e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES) (out3 : Slice U8)
      (bytes bytes1 : fictionet_core.piece.Piece B)
      (hget : fictionet_core.table.Table.get s.exchanges s.oldest = ok (some req))
      (hold : connection.Rules.oldest s.rules = ok (some ex))
      (hdate : rules.Http1.date aR aM cB hH kK cC { s with encoder := e0 } = ok date)
      (hctx : rules.response_context req.request octets resp.context date closes ex.received = ok ctx)
      (hhead : fictionet_proto_http1.http1.encoder.Encoder.head kK e0 out0
        (fictionet_proto_http1.http1.send.SendContext.Response ctx) resp.kind =
        ok (.Ok length, e2, out3))
      (hnew : fictionet_core.piece.Piece.new aR (as_mut_back out3) = ok bytes)
      (htrunc : fictionet_core.piece.Piece.truncate aR bytes length = ok bytes1)
      (hres : res = (some (fictionet_core.byte_stream.octets.Octets.Range bytes1),
        { s with encoder := e2 }))

/-- Exact branch relation for `rules.Http1.encode_response`. -/
inductive EncodeResponseRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (resp : rules.ResponseMessage) (room : B) (closes : Bool)
    (res : Option (fictionet_core.byte_stream.octets.Octets B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | linesFalse
      (octets out out1 out2 : Slice U8) (as_mut_back : Slice U8 → B) (reason : Slice U8)
      (started : core.result.Result Unit fictionet_proto_http1.http1.encoder.Refused)
      (e e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hoct : hH.octets head = ok octets)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (hreason : fields.part octets resp.reason.start resp.reason.end = ok reason)
      (hst : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out
        resp.version resp.status reason = ok (started, e, out1))
      (hwf : match started with
        | .Ok _ => rules.write_fields hH kK e out1 head = ok (false, e1, out2)
        | .Err _ => e1 = e ∧ out2 = out1)
      (hres : res = (none, { s with encoder := e1 }))
  | closeFieldErr
      (octets out out1 out2 out3 s1 s2 : Slice U8) (as_mut_back : Slice U8 → B) (reason : Slice U8)
      (u : Unit) (e e1 e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (f : fields.Facts) (err : fictionet_proto_http1.http1.encoder.Refused)
      (hoct : hH.octets head = ok octets)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (hreason : fields.part octets resp.reason.start resp.reason.end = ok reason)
      (hst : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out
        resp.version resp.status reason = ok (.Ok u, e, out1))
      (hwf : rules.write_fields hH kK e out1 head = ok (true, e1, out2))
      (hfacts : fields.facts_of hH head = ok f)
      (hneed : (closes && !f.connection.close) = true)
      (hs1 : lift (Array.to_slice (Array.make 10#usize
        [67#u8, 111#u8, 110#u8, 110#u8, 101#u8, 99#u8, 116#u8, 105#u8, 111#u8, 110#u8])) = ok s1)
      (hs2 : lift (Array.to_slice (Array.make 5#usize
        [99#u8, 108#u8, 111#u8, 115#u8, 101#u8])) = ok s2)
      (hfld : fictionet_proto_http1.http1.encoder.Encoder.field kK e1 out2 s1 s2 =
        ok (.Err err, e2, out3))
      (hres : res = (none, { s with encoder := e2 }))
  | closeFieldOk
      (octets out out1 out2 out3 s1 s2 : Slice U8) (as_mut_back : Slice U8 → B) (reason : Slice U8)
      (u u1 : Unit) (e e1 e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (f : fields.Facts)
      (hoct : hH.octets head = ok octets)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (hreason : fields.part octets resp.reason.start resp.reason.end = ok reason)
      (hst : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out
        resp.version resp.status reason = ok (.Ok u, e, out1))
      (hwf : rules.write_fields hH kK e out1 head = ok (true, e1, out2))
      (hfacts : fields.facts_of hH head = ok f)
      (hneed : (closes && !f.connection.close) = true)
      (hs1 : lift (Array.to_slice (Array.make 10#usize
        [67#u8, 111#u8, 110#u8, 110#u8, 101#u8, 99#u8, 116#u8, 105#u8, 111#u8, 110#u8])) = ok s1)
      (hs2 : lift (Array.to_slice (Array.make 5#usize
        [99#u8, 108#u8, 111#u8, 115#u8, 101#u8])) = ok s2)
      (hfld : fictionet_proto_http1.http1.encoder.Encoder.field kK e1 out2 s1 s2 =
        ok (.Ok u1, e2, out3))
      (htail : EncodeResponseTail aR aM cB hH kK cC s octets resp closes as_mut_back e2 out3 res)
  | noCloseField
      (octets out out1 out2 : Slice U8) (as_mut_back : Slice U8 → B) (reason : Slice U8)
      (u : Unit) (e e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (f : fields.Facts)
      (hoct : hH.octets head = ok octets)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (hreason : fields.part octets resp.reason.start resp.reason.end = ok reason)
      (hst : fictionet_proto_http1.http1.encoder.Encoder.status_line kK s.encoder out
        resp.version resp.status reason = ok (.Ok u, e, out1))
      (hwf : rules.write_fields hH kK e out1 head = ok (true, e1, out2))
      (hfacts : fields.facts_of hH head = ok f)
      (hneed : (closes && !f.connection.close) = false)
      (htail : EncodeResponseTail aR aM cB hH kK cC s octets resp closes as_mut_back e1 out2 res)

private theorem encode_response_tail_iff
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (octets : Slice U8) (resp : rules.ResponseMessage) (closes : Bool)
    (as_mut_back : Slice U8 → B)
    (e0 : fictionet_proto_http1.http1.encoder.Encoder K LINES) (out0 : Slice U8)
    (res : Option (fictionet_core.byte_stream.octets.Octets B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE) :
    (do
      let o ← fictionet_core.table.Table.get s.exchanges s.oldest
      match o with
      | none => ok (none, { s with encoder := e0 })
      | some request =>
        let o1 ← connection.Rules.oldest s.rules
        match o1 with
        | none => ok (none, { s with encoder := e0 })
        | some exchange =>
          let date ← rules.Http1.date aR aM cB hH kK cC { s with encoder := e0 }
          let ctx ← rules.response_context request.request octets resp.context date closes exchange.received
          let (r, e2, out3) ←
            fictionet_proto_http1.http1.encoder.Encoder.head kK e0 out0
              (fictionet_proto_http1.http1.send.SendContext.Response ctx) resp.kind
          match r with
          | .Ok length =>
            let room1 := as_mut_back out3
            let bytes ← fictionet_core.piece.Piece.new aR room1
            let bytes1 ← fictionet_core.piece.Piece.truncate aR bytes length
            ok (some (fictionet_core.byte_stream.octets.Octets.Range bytes1),
              { s with encoder := e2 })
          | .Err _ => ok (none, { s with encoder := e2 })) = ok res ↔
    EncodeResponseTail aR aM cB hH kK cC s octets resp closes as_mut_back e0 out0 res := by
  constructor
  · intro h
    ok_simp h
    obtain ⟨o, hget, h⟩ := h
    cases o with
    | none => ok_simp h; exact .noExchange hget h.symm
    | some req =>
      ok_simp h
      obtain ⟨o1, hold, h⟩ := h
      cases o1 with
      | none => ok_simp h; exact .noRules req hget hold h.symm
      | some ex =>
        ok_simp h
        obtain ⟨date, hdate, h⟩ := h
        obtain ⟨ctx, hctx, h⟩ := h
        obtain ⟨r, h⟩ := h
        obtain ⟨e2, h⟩ := h
        obtain ⟨out3, hhead, h⟩ := h
        cases r with
        | Err err => ok_simp h; exact .headErr req ex date ctx err e2 out3 hget hold hdate hctx hhead h.symm
        | Ok len =>
          ok_simp h
          obtain ⟨bytes, hnew, h⟩ := h
          obtain ⟨bytes1, htrunc, h⟩ := h
          exact .headOk req ex date ctx len e2 out3 bytes bytes1 hget hold hdate hctx hhead hnew htrunc h.symm
  · intro h
    cases h with
    | noExchange hget hres => rw [hget]; simp [hres]
    | noRules req hget hold hres => rw [hget]; simp only [bind_ok]; rw [hold]; simp [hres]
    | headErr req ex date ctx err e2 out3 hget hold hdate hctx hhead hres =>
      rw [hget]; simp only [bind_ok]; rw [hold]; simp only [bind_ok]
      rw [hdate]; simp only [bind_ok]; rw [hctx]; simp only [bind_ok]; rw [hhead]; simp [hres]
    | headOk req ex date ctx len e2 out3 bytes bytes1 hget hold hdate hctx hhead hnew htrunc hres =>
      simp [hget, hold, hdate, hctx, hhead, hnew, htrunc, hres]

/-- Exact two-way effect lemma for `rules.Http1.encode_response`. -/
theorem encode_response_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (resp : rules.ResponseMessage) (room : B) (closes : Bool)
    (res : Option (fictionet_core.byte_stream.octets.Octets B) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.encode_response aR aM cB hH kK cC s head resp room closes = ok res ↔
    EncodeResponseRun aR aM cB hH kK cC s head resp room closes res := by
  constructor
  · intro h
    unfold rules.Http1.encode_response at h
    ok_simp h
    obtain ⟨octets, hoct, h⟩ := h
    obtain ⟨out, h⟩ := h
    obtain ⟨as_mut_back, hmut, h⟩ := h
    obtain ⟨reason, hreason, h⟩ := h
    obtain ⟨started, h⟩ := h
    obtain ⟨e, h⟩ := h
    obtain ⟨out1, hst, h⟩ := h
    cases started with
    | Err err =>
      ok_simp h
      obtain ⟨e1, h⟩ := h
      obtain ⟨out2, h⟩ := h
      obtain ⟨lines, heq, h⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .linesFalse octets out out1 out1 as_mut_back reason (.Err err) e e hoct hmut hreason hst
        ⟨rfl, rfl⟩ h.symm
    | Ok u =>
      ok_simp h
      obtain ⟨e1, h⟩ := h
      obtain ⟨out2, h⟩ := h
      obtain ⟨lines, hwf, h⟩ := h
      obtain ⟨lines1, hwf⟩ := hwf
      obtain ⟨e1', hwf⟩ := hwf
      obtain ⟨out2', hwf, heq⟩ := hwf
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      cases lines1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
        exact .linesFalse octets out out1 out2' as_mut_back reason (.Ok u) e e1' hoct hmut hreason hst
          hwf h.symm
      | true =>
        simp only [↓reduceIte] at h
        ok_simp h
        obtain ⟨f, hfacts, h⟩ := h
        have hneed_eq : (closes && decide (¬ f.connection.close = true)) = (closes && !f.connection.close) := by
          cases closes <;> cases f.connection.close <;> rfl
        rw [hneed_eq] at h
        cases hneed : (closes && !f.connection.close) with
        | true =>
          simp only [hneed, ↓reduceIte] at h
          ok_simp h
          obtain ⟨s1, hs1, h⟩ := h
          obtain ⟨s2, hs2, h⟩ := h
          obtain ⟨r, h⟩ := h
          obtain ⟨e2, h⟩ := h
          obtain ⟨out3, hfld, h⟩ := h
          cases r with
          | Err err =>
            ok_simp h
            exact .closeFieldErr octets out out1 out2' out3 s1 s2 as_mut_back reason u e e1' e2 f err
              hoct hmut hreason hst hwf hfacts hneed hs1 hs2 hfld h.symm
          | Ok u1 =>
            have ht := (encode_response_tail_iff aR aM cB hH kK cC s octets resp closes as_mut_back e2 out3 res).mp h
            exact .closeFieldOk octets out out1 out2' out3 s1 s2 as_mut_back reason u u1 e e1' e2 f
              hoct hmut hreason hst hwf hfacts hneed hs1 hs2 hfld ht
        | false =>
          simp only [hneed, Bool.false_eq_true, ↓reduceIte] at h
          have ht := (encode_response_tail_iff aR aM cB hH kK cC s octets resp closes as_mut_back e1' out2' res).mp h
          exact .noCloseField octets out out1 out2' as_mut_back reason u e e1' f
            hoct hmut hreason hst hwf hfacts hneed ht
  · intro h
    unfold rules.Http1.encode_response
    cases h with
    | linesFalse octets out out1 out2 as_mut_back reason started e e1 hoct hmut hreason hst hwf hres =>
      cases started with
      | Ok u => simp [hoct, hmut, hreason, hst, hwf, hres]
      | Err err => obtain ⟨rfl, rfl⟩ := hwf; simp [hoct, hmut, hreason, hst, hres]
    | closeFieldErr octets out out1 out2 out3 s1 s2 as_mut_back reason u e e1 e2 f err
        hoct hmut hreason hst hwf hfacts hneed hs1 hs2 hfld hres =>
      have hcl : closes = true := by cases closes <;> simp at hneed ⊢
      have hfc : f.connection.close = false := by cases h0 : f.connection.close <;> simp [hcl, h0] at hneed ⊢
      simp [hoct, hmut, hreason, hst, hwf, hfacts, hcl, hfc, hs1, hs2, hfld, hres]
    | closeFieldOk octets out out1 out2 out3 s1 s2 as_mut_back reason u u1 e e1 e2 f
        hoct hmut hreason hst hwf hfacts hneed hs1 hs2 hfld htail =>
      have hcl : closes = true := by cases closes <;> simp at hneed ⊢
      have hfc : f.connection.close = false := by cases h0 : f.connection.close <;> simp [hcl, h0] at hneed ⊢
      simp [hoct, hmut, hreason, hst, hwf, hfacts, hcl, hfc, hs1, hs2, hfld]
      rw [← hcl]
      exact (encode_response_tail_iff aR aM cB hH kK cC s octets resp closes as_mut_back e2 out3 res).mpr htail
    | noCloseField octets out out1 out2 as_mut_back reason u e e1 f
        hoct hmut hreason hst hwf hfacts hneed htail =>
      cases closes with
      | false =>
        simp [hoct, hmut, hreason, hst, hwf, hfacts]
        exact (encode_response_tail_iff aR aM cB hH kK cC s octets resp false as_mut_back e1 out2 res).mpr htail
      | true =>
        have hfc : f.connection.close = true := by simpa using hneed
        simp [hoct, hmut, hreason, hst, hwf, hfacts, hfc]
        exact (encode_response_tail_iff aR aM cB hH kK cC s octets resp true as_mut_back e1 out2 res).mpr htail

theorem encode_response_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (resp : rules.ResponseMessage) (room : B) (cl : Bool) :
    Ok (rules.Http1.encode_response aR aM cB hH kK cC s head resp room cl) fun p =>
      SameCore s p.2 ∧ p.2.user = s.user := by
  intro p h
  have hr := (encode_response_iff aR aM cB hH kK cC s head resp room cl p).mp h
  cases hr with
  | linesFalse _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
  | closeFieldErr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres =>
    rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
  | closeFieldOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htail =>
    cases htail with
    | noExchange _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
    | noRules _ _ _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
    | headErr _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
    | headOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
  | noCloseField _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htail =>
    cases htail with
    | noExchange _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
    | noRules _ _ _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
    | headErr _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩
    | headOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact ⟨SameCore.of_rfl, rfl⟩

end EncodeResponseEffect

end Http1EngineRuns
