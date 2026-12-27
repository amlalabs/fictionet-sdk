module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_RequestLine
@[expose] public section

/-! # Effect lemma for `rules.Http1.encode_request` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section EncodeRequestEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Witness data when `encode_request` succeeds. -/
structure EncodeReqData where
  octets : Slice U8
  meth : Slice U8
  safe : Bool
  idem : Bool

/-- Postcondition of `encode_request` when it produces encoded bytes. -/
structure EncodeReqSome (head : H) (line : rules.RequestLine)
    (asked : fictionet_proto_http1.http1.head.Asked) (traits : connection.RequestTraits)
    (d : EncodeReqData) : Prop where
  octets_eq : hH.octets head = ok d.octets
  method_part : fields.part d.octets line.method.start line.method.end = ok d.meth
  method_facts : rules.method_facts d.meth = ok (asked, d.safe, d.idem)
  safe_eq : traits.safe = d.safe
  idem_eq : traits.idempotent = d.idem

/-- Field-wise specification of the `ClientSendCtx` built by `encode_request`. -/
structure ClientSendCtxPost (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (turi : Slice U8) (wait : Bool) (ctx : RequestContext)
    (sc : fictionet_proto_http1.http1.send.ClientSendCtx) : Prop where
  target_uri_eq : sc.target_uri = turi
  peer_is_11_eq : sc.peer_is_11 = (s.config.peer_known_11 || s.connection.peer11)
  to_proxy_eq : sc.to_proxy = ctx.to_proxy
  server_wide_eq : sc.server_wide = ctx.server_wide
  persistent_eq : sc.persistent = true
  waits_for_100_eq : sc.waits_for_100 = wait
  server_rejected_higher_version_eq : sc.server_rejected_higher_version = ctx.server_rejected_higher_version

/-- Field-wise specification of the `RequestTraits` returned by `encode_request`. -/
structure RequestTraitsPost (modern safe idem : Bool) (tr : connection.RequestTraits) : Prop where
  modern_eq : tr.modern = modern
  safe_eq : tr.safe = safe
  idempotent_eq : tr.idempotent = idem

/-- Exact branch relation for `rules.Http1.encode_request`. -/
inductive EncodeRequestRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext)
    (res : Option (fictionet_core.piece.Piece B ×
      fictionet_proto_http1.http1.head.Asked × connection.RequestTraits) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | writtenFalse
      (octets meth target out out1 out2 : Slice U8) (as_mut_back : Slice U8 → B)
      (asked : fictionet_proto_http1.http1.head.Asked) (safe idem modern : Bool)
      (started : core.result.Result Unit fictionet_proto_http1.http1.encoder.Refused)
      (e e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hoct : hH.octets head = ok octets)
      (hmeth : fields.part octets line.method.start line.method.end = ok meth)
      (hmf : rules.method_facts meth = ok (asked, safe, idem))
      (hmod : fictionet_proto_http1.http1.start.Version.at_least_11 line.version = ok modern)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (htarget : fields.part octets line.target.start line.target.end = ok target)
      (hrl : fictionet_proto_http1.http1.encoder.Encoder.request_line kK s.encoder out
        meth target line.version = ok (started, e, out1))
      (hwf : match started with
        | .Ok _ => rules.write_fields hH kK e out1 head = ok (false, e1, out2)
        | .Err _ => e1 = e ∧ out2 = out1)
      (hres : res = (none, { s with encoder := e1 }))
  | headErr
      (octets meth target turi out out1 out2 out3 : Slice U8) (as_mut_back : Slice U8 → B)
      (asked : fictionet_proto_http1.http1.head.Asked) (safe idem modern : Bool)
      (u : Unit) (e e1 e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (err : fictionet_proto_http1.http1.encoder.Refused)
      (sc : fictionet_proto_http1.http1.send.ClientSendCtx)
      (hoct : hH.octets head = ok octets)
      (hmeth : fields.part octets line.method.start line.method.end = ok meth)
      (hmf : rules.method_facts meth = ok (asked, safe, idem))
      (hmod : fictionet_proto_http1.http1.start.Version.at_least_11 line.version = ok modern)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (htarget : fields.part octets line.target.start line.target.end = ok target)
      (hrl : fictionet_proto_http1.http1.encoder.Encoder.request_line kK s.encoder out
        meth target line.version = ok (.Ok u, e, out1))
      (hwf : rules.write_fields hH kK e out1 head = ok (true, e1, out2))
      (hturi : fields.part octets ctx.target_uri.start ctx.target_uri.end = ok turi)
      (hsc : ClientSendCtxPost s turi wait ctx sc)
      (hhead : fictionet_proto_http1.http1.encoder.Encoder.head kK e1 out2
        (fictionet_proto_http1.http1.send.SendContext.Request sc) kind =
        ok (.Err err, e2, out3))
      (hres : res = (none, { s with encoder := e2 }))
  | headOk
      (octets meth target turi out out1 out2 out3 : Slice U8) (as_mut_back : Slice U8 → B)
      (asked : fictionet_proto_http1.http1.head.Asked) (safe idem modern : Bool)
      (u : Unit) (e e1 e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (length : Usize) (bytes bytes1 : fictionet_core.piece.Piece B)
      (sc : fictionet_proto_http1.http1.send.ClientSendCtx)
      (tr : connection.RequestTraits)
      (hoct : hH.octets head = ok octets)
      (hmeth : fields.part octets line.method.start line.method.end = ok meth)
      (hmf : rules.method_facts meth = ok (asked, safe, idem))
      (hmod : fictionet_proto_http1.http1.start.Version.at_least_11 line.version = ok modern)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (htarget : fields.part octets line.target.start line.target.end = ok target)
      (hrl : fictionet_proto_http1.http1.encoder.Encoder.request_line kK s.encoder out
        meth target line.version = ok (.Ok u, e, out1))
      (hwf : rules.write_fields hH kK e out1 head = ok (true, e1, out2))
      (hturi : fields.part octets ctx.target_uri.start ctx.target_uri.end = ok turi)
      (hsc : ClientSendCtxPost s turi wait ctx sc)
      (hhead : fictionet_proto_http1.http1.encoder.Encoder.head kK e1 out2
        (fictionet_proto_http1.http1.send.SendContext.Request sc) kind =
        ok (.Ok length, e2, out3))
      (hnew : fictionet_core.piece.Piece.new aR (as_mut_back out3) = ok bytes)
      (htrunc : fictionet_core.piece.Piece.truncate aR bytes length = ok bytes1)
      (htr : RequestTraitsPost modern safe idem tr)
      (hres : res = (some (bytes1, asked, tr), { s with encoder := e2 }))

/-- Exact two-way effect lemma for `rules.Http1.encode_request`. -/
theorem encode_request_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext)
    (res : Option (fictionet_core.piece.Piece B ×
      fictionet_proto_http1.http1.head.Asked × connection.RequestTraits) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx = ok res ↔
    EncodeRequestRun aR aM hH kK s head line room kind wait ctx res := by
  constructor
  · intro h
    unfold rules.Http1.encode_request at h
    ok_simp h
    obtain ⟨octets, hoct, h⟩ := h
    obtain ⟨meth, hmeth, h⟩ := h
    obtain ⟨asked, h⟩ := h
    obtain ⟨safe, h⟩ := h
    obtain ⟨idem, hmf, h⟩ := h
    obtain ⟨modern, hmod, h⟩ := h
    obtain ⟨out, h⟩ := h
    obtain ⟨as_mut_back, hmut, h⟩ := h
    obtain ⟨target, htarget, h⟩ := h
    obtain ⟨started, h⟩ := h
    obtain ⟨e, h⟩ := h
    obtain ⟨out1, hrl, h⟩ := h
    cases started with
    | Err err =>
      ok_simp h
      obtain ⟨e1, h⟩ := h
      obtain ⟨out2, h⟩ := h
      obtain ⟨written, heq, h⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
      exact .writtenFalse octets meth target out out1 out1 as_mut_back asked safe idem modern
        (.Err err) e e hoct hmeth hmf hmod hmut htarget hrl ⟨rfl, rfl⟩ h.symm
    | Ok u =>
      ok_simp h
      obtain ⟨e1, h⟩ := h
      obtain ⟨out2, h⟩ := h
      obtain ⟨written, hwf, h⟩ := h
      obtain ⟨written1, hwf⟩ := hwf
      obtain ⟨e1', hwf⟩ := hwf
      obtain ⟨out2', hwf, heq⟩ := hwf
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      cases written1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
        exact .writtenFalse octets meth target out out1 out2' as_mut_back asked safe idem modern
          (.Ok u) e e1' hoct hmeth hmf hmod hmut htarget hrl hwf h.symm
      | true =>
        simp only [↓reduceIte] at h
        ok_simp h
        obtain ⟨turi, hturi, h⟩ := h
        obtain ⟨r1, h⟩ := h
        obtain ⟨e2, h⟩ := h
        obtain ⟨out3, hhead, h⟩ := h
        cases r1 with
        | Err err =>
          ok_simp h
          exact .headErr octets meth target turi out out1 out2' out3 as_mut_back asked safe idem
            modern u e e1' e2 err _ hoct hmeth hmf hmod hmut htarget hrl hwf hturi
            { target_uri_eq := rfl, peer_is_11_eq := rfl, to_proxy_eq := rfl, server_wide_eq := rfl
              persistent_eq := rfl, waits_for_100_eq := rfl, server_rejected_higher_version_eq := rfl }
            hhead h.symm
        | Ok len =>
          ok_simp h
          obtain ⟨bytes, hnew, h⟩ := h
          obtain ⟨bytes1, htrunc, h⟩ := h
          exact .headOk octets meth target turi out out1 out2' out3 as_mut_back asked safe idem
            modern u e e1' e2 len bytes bytes1 _ _ hoct hmeth hmf hmod hmut htarget hrl hwf hturi
            { target_uri_eq := rfl, peer_is_11_eq := rfl, to_proxy_eq := rfl, server_wide_eq := rfl
              persistent_eq := rfl, waits_for_100_eq := rfl, server_rejected_higher_version_eq := rfl }
            hhead hnew htrunc { modern_eq := rfl, safe_eq := rfl, idempotent_eq := rfl } h.symm
  · intro h
    unfold rules.Http1.encode_request
    cases h with
    | writtenFalse octets meth target out out1 out2 as_mut_back asked safe idem modern started e e1
        hoct hmeth hmf hmod hmut htarget hrl hwf hres =>
      cases started with
      | Ok u => simp [hoct, hmeth, hmf, hmod, hmut, htarget, hrl, hwf, hres]
      | Err err => obtain ⟨rfl, rfl⟩ := hwf; simp [hoct, hmeth, hmf, hmod, hmut, htarget, hrl, hres]
    | headErr octets meth target turi out out1 out2 out3 as_mut_back asked safe idem modern u e e1
        e2 err sc hoct hmeth hmf hmod hmut htarget hrl hwf hturi hsc hhead hres =>
      have h1 := hsc.target_uri_eq; have h2 := hsc.peer_is_11_eq; have h3 := hsc.to_proxy_eq
      have h4 := hsc.server_wide_eq; have h5 := hsc.persistent_eq; have h6 := hsc.waits_for_100_eq
      have h7 := hsc.server_rejected_higher_version_eq
      cases sc; simp only at h1 h2 h3 h4 h5 h6 h7; subst h1 h2 h3 h4 h5 h6 h7
      simp [hoct, hmeth, hmf, hmod, hmut, htarget, hrl, hwf, hturi, hhead, hres]
    | headOk octets meth target turi out out1 out2 out3 as_mut_back asked safe idem modern u e e1
        e2 len bytes bytes1 sc tr hoct hmeth hmf hmod hmut htarget hrl hwf hturi hsc hhead hnew
        htrunc htr hres =>
      have h1 := hsc.target_uri_eq; have h2 := hsc.peer_is_11_eq; have h3 := hsc.to_proxy_eq
      have h4 := hsc.server_wide_eq; have h5 := hsc.persistent_eq; have h6 := hsc.waits_for_100_eq
      have h7 := hsc.server_rejected_higher_version_eq
      have hm := htr.modern_eq; have hs := htr.safe_eq; have hi := htr.idempotent_eq
      cases sc; cases tr; simp only at h1 h2 h3 h4 h5 h6 h7 hm hs hi
      subst h1 h2 h3 h4 h5 h6 h7 hm hs hi
      simp [hoct, hmeth, hmf, hmod, hmut, htarget, hrl, hwf, hturi, hhead, hnew, htrunc, hres]

theorem encode_request_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (head : H) (line : rules.RequestLine) (room : B)
    (kind : fictionet_proto_http1.http1.head.BodyKind) (wait : Bool) (ctx : RequestContext) :
    Ok (rules.Http1.encode_request aR aM cB hH kK cC s head line room kind wait ctx) fun p =>
      SameCore s p.2 ∧ p.2.user = s.user ∧
      ∀ bytes asked traits, p.1 = some (bytes, asked, traits) →
        ∃ d : EncodeReqData, EncodeReqSome hH head line asked traits d := by
  intro p h
  have hr := (encode_request_iff aR aM cB hH kK cC s head line room kind wait ctx p).mp h
  cases hr with
  | writtenFalse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres =>
    rw [hres]; exact ⟨SameCore.of_rfl, rfl, fun _ _ _ hc => by cases hc⟩
  | headErr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres =>
    rw [hres]; exact ⟨SameCore.of_rfl, rfl, fun _ _ _ hc => by cases hc⟩
  | headOk octets meth _ _ _ _ _ _ _ asked safe idem _ _ _ _ _ _ _ _ _ tr hoct hmeth hmf _ _ _ _ _ _ _ _ _ _ htr hres =>
    rw [hres]
    refine ⟨SameCore.of_rfl, rfl, fun _ _ _ hc => ?_⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl, rfl⟩ := hc
    exact ⟨{ octets := octets, meth := meth, safe := safe, idem := idem },
      { octets_eq := hoct, method_part := hmeth, method_facts := hmf,
        safe_eq := htr.safe_eq, idem_eq := htr.idempotent_eq }⟩

end EncodeRequestEffect

end Http1EngineRuns
