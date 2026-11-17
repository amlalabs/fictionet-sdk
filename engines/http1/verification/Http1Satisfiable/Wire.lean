import Http1Satisfiable.RunBC

/-! The concrete runs write HTTP octets through the reference encoder
(`Http1Spec.Ref.refEnc`): the `*_wire` theorems give the octets of each message,
in the sender context the engine's connection state fixes. The `*_sender` and
`*_receiver` theorems check those octets against the protocol relations by
hand, with no encoder or decoder in between. -/

namespace HttpSpec.Interface

open Http1Spec
open Http1Spec.Interface

set_option autoImplicit false

private theorem printable_rep : ∀ s : Bytes, s.all isFieldVchar = true →
    rep s.length fieldContent s
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact ⟨[x], xs, rfl, ⟨[x], [], rfl, ⟨x, rfl, h.1⟩, .inl rfl⟩,
      printable_rep xs h.2⟩

private theorem printable_value (s : Bytes) (h : s.all isFieldVchar = true) :
    fieldValue s := ⟨s.length, printable_rep s h⟩

private theorem demo_field (f : Field) (hn : token f.name) (hv : fieldValue f.value) :
    FieldLine (f.name ++ bytes ": " ++ f.value) f := by
  exact ⟨[bSP], [], by simp [bytes, str, chr, bColon, bSP, List.append_assoc], hn,
    star_oneOf _ _ (by decide), hv, ⟨0, rfl⟩⟩

private theorem recipient_tail_no_comma {p : Lang} {raw : Bytes} {es : List Bytes}
    (h : RecipientListTail p raw es) (hc : bComma ∉ raw) : raw = [] ∧ es = [] := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons => exact False.elim (hc (by simp))

private theorem recipient_singleton {p : Lang} {raw : Bytes} {es : List Bytes}
    (h : RecipientList p raw es) (hc : bComma ∉ raw) (hne : raw ≠ []) : es = [raw] := by
  obtain ⟨x, rest, e, tail, heq, hx, ht, rfl⟩ := h
  have hcr : bComma ∉ rest := fun hm => hc (heq ▸ List.mem_append_right x hm)
  obtain ⟨rfl, rfl⟩ := recipient_tail_no_comma ht hcr
  simp only [List.append_nil] at heq ⊢
  subst heq
  rcases hx with ⟨h, _⟩ | ⟨_, _, rfl⟩
  · exact False.elim (hne h)
  · rfl

private theorem close_sender_list : SenderList token (str "close") [str "close"] :=
  .inr ⟨str "close", [], [], rfl, token_of _ (by decide) (by decide), .nil, rfl⟩

private def length_headers (n : Bytes) : List Field :=
  [⟨bytes "Content-Length", n⟩, ⟨bytes "Connection", bytes "close"⟩]

private theorem length_fields (n : Bytes) (hv : fieldValue n) :
    SendFields (demoLines (length_headers n)) (length_headers n) := by
  exact .cons (demo_field _ (token_of (bytes "Content-Length") (by decide) (by decide))
    hv)
    (.cons (demo_field _ (token_of _ (by decide) (by decide))
      (printable_value _ (by decide))) .nil)

private theorem length_grammar (n : Bytes) (hn : contentLengthValue n) :
    KnownFieldsGrammar (length_headers n) := by
  simp [KnownFieldsGrammar, length_headers, countOf, Http1Spec.valuesOf, bytes, str, chr,
    ciEq, lowerBytes, lowerByte]
  exact ⟨hn, ⟨_, close_sender_list⟩⟩

private theorem length_repeats (n : Bytes) :
    NoForbiddenRepeats (listBasedKnown demoSf.listBased) (length_headers n) := by
  intro f hf hn
  simp only [length_headers, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    simp [countOf, Http1Spec.valuesOf, length_headers, bytes, str, chr,
      ciEq, lowerBytes, lowerByte] at hn

private theorem length_connection (n : Bytes) :
    ConnectionOptionsOk demoSf.connectionSpecific demoSf.endToEnd (length_headers n) [] := by
  constructor
  · intro f hf hc
    simp only [List.append_nil, length_headers, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact False.elim (Bool.noConfusion hc)
    · exact False.elim (Bool.noConfusion hc)
  · intro v opts hv hp o ho
    have hvalue : combinedValue (length_headers n) (str "Connection") = some (str "close") := by
      simp [combinedValue, length_headers, Http1Spec.valuesOf, bytes, str, chr,
        ciEq, lowerBytes, lowerByte]
    have hv' : v = str "close" :=
      (Option.some.inj (hvalue.symm.trans hv)).symm
    subst hv'
    rw [recipient_singleton hp (by decide) (by decide)] at ho
    simp only [List.mem_singleton] at ho
    subst ho
    rfl

private theorem length_close (n : Bytes) :
    hasConnectionOption (length_headers n) (str "close") := by
  refine ⟨str "close", [str "close"], ?_, ?_, str "close", by simp, by decide⟩
  · simp [combinedValue, length_headers, Http1Spec.valuesOf, bytes, str, chr,
      ciEq, lowerBytes, lowerByte]
  · exact ⟨str "close", [], some (str "close"), [], rfl,
    .inr ⟨by decide, token_of _ (by decide) (by decide), rfl⟩, .nil, rfl⟩

private theorem true_pairwise : ∀ ps : List Bytes, List.Pairwise (fun _ _ => True) ps
  | [] => .nil
  | _ :: ps => .cons (by simp) (true_pairwise ps)

theorem continue_wire :
    Ref.refEnc.message .none (Ref.refEnc.response (respCtx dflt) continueResponse .none false)
      [] [] = some (bytes "HTTP/1.1 100 \r\n\r\n") := by decide +kernel

theorem final_wire :
    Ref.refEnc.message (.length 2) (Ref.refEnc.response (respCtx e6) okClose (.length 2) true)
      [bytes "ok"] [] =
      some (bytes "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok") := by
  decide +kernel

theorem error_wire :
    Ref.refEnc.message (.length 0) (Ref.refEnc.response (respCtx eB) r400 (.length 0) true)
      [] [] =
      some (bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n") := by
  decide +kernel

theorem request_wire :
    Ref.refEnc.message .none (Ref.refEnc.request reqCtx getReq .none) [] [] =
      some (bytes "GET / HTTP/1.1\r\nHost: a\r\n\r\n") := by decide +kernel

theorem continue_sender :
    ResponseSendRecommended (respCtx dflt) continueResponse
      (bytes "HTTP/1.1 100 \r\n\r\n") false := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ResponseSendOk
    refine ⟨[], [], rfl, ?_⟩
    simp [continueResponse, respCtx, StatusLine.Valid, Version.Valid,
      SendFields, KnownFieldsGrammar, NoForbiddenRepeats, ConnectionOptionsOk,
      Http1Spec.valuesOf, countOf, combinedValue, hasConnectionOption, upgradeList, demoSf,
      http11, dflt, exchange, postReq, Version.atLeast11,
      isInformational, isSuccessful, statusValid]
    exact Each2.nil
  · intro now hn; cases hn
  · intro _ _ hc; cases hc

theorem final_sender :
    ResponseSendRecommended (respCtx e6) { okClose with content := bytes "ok" }
      (bytes "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok") true := by
  have hctx : respCtx e6 = { respCtx dflt with beforeContentRead := false } := rfl
  rw [hctx]
  refine ⟨?_, ?_, fun _ _ _ => length_close _⟩
  · unfold ResponseSendOk
    refine ⟨demoLines okClose.headers, bytes "ok", rfl, ?_⟩
    simp [StatusLine.Valid, Version.Valid, http11, respCtx, dflt, exchange, postReq,
      demoSf,
      isInformational, isSuccessful, statusValid,
      okClose, SendBody, countOf, combinedValue, Http1Spec.valuesOf,
      bytes, str, chr, ciEq, lowerBytes, lowerByte, decValue, digitVal]
    exact ⟨repMin1_oneOf _ _ (by decide) (by decide),
      length_fields _ (printable_value _ (by decide)),
      length_grammar _ (repMin1_oneOf _ _ (by decide) (by decide)),
      length_repeats _, repMin1_oneOf _ _ (by decide) (by decide),
      fun ps _ => true_pairwise ps, length_connection _⟩
  · intro now hn; cases hn

theorem error_sender :
    ResponseSendRecommended (respCtx eB) r400
      (bytes "HTTP/1.1 400 \r\nContent-Length: 0\r\nConnection: close\r\n\r\n") true := by
  have hctx : respCtx eB =
      { respCtx dflt with
        method := bytes "GET"
        requestFields := []
        getLength := some 0
        beforeContentRead := false } := rfl
  rw [hctx]
  change ResponseSendRecommended _
    ⟨http11, 400, [], length_headers (bytes "0"), [], some [], []⟩ _ true
  refine ⟨?_, ?_, fun _ _ _ => length_close _⟩
  · unfold ResponseSendOk
    refine ⟨demoLines (length_headers (bytes "0")), [], rfl, ?_⟩
    simp [StatusLine.Valid, Version.Valid, http11, respCtx, dflt, exchange, postReq,
      demoSf, isInformational, isSuccessful, statusValid,
      length_headers, SendBody, countOf, combinedValue, Http1Spec.valuesOf,
      bytes, str, chr, ciEq, lowerBytes, lowerByte, decValue, digitVal]
    exact ⟨length_fields _ (printable_value _ (by decide)),
      length_grammar _ (repMin1_oneOf _ _ (by decide) (by decide)),
      length_repeats _, repMin1_oneOf _ _ (by decide) (by decide),
      fun ps _ => true_pairwise ps, length_connection _⟩
  · intro now hn; cases hn

private theorem request_uri : reqCtx.targetUri.Valid := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨str "h", str "ttp", rfl, ⟨chr 'h', rfl, by decide⟩,
      star_oneOf _ _ (by decide)⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu; cases hu
    · exact .inr (.inr (.inl
        ⟨1, str "a", [], rfl, .inl ⟨chr 'a', rfl, by decide⟩, rfl⟩))
    · intro p hp; cases hp
  · exact ⟨1, str "/", [], rfl, ⟨[bSlash], [], rfl, rfl, ⟨0, rfl⟩⟩, rfl⟩
  · intro q hq; cases hq

theorem request_sender :
    RequestSendOk reqCtx getReq (bytes "GET / HTTP/1.1\r\nHost: a\r\n\r\n") := by
  have hfields : SendFields (demoLines getReq.headers) getReq.headers :=
    .cons (demo_field _ (token_of _ (by decide) (by decide)) ex_fieldValue) .nil
  have hgrammar : KnownFieldsGrammar getReq.headers := by
    simp [KnownFieldsGrammar, getReq, countOf, Http1Spec.valuesOf,
      bytes, str, chr, ciEq, lowerBytes, lowerByte]
    exact ex_hostValue
  have hrepeats : NoForbiddenRepeats (listBasedKnown demoSf.listBased) getReq.headers := by
    intro f hf hn
    simp only [getReq, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact False.elim ((by decide : ¬ countOf getReq.headers (str "Host") ≥ 2) hn)
  have hconnection :
      ConnectionOptionsOk demoSf.connectionSpecific demoSf.endToEnd getReq.headers [] := by
    simp [ConnectionOptionsOk, getReq, demoSf, connectionSpecificKnown,
      combinedValue, Http1Spec.valuesOf, bytes, str, chr, ciEq, lowerBytes, lowerByte]
  unfold RequestSendOk
  refine ⟨demoLines getReq.headers, [], rfl, ?_⟩
  simp [getReq, reqCtx, demoSf, http11, SendBody,
    countOf, combinedValue, Http1Spec.valuesOf, hasExpect100,
    hasConnectionOption, AbsUri.httpHostOk, AbsUri.isHttpOrHttps, AbsUri.hostInfo,
    Authority.withoutUserinfo, Authority.render, bytes, str, chr, ciEq, lowerBytes, lowerByte]
  exact ⟨ex_requestLine_valid, request_uri, hfields, hgrammar, hrepeats, hconnection⟩

theorem request_receiver :
    RecvRequest bigLimits strictChoices (demoRequestHead getReq) .open getReq []
      (closeRequired strictChoices http11 getReq.headers) := ex_recv

private theorem plain_recv_field (f : Field) (hn : token f.name)
    (hv : fieldValue f.value) (hz : bNUL ∉ f.value)
    (hw : startsWs f.value = false ∧ startsWs f.value.reverse = false)
    (ht : dropWsRight (dropWsLeft f.value) = f.value) :
    RecvFieldLine strictChoices (f.name ++ bytes ": " ++ f.value) f := by
  refine ⟨[bSP], f.value, [], ?_, hn, star_oneOf _ _ (by decide), ⟨0, rfl⟩,
    .inr hw, ?_⟩
  · simp [bytes, str, chr, bColon, bSP, List.append_assoc]
  · simp only [RecvFieldValue, strictChoices, ite_eq_right hz]
    exact ⟨ht.symm, .inl hv⟩

private theorem plain_unfold (allow : Bool) : ∀ ls : List Bytes,
    (∀ l ∈ ls, startsWs l = false) → Unfold allow ls ls
  | [], _ => .nil
  | l :: ls, hw => by
    refine Unfold.line (conts := []) (rest := ls) (ks := []) (hw l (by simp)) rfl
      ?_ (.inr rfl) rfl rfl (plain_unfold allow ls (fun x hx => hw x (by simp [hx])))
    intro r hr
    cases ls with
    | nil => cases hr
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      exact hw x (by simp)

private theorem plain_norm : ∀ ls : List Bytes,
    (∀ l ∈ ls, bCR ∉ l) → Each2 (NormCR strictChoices) ls ls
  | [], _ => .nil
  | l :: ls, hc =>
    .cons ⟨hc l (by simp), rfl⟩ (plain_norm ls (fun x hx => hc x (by simp [hx])))

private theorem plain_section (allow : Bool) (ls : List Bytes) (fs : List Field)
    (hc : ∀ l ∈ ls, bCR ∉ l) (hw : ∀ l ∈ ls, startsWs l = false)
    (hf : Each2 (RecvFieldLine strictChoices) ls fs) :
    RecvFieldSectionL strictChoices true allow ls ls ls fs := by
  refine ⟨ls, plain_norm ls hc, ⟨[], rfl, rfl, ?_, .inr rfl⟩,
    plain_unfold _ ls hw, hf⟩
  intro r hr
  cases ls with
  | nil => cases hr
  | cons l ls =>
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    exact hw l (by simp)

private theorem plain_lines : ∀ ls : List Bytes,
    (∀ l ∈ ls, l ≠ [] ∧ bLF ∉ l) → Lines strictChoices (joinLines ls) ls
  | [], _ => .nil
  | l :: ls, h =>
    .cons (h l (by simp)).1 (h l (by simp)).2 (.inl rfl)
      (plain_lines ls (fun x hx => h x (by simp [hx])))

private theorem plain_head (server : Bool) (start : Bytes) (ls : List Bytes) (body : Bytes)
    (hs : start ≠ []) (hl : bLF ∉ start)
    (hls : ∀ l ∈ ls, l ≠ [] ∧ bLF ∉ l) :
    HeadSplit strictChoices server (start ++ CRLF ++ joinLines ls ++ CRLF ++ body)
      start ls body := by
  refine ⟨⟨[], 0, CRLF, joinLines ls, CRLF, rfl, rfl, Nat.zero_le _, by simp,
    fun h => False.elim (hs h), hl, .inl rfl, plain_lines ls hls, .inl rfl⟩, hs⟩

private theorem post_line :
    (RequestLine.mk (bytes "POST") (.origin (bytes "/") none) http11).Valid := by
  refine ⟨token_of _ (by decide) (by decide), ex_requestLine_valid.2.1,
    ex_requestLine_valid.2.2.1, ?_⟩
  change bytes "POST" ≠ bytes "CONNECT"
  decide

private theorem post_section :
    RecvFieldSectionL strictChoices true strictChoices.foldAllowed
      (demoLines postReq.headers) (demoLines postReq.headers) (demoLines postReq.headers)
      postReq.headers := by
  refine plain_section _ _ _ (by decide) (by decide) ?_
  exact .cons (plain_recv_field _ (token_of _ (by decide) (by decide)) ex_fieldValue
    (by decide) (by decide) (by decide))
    (.cons (plain_recv_field _ (token_of _ (by decide) (by decide))
      (printable_value _ (by decide)) (by decide) (by decide) (by decide))
      (.cons (plain_recv_field _ (token_of _ (by decide) (by decide))
        (printable_value _ (by decide)) (by decide) (by decide) (by decide)) .nil))

theorem post_receiver :
    RecvRequest bigLimits strictChoices (demoRequestHead postReq ++ bytes "hello") .open
      { postReq with content := bytes "hello" } []
      (closeRequired strictChoices http11 postReq.headers) := by
  have hlines : ∀ l ∈ demoLines postReq.headers, l.length ≤ bigLimits.maxFieldLine := by
    intro l hl
    simp only [demoLines, fieldLines, postReq, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide
  refine ⟨bytes "POST / HTTP/1.1", demoLines postReq.headers, bytes "hello",
    ⟨bytes "POST", .origin (bytes "/") none, http11⟩, .length 5, 0, ?_, ?_,
    ⟨_, _, post_section, fun l hl => (List.mem_append.mp hl).elim (hlines l) (hlines l)⟩,
    rfl, rfl, rfl, rfl, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, rfl, by decide, ?_, Iff.rfl⟩
  · exact plain_head true _ _ _ (by decide) (by decide) (by decide)
  · exact ⟨post_line, .inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  · refine ⟨fun _ => by decide, by decide, ?_⟩
    intro v hv
    have hh : Http1Spec.valuesOf postReq.headers (str "Host") = [str "a"] := by decide
    rw [hh] at hv
    simp only [List.mem_singleton] at hv
    subst hv
    exact ex_hostValue
  · intro h p hp; cases hp
  · intro u hu; cases hu
  · have hte : combinedValue postReq.headers (str "Transfer-Encoding") = none := by decide
    have hcl : combinedValue postReq.headers (str "Content-Length") = some (str "5") := by decide
    simp only [Framing, hte]
    exact ⟨.value 5, .inl ⟨repMin1_oneOf _ _ (by decide) (by decide), rfl⟩, rfl⟩
  · exact ReadBody.length (ch := strictChoices) (allowFold := strictChoices.foldAllowed)
      (conn := .open) (body := bytes "hello") (rest := []) (by decide)
  · intro others h; cases h

theorem response_receiver :
    RecvResponse strictChoices (bytes "GET") (demoResponseHead ok2 ++ bytes "ok") .open
      { ok2 with content := bytes "ok" } (.next []) := by
  have hsection : RecvFieldSection strictChoices true true (demoLines ok2.headers) ok2.headers := by
    obtain ⟨norms, hn, hd, hu, hf⟩ := plain_section true (demoLines ok2.headers) ok2.headers
      (by decide) (by decide)
      (.cons (plain_recv_field _ (token_of _ (by decide) (by decide))
        (printable_value _ (by decide)) (by decide) (by decide) (by decide)) .nil)
    exact ⟨norms, _, _, hn, hd, hu, hf⟩
  refine ⟨bytes "HTTP/1.1 200 OK", demoLines ok2.headers, bytes "ok",
    ⟨http11, 200, bytes "OK"⟩, .length 2, some [],
    plain_head false _ _ _ (by decide) (by decide) (by decide),
    ?_, hsection, rfl, rfl, rfl, ?_, ?_, rfl, ?_⟩
  · exact ⟨⟨⟨by decide, by decide⟩, by decide,
      .inr (repMin1_oneOf _ _ (by decide) (by decide))⟩,
      .inl ⟨_, ⟨by decide, rfl⟩, rfl⟩⟩
  · have hte : combinedValue ok2.headers (str "Transfer-Encoding") = none := by decide
    simp only [Framing, hte]
    exact ⟨.value 2, .inl ⟨repMin1_oneOf _ _ (by decide) (by decide), rfl⟩, rfl⟩
  · exact ⟨0, ReadBody.length (ch := strictChoices) (allowFold := true) (conn := .open)
      (body := bytes "ok") (rest := []) (by decide)⟩
  · change (persists strictChoices http11 ok2.headers ∧
        ¬ (http11 = http10 ∧ countOf ok2.headers (str "Transfer-Encoding") > 0) →
        After.next [] = .next []) ∧
      (¬ (persists strictChoices http11 ok2.headers ∧
        ¬ (http11 = http10 ∧ countOf ok2.headers (str "Transfer-Encoding") > 0)) →
        After.next [] = .close)
    refine ⟨fun _ => rfl, fun h => False.elim (h ⟨⟨?_, .inl rfl⟩, by decide⟩)⟩
    rintro ⟨v, opts, hv, _⟩
    have hn : combinedValue ok2.headers (str "Connection") = none := by decide
    rw [hn] at hv
    cases hv

#print axioms continue_wire
#print axioms final_wire
#print axioms error_wire
#print axioms request_wire
#print axioms continue_sender
#print axioms final_sender
#print axioms error_sender
#print axioms request_sender
#print axioms request_receiver
#print axioms post_receiver
#print axioms response_receiver

end HttpSpec.Interface
