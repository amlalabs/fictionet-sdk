import FictionetEngineDns
import DnsEngineConfig
import DnsProtoSpec

/-! # DNS engine reply matching, truncation and EDNS0 fallback against `rfc/dns`

Every top theorem connects the Aeneas translation of `engines/dns/src/reply.rs`
and `engines/dns/src/message.rs` directly to `DnsProtoSpec` (RFC 1035 4.1.1,
RFC 2181 9, RFC 5452 9.1, RFC 6891 6.1.3/6.2.2/6.2.3, RFC 7766 7).

* `offered_payload_rfc`: `reply::offered` equals `Dns.Opt.payloadSize` when OPT
  is present (normalizing values < 512 to 512, RFC 6891 6.2.3), and 512 without OPT.
* `answers_udp_rfc`: `reply::Answers::test` over UDP enforces exact route equality
  (`rSrc = qDst`, `rDst = qSrc`), ID equality, and size within the offered payload.
* `classify_header_tc_rfc`: `reply::classify_header` on a truncated message (`TC = 1`)
  satisfies `Dns.TcReplyHandling`: over UDP it requests TCP retry (limit 65535 > UDP
  limit) without using the reply; over TCP it fails as `Truncated`.
* `edns_fallback_rfc`: `reply::edns_refused` enforces RFC 6891 6.2.2
  (`EdnsFallbackRecommended`: when `EdnsMode.Required`, a reply without OPT produces
  an EDNS failure and never falls back silently).
* `question_fits_empty_rfc`: `reply::question_fits` accepts a 0-question reply only
  over TCP (RFC 7766 7) and rejects it over UDP (RFC 5452 9.1). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineReply

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- RFC 6891 6.2.3: `reply::offered` treats advertised UDP payload sizes below
512 as 512, matching `Dns.Opt.payloadSize`, and defaults to 512 without OPT. -/
theorem offered_payload_rfc (opt : Option Std.U16) :
    ∃ n, reply.offered opt = ok n ∧
      match opt with
      | some s => ∀ o : Dns.Opt, o.udpPayloadSize.val = s.val → n.val = Dns.Opt.payloadSize o
      | none => n.val = 512 := by
  cases opt with
  | none =>
    refine ⟨512#usize, ?_, rfl⟩
    unfold reply.offered; rfl
  | some s =>
    by_cases h : s < 512#u16
    · refine ⟨512#usize, ?_, ?_⟩
      · unfold reply.offered; simp [h]
      · intro o ho
        simp only [Dns.Opt.payloadSize, max_def]
        have : s.val < 512 := by scalar_tac
        have : (512#usize).val = 512 := rfl
        split <;> omega
    · have hcast : (UScalar.cast .Usize s).val = s.val := by scalar_tac
      refine ⟨UScalar.cast .Usize s, ?_, ?_⟩
      · unfold reply.offered; simp [h, lift, bind_ok]
      · intro o ho
        simp only [Dns.Opt.payloadSize, max_def]
        have : 512 ≤ s.val := by scalar_tac
        split <;> omega

/-- RFC 5452 9.1, RFC 6891 6.2.3: on a UDP route, `reply::Answers::test`
accepts an attempt iff the query ID matches, the reply endpoints match the
query endpoints (`rSrc = qDst`, `rDst = qSrc`), and the reply size fits the
offered payload size (`Dns.Opt.payloadSize` or 512). -/
theorem answers_udp_rfc (qLocal qRemote rLocal rRemote : Endpoint)
    (qid rid : Std.U16) (opt : Option Std.U16) (sent : Std.U64) (size : Std.Usize) :
    ∃ b, reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
      { route := .Udp rLocal rRemote, id := rid, size }
      { route := .Udp qLocal qRemote, id := qid, opt, sent } = ok b ∧
      (b = true ↔ qid = rid ∧ epOf(qLocal) = epOf(rLocal) ∧ epOf(qRemote) = epOf(rRemote) ∧
        match opt with
        | some s => ∀ o : Dns.Opt, o.udpPayloadSize.val = s.val → size.val ≤ Dns.Opt.payloadSize o
        | none => size.val ≤ 512) := by
  have hep_eq : ∀ x y : Endpoint, ∃ r, Endpoint.same x y = ok r ∧ (r = true ↔ epOf(x) = epOf(y)) := by
    intro x y
    obtain ⟨ra, hra, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc x y
    by_cases hp : x.port = y.port
    · refine ⟨ra, ?_, ?_⟩
      · unfold Endpoint.same; simp [hp, hra]
      · rw [hiff]
        constructor
        · intro ha
          have hfin : (Fin.mk x.port.bv.toNat x.port.bv.isLt : Fin (2 ^ 16)) =
              Fin.mk y.port.bv.toNat y.port.bv.isLt := by
            apply Fin.ext; exact congrArg UScalar.val hp
          exact congrArg₂ Dns.Endpoint.mk ha hfin
        · intro heq; exact congrArg Dns.Endpoint.addr heq
    · refine ⟨false, ?_, ?_⟩
      · unfold Endpoint.same; simp [hp]
      · constructor
        · intro hf; cases hf
        · intro heq
          have hport := congrArg (fun e : Dns.Endpoint => e.port.val) heq
          exact absurd (UScalar.eq_of_val_eq hport) hp
  by_cases hid : qid = rid
  · obtain ⟨bl, hbl, hbl_iff⟩ := hep_eq qLocal rLocal
    obtain ⟨br, hbr, hbr_iff⟩ := hep_eq qRemote rRemote
    obtain ⟨off, hoff, hoff_spec⟩ := offered_payload_rfc opt
    have hsame : Route.same (.Udp qLocal qRemote) (.Udp rLocal rRemote) = ok (bl && br) := by
      unfold Route.same
      cases bl <;> simp [hbl, hbr]
    cases hbl_val : bl with
    | false =>
      refine ⟨false, ?_, ?_⟩
      · unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
        simp [hid, hsame, hbl_val]
      · constructor
        · intro hf; cases hf
        · rintro ⟨-, hl, -, -⟩; rw [← hbl_iff] at hl; rw [hbl_val] at hl; cases hl
    | true =>
      cases hbr_val : br with
      | false =>
        refine ⟨false, ?_, ?_⟩
        · unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
          simp [hid, hsame, hbl_val, hbr_val]
        · constructor
          · intro hf; cases hf
          · rintro ⟨-, -, hr, -⟩; rw [← hbr_iff] at hr; rw [hbr_val] at hr; cases hr
      | true =>
        refine ⟨decide (size <= off), ?_, ?_⟩
        · unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
          simp [hid, hsame, hbl_val, hbr_val, hoff]
        · have hl := hbl_iff.mp hbl_val
          have hr := hbr_iff.mp hbr_val
          constructor
          · intro hdec
            have hle : size.val ≤ off.val := by
              have := of_decide_eq_true hdec; scalar_tac
            refine ⟨hid, hl, hr, ?_⟩
            cases opt with
            | none => omega
            | some s =>
              intro o ho
              rw [← hoff_spec o ho]; exact hle
          · rintro ⟨-, -, -, hsz⟩
            apply decide_eq_true
            have hle : size.val ≤ off.val := by
              cases opt with
              | none => omega
              | some s =>
                let o0 : Dns.Opt := {
                  udpPayloadSize := ⟨s.bv.toNat, s.bv.isLt⟩
                  extendedRcode := ⟨0, by decide⟩
                  version := ⟨0, by decide⟩
                  dnssecOk := false
                  z := ⟨0, by decide⟩
                  options := []
                }
                have ho0 : o0.udpPayloadSize.val = s.val := rfl
                rw [hoff_spec o0 ho0]
                exact hsz o0 ho0
            scalar_tac
  · refine ⟨false, ?_, ?_⟩
    · unfold reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test; simp [hid]
    · constructor
      · intro hf; cases hf
      · rintro ⟨h, -⟩; exact absurd h hid

/-- RFC 2181 9 (and RFC 2181 3): on a truncated reply (`TC = 1`),
`reply::classify_header` never uses the reply as an answer; over UDP it returns
`HeaderAction.Tcp` (requerying over TCP, whose limit 65535 exceeds every UDP
limit < 65535), and over TCP it returns `HeaderAction.Truncated`, satisfying
`Dns.TcReplyHandling`. -/
theorem classify_header_tc_rfc {B : Type} {R S A : Std.Usize}
    (octInst : message.Octets B) (p : Pending S A) (msg : message.Message B R)
    (bytes : Slice Std.U8) (r : Dns.Message) (replyLimit : Nat)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)))
    (htc : r.header.tc = true)
    (hlim : replyLimit ≤ Dns.tcpMessageLimit)
    (htcp : p.tcp = true → replyLimit = Dns.tcpMessageLimit) :
    ∃ act, reply.classify_header octInst p msg = ok act ∧
      Dns.TcReplyHandling r replyLimit
        (match act with | .Answer => true | _ => false)
        (match act with | .Tcp => some Dns.tcpMessageLimit | _ => none) := by
  have h2lt : 2 < bytes.val.length := by change 2 < bytes.length; omega
  have hoct2 : message.octet bytes 2#usize = ok (bytes.val[2]'h2lt) := by
    unfold message.octet
    have hlt : 2#usize < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h2lt)]
  set b2 := bytes.val[2]'h2lt
  obtain ⟨sh, hshr, hshv0, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := b2) (y := 1#i32) (by decide) (by decide))
  have hshv : sh.val = b2.val / 2 := by
    simpa [Nat.shiftRight_eq_div_pow] using hshv0
  have htc_val : r.header.tc = (((b2.val / 2) % 2) == 1) := by
    rw [hdec]
    simp [Dns.decodeHeader, Dns.octet, List.getD,
      List.getElem?_map, List.getElem?_eq_getElem h2lt, b2]
  have hmod1 : (b2.val / 2) % 2 = 1 := by
    rw [htc] at htc_val; simpa using htc_val.symm
  have hand1 : sh &&& 1#u8 = 1#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, show (1#u8).val = 1 from rfl, hshv, Nat.and_one_is_mod, hmod1]
  have htrunc_ok : message.Message.truncated octInst msg = ok true := by
    unfold message.Message.truncated
    simp [hoct, hoct2, b2, hshr, hand1, lift, bind_ok]
  cases hptcp : p.tcp with
  | true =>
    refine ⟨.Truncated, ?_, ?_⟩
    · unfold reply.classify_header reply.truncation
      simp [htrunc_ok, hptcp]
    · refine ⟨hlim, ?_, ?_⟩
      · intro _ h; cases h
      · intro _
        refine ⟨rfl, fun hlt => ?_⟩
        have heq := htcp hptcp
        unfold Dns.tcpMessageLimit at heq
        omega
  | false =>
    refine ⟨.Tcp, ?_, ?_⟩
    · unfold reply.classify_header reply.truncation
      simp [htrunc_ok, hptcp]
    · refine ⟨hlim, ?_, ?_⟩
      · intro n hn; cases hn; exact le_refl _
      · intro _
        exact ⟨rfl, fun hlt => ⟨Dns.tcpMessageLimit, rfl, hlt⟩⟩

/-- RFC 6891 6.2.2 (`EdnsFallbackRecommended`): when EDNS is required
(`EdnsMode.Required`), `reply::edns_refused` flags a reply without OPT as an
EDNS failure, so the engine refuses silent fallback without OPT. -/
theorem edns_fallback_rfc {B : Type} {R S A : Std.Usize}
    (octInst : message.Octets B) (p : Pending S A) (msg : message.Message B R)
    (rcode : Std.U16)
    (hedns : p.edns = true)
    (hnoopt : message.Message.has_opt octInst msg = ok false) :
    ∃ refused, reply.edns_refused octInst p msg rcode = ok refused ∧
      Dns.EdnsFallbackRecommended
        (match p.request.edns with | .Required => true | _ => false)
        (!refused) := by
  unfold reply.edns_refused
  simp only [hedns, ↓reduceIte, hnoopt, bind_ok]
  cases p.request.edns with
  | Off => exact ⟨decide (rcode = 1#u16) || decide (rcode = 4#u16), by simp [bind_ok], fun h => by cases h⟩
  | Optional => exact ⟨decide (rcode = 1#u16) || decide (rcode = 4#u16), by simp [bind_ok], fun h => by cases h⟩
  | Required =>
    refine ⟨true, by simp [bind_ok], ?_⟩
    unfold Dns.EdnsFallbackRecommended
    intro _; rfl

/-- RFC 7766 7 and RFC 5452 9.1: a response with an empty question section
(`QDCOUNT = 0`) is accepted by `reply::question_fits` over TCP (where RFC 7766
7 requires question matching only "If the response contains a question section")
and refused over UDP (where RFC 5452 9.1 requires matching the question section). -/
theorem question_fits_empty_rfc {B : Type} {R S A : Std.Usize}
    (octInst : message.Octets B) (msg : message.Message B R)
    (route : Route) (p : Pending S A)
    (bytes : Slice Std.U8) (q r : Dns.Message)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hqd0 : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4 = 0)
    (hq1 : q.question.length = 1)
    (hr0 : r.question = [])
    (hrid : r.header.id = q.header.id)
    (hrqr : r.header.qr = true) :
    ∃ fits, reply.question_fits octInst msg route p = ok fits ∧
      (match route with
       | .Tcp _ => fits = true ∧ Dns.ResponseMatches q r
       | .Udp local_ remote_ =>
           fits = false ∧ ¬ Dns.ResolverResponseMatches epOf(local_) epOf(remote_)
             epOf(remote_) epOf(local_) q r) := by
  have h4lt : 4 < bytes.val.length := by change 4 < bytes.length; omega
  have h5lt : 5 < bytes.val.length := by change 5 < bytes.length; omega
  have hoct4 : message.octet bytes 4#usize = ok (bytes.val[4]'h4lt) := by
    unfold message.octet
    have hlt : 4#usize < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h4lt)]
  have hoct5 : message.octet bytes 5#usize = ok (bytes.val[5]'h5lt) := by
    unfold message.octet
    have hlt : 5#usize < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h5lt)]
  have hbe : (bytes.val[4]'h4lt).val * 256 + (bytes.val[5]'h5lt).val = 0 := by
    have hslice : Dns.slice (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4 2 =
        [UInt8.ofBitVec (bytes.val[4]'h4lt).bv, UInt8.ofBitVec (bytes.val[5]'h5lt).bv] := by
      simp [Dns.slice]
      have hdrop : (bytes.val.drop 4).take 2 = [bytes.val[4]'h4lt, bytes.val[5]'h5lt] := by
        rw [List.drop_eq_getElem_cons h4lt, List.take_succ_cons,
          List.drop_eq_getElem_cons h5lt, List.take_succ_cons, List.take_zero]
      rw [← List.map_drop, ← List.map_take, hdrop]
      rfl
    rw [Dns.be16, hslice, Dns.beNat] at hqd0
    simpa [List.foldl] using hqd0
  have hb4 : bytes.val[4]'h4lt = 0#u8 := UScalar.eq_of_val_eq (by change _ = 0; omega)
  have hb5 : bytes.val[5]'h5lt = 0#u8 := UScalar.eq_of_val_eq (by change _ = 0; omega)
  have h41 : (4#usize) + 1#usize = ok 5#usize := by
    obtain ⟨z, hz, hzv⟩ := usize_add_ok 4#usize 1#usize (by scalar_tac)
    have : z = 5#usize := UScalar.eq_of_val_eq (by simpa using hzv)
    rwa [← this]
  have hqc : message.Message.question_count octInst msg = ok 0#u16 := by
    unfold message.Message.question_count message.be16
    obtain ⟨hi, hshl, hhiv0, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
      (x := UScalar.cast .U16 (0#u8)) (y := 8#i32) (size := UScalar.size .U16)
      (by decide) (by decide) rfl)
    have hhi0 : hi = 0#u16 := UScalar.eq_of_val_eq (by simpa [UScalar.size] using hhiv0)
    rw [hhi0] at hshl
    simp only [hoct, bind_ok, hoct4, hb4, lift, hshl, h41, hoct5, hb5]
    rfl
  unfold reply.question_fits
  simp only [hqc, bind_ok, ↓reduceIte]
  cases route with
  | Tcp key =>
    refine ⟨true, rfl, rfl, hrqr, hrid, fun hne => absurd hr0 hne⟩
  | Udp local_ remote_ =>
    refine ⟨false, rfl, rfl, ?_⟩
    intro hmatch
    have hp := hmatch.2.2.2.2.2.2
    rw [hr0] at hp
    cases hqq : q.question with
    | nil => simp [hqq] at hq1
    | cons _ _ => rw [hqq] at hp; exact hp

end DnsEngineReply
