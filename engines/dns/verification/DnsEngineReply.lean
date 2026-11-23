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

private def u8ToByte (b : Std.U8) : UInt8 := UInt8.ofBitVec b.bv

private theorem u8ToByte_toNat (b : Std.U8) : (u8ToByte b).toNat = b.val := rfl

private theorem u8_add_ok (a b : Std.U8) (h : a.val + b.val ≤ 255) :
    ∃ z : Std.U8, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem usize_sub_ok (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ z : Std.Usize, a - b = ok z ∧ z.val = a.val - b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv.1⟩

private theorem fold_case_eq (b : Std.U8) :
    ∃ r, fictionet_proto_domain_names.fold_case b = ok r ∧
      u8ToByte r = Dns.foldCase (u8ToByte b) := by
  unfold fictionet_proto_domain_names.fold_case
  by_cases h1 : 65#u8 <= b
  · by_cases h2 : b <= 90#u8
    · have hge : 65 ≤ b.val := by scalar_tac
      have hle : b.val ≤ 90 := by scalar_tac
      have hnot1 : ¬ (b.val < 65) := by omega
      have hnot2 : ¬ (90 < b.val) := by omega
      obtain ⟨z, hz, hzv⟩ := u8_add_ok b 32#u8 (by simp; omega)
      refine ⟨z, by simp [h1, h2, hnot1, hnot2, hz], ?_⟩
      unfold Dns.foldCase
      have hcond : 65 ≤ (u8ToByte b).toNat ∧ (u8ToByte b).toNat ≤ 90 := ⟨hge, hle⟩
      simp only [hcond, and_self, ↓reduceIte]
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change z.val = (b.val + 32) % 256
      simp at hzv
      omega
    · have hgt : 90 < b.val := by scalar_tac
      refine ⟨b, by simp [h1, h2, show ¬ (b.val < 65) by scalar_tac, hgt], ?_⟩
      unfold Dns.foldCase
      have hnot : ¬ (65 ≤ (u8ToByte b).toNat ∧ (u8ToByte b).toNat ≤ 90) := by
        intro ⟨_, hle⟩; rw [u8ToByte_toNat] at hle; omega
      simp [hnot]
  · have hlt : b.val < 65 := by scalar_tac
    refine ⟨b, by simp [h1, hlt], ?_⟩
    unfold Dns.foldCase
    have hnot : ¬ (65 ≤ (u8ToByte b).toNat ∧ (u8ToByte b).toNat ≤ 90) := by
      intro ⟨hge, _⟩; rw [u8ToByte_toNat] at hge; omega
    simp [hnot]

private theorem message_be16_eq (bytes : Slice Std.U8) (at_ : Std.Usize)
    (hfit : at_.val + 1 < bytes.length) :
    ∃ v, message.be16 bytes at_ = ok v ∧
      v.val = Dns.be16 (bytes.val.map u8ToByte) at_.val := by
  have h0lt : at_.val < bytes.val.length := by change at_.val < bytes.length; omega
  have h1lt : at_.val + 1 < bytes.val.length := by change at_.val + 1 < bytes.length; omega
  obtain ⟨at1, hat1, hat1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
  have hat1_eq : at1.val = at_.val + 1 := by simpa using hat1v
  have hoct0 : message.octet bytes at_ = ok (bytes.val[at_.val]'h0lt) := by
    unfold message.octet
    have hlt : at_ < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using h0lt)]
  have hoct1 : message.octet bytes at1 = ok (bytes.val[at_.val + 1]'h1lt) := by
    unfold message.octet
    have hlt : at1 < Slice.len bytes := by scalar_tac
    simp [hlt, Slice.index_usize, hat1_eq, List.getElem?_eq_getElem (by simpa using h1lt)]
  have hbe_val : Dns.be16 (bytes.val.map u8ToByte) at_.val =
      (bytes.val[at_.val]'h0lt).val * 256 + (bytes.val[at_.val + 1]'h1lt).val := by
    have hslice : Dns.slice (bytes.val.map u8ToByte) at_.val 2 =
        [u8ToByte (bytes.val[at_.val]'h0lt), u8ToByte (bytes.val[at_.val + 1]'h1lt)] := by
      simp [Dns.slice]
      have hdrop : (bytes.val.drop at_.val).take 2 =
          [bytes.val[at_.val]'h0lt, bytes.val[at_.val + 1]'h1lt] := by
        rw [List.drop_eq_getElem_cons h0lt, List.take_succ_cons,
          List.drop_eq_getElem_cons h1lt, List.take_succ_cons, List.take_zero]
      rw [← List.map_drop, ← List.map_take, hdrop]; rfl
    rw [Dns.be16, hslice, Dns.beNat]
    simp [List.foldl, u8ToByte_toNat]
  unfold message.be16
  obtain ⟨hi, hshl, hhiv0, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec
    (x := UScalar.cast .U16 (bytes.val[at_.val]'h0lt)) (y := 8#i32) (size := UScalar.size .U16)
    (by decide) (by decide) rfl)
  have hb0 : (bytes.val[at_.val]'h0lt).val < 256 := by scalar_tac
  have hb1 : (bytes.val[at_.val + 1]'h1lt).val < 256 := by scalar_tac
  have hcast0 : (UScalar.cast .U16 (bytes.val[at_.val]'h0lt)).val = (bytes.val[at_.val]'h0lt).val := by scalar_tac
  have hcast1 : (UScalar.cast .U16 (bytes.val[at_.val + 1]'h1lt)).val = (bytes.val[at_.val + 1]'h1lt).val := by scalar_tac
  have hhiv : hi.val = (bytes.val[at_.val]'h0lt).val * 256 := by
    rw [hcast0, Nat.shiftLeft_eq] at hhiv0
    have hsize : UScalar.size .U16 = 65536 := by rw [UScalar.size_def]; decide
    rw [hsize, show (8#i32).toNat = 8 by decide] at hhiv0
    rw [hhiv0, show (2 : Nat) ^ 8 = 256 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hi ||| UScalar.cast .U16 (bytes.val[at_.val + 1]'h1lt),
    by simp [hoct0, lift, bind_ok, hat1, hoct1, hshl], ?_⟩
  rw [hbe_val, UScalar.val_or, hhiv, hcast1]
  have hshift : (bytes.val[at_.val]'h0lt).val * 256 = (bytes.val[at_.val]'h0lt).val <<< 8 := by
    rw [Nat.shiftLeft_eq]
  rw [hshift, ← Nat.shiftLeft_add_eq_or_of_lt hb1, Nat.shiftLeft_eq]

private theorem label_is_loop_spec (here : Std.Usize) (a : Array Std.U8 255#usize)
    (mine : Std.Usize) (bytes : Slice Std.U8) (tag : Std.U8)
    (hHere : here.val + tag.val < bytes.length)
    (hMine : mine.val + tag.val < 255) :
    ∀ (rem : Nat) (k : Std.Usize), k.val + rem = tag.val + 1 →
      ∃ b, message.Message.label_is_loop here a mine bytes tag k = ok b ∧
        (b = true ↔ ∀ j, k.val ≤ j → ∀ (hj2 : j ≤ tag.val),
          Dns.foldCase (u8ToByte (bytes.val[here.val + j]'(by change here.val + j < bytes.length; omega))) =
          Dns.foldCase (u8ToByte (a.val[mine.val + j]'(by rw [a.property]; change mine.val + j < 255; omega)))) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk
    have hgt : ¬ (k <= UScalar.cast .Usize tag) := by scalar_tac
    refine ⟨true, by unfold message.Message.label_is_loop; simp only [lift, bind_ok, hgt, ↓reduceIte], ?_⟩
    exact ⟨fun _ _ hj1 hj2 => by omega, fun _ => rfl⟩
  | succ rem ih =>
    intro k hk
    have hle : k <= UScalar.cast .Usize tag := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok here k (by scalar_tac)
    have hi1_lt : i1.val < bytes.val.length := by change i1.val < bytes.length; omega
    have hoct : message.octet bytes i1 = ok (bytes.val[here.val + k.val]'(by change here.val + k.val < bytes.length; omega)) := by
      unfold message.octet
      have hlt : i1 < Slice.len bytes := by scalar_tac
      simp [hlt, Slice.index_usize, hi1v, List.getElem?_eq_getElem (by change here.val + k.val < bytes.val.length; omega)]
    obtain ⟨th, hth, hth_eq⟩ := fold_case_eq (bytes.val[here.val + k.val]'(by change here.val + k.val < bytes.length; omega))
    obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok mine k (by scalar_tac)
    have hi3_lt : i3 < 255#usize := by scalar_tac
    have hidx_lt : mine.val + k.val < a.val.length := by rw [a.property]; change mine.val + k.val < 255; omega
    have hidx : Array.index_usize a i3 = ok (a.val[mine.val + k.val]'hidx_lt) := by
      simp [Array.index_usize, Slice.index_usize, hi3v, List.getElem?_eq_getElem hidx_lt]
    obtain ⟨ou, hou, hou_eq⟩ := fold_case_eq (a.val[mine.val + k.val]'hidx_lt)
    by_cases hne : th = ou
    · obtain ⟨k1, hk1, hk1v⟩ := usize_add_ok k 1#usize (by scalar_tac)
      obtain ⟨b, hb, hbiff⟩ := ih k1 (by simp at hk1v; omega)
      refine ⟨b, ?_, ?_⟩
      · unfold message.Message.label_is_loop
        simp only [lift, bind_ok, hle, ↓reduceIte, hi1, hoct, hth, hi3, hi3_lt, hidx, hou, hne,
          bne_self_eq_false, Bool.false_eq_true, hk1, hb]
      · rw [hbiff]
        constructor
        · intro hall j hj1 hj2
          by_cases hjk : j = k.val
          · subst hjk
            rw [← hth_eq, ← hou_eq, hne]
          · exact hall j (by simp at hk1v; omega) hj2
        · intro hall j hj1 hj2
          exact hall j (by simp at hk1v; omega) hj2
    · have hbne : (th != ou) = true := by simp [bne, hne]
      refine ⟨false, ?_, ?_⟩
      · unfold message.Message.label_is_loop
        simp only [lift, bind_ok, hle, ↓reduceIte, hi1, hoct, hth, hi3, hi3_lt, hidx, hou, hbne]
      · constructor
        · intro hf; cases hf
        · intro hall
          have hkj := hall k.val (le_refl _) (by omega)
          rw [← hth_eq, ← hou_eq] at hkj
          have hval : th.val = ou.val := by
            have := congrArg UInt8.toNat hkj
            simpa [u8ToByte_toNat] using this
          exact False.elim (hne (UScalar.eq_of_val_eq hval))

private theorem name_flat_cons (l : Dns.Label) (ls : Dns.Name) :
    Dns.Name.flat (l :: ls) = l.length.toUInt8 :: (l ++ Dns.Name.flat ls) := by
  simp [Dns.Name.flat]

private theorem name_is_loop_spec {B : Type} {R : Std.Usize}
    (octInst : message.Octets B) (msg : message.Message B R)
    (bytes : Slice Std.U8) (nm : names.Name)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hNmLen : nm.len.val ≤ 255) :
    ∀ (rName qName : Dns.Name) (here mine fuel : Std.Usize),
      (∀ l ∈ rName, Dns.Label.Valid l) →
      (∀ l ∈ qName, Dns.Label.Valid l) →
      ((bytes.val.drop here.val).take (Dns.Name.flat rName).length).map u8ToByte = Dns.Name.flat rName →
      here.val + (Dns.Name.flat rName).length ≤ bytes.length →
      ((nm.wire.val.take nm.len.val).drop mine.val).map u8ToByte = Dns.Name.flat qName →
      rName.length + 1 ≤ fuel.val →
      ∃ b, message.Message.name_is_loop octInst msg.octets msg.question_at msg.question_end
        msg.records msg.answers msg.authorities msg.additionals nm bytes here mine fuel = ok b ∧
        (b = true ↔ Dns.Name.canon rName = Dns.Name.canon qName) := by
  intro rName
  induction rName with
  | nil =>
    intro qName here mine fuel _ hVQ hBR hFit hWQ hFuel
    have hflat0 : Dns.Name.flat [] = [0] := rfl
    rw [hflat0] at hBR hFit
    have hfuelPos : fuel > 0#usize := by scalar_tac
    obtain ⟨fuel1, hfuel1, -⟩ := usize_sub_ok fuel 1#usize (by scalar_tac)
    have hHereLt : here.val < bytes.val.length := by change here.val < bytes.length; simp at hFit; omega
    have hoctH : message.octet bytes here = ok (bytes.val[here.val]'hHereLt) := by
      unfold message.octet
      have hlt : here < Slice.len bytes := by scalar_tac
      simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using hHereLt)]
    have hTag0 : bytes.val[here.val]'hHereLt = 0#u8 := by
      simp only [List.length_singleton] at hBR
      have h1 : ((bytes.val.drop here.val).take 1).map u8ToByte = [u8ToByte (bytes.val[here.val]'hHereLt)] := by
        rw [List.drop_eq_getElem_cons hHereLt, List.take_succ_cons, List.take_zero]; rfl
      rw [h1] at hBR
      have h0 : u8ToByte (bytes.val[here.val]'hHereLt) = 0 := List.head_eq_of_cons_eq hBR
      exact UScalar.eq_of_val_eq (by simpa [u8ToByte_toNat] using congrArg UInt8.toNat h0)
    have hMineLt : mine.val < nm.len.val := by
      have hlen_eq := congrArg List.length hWQ
      simp [List.length_map, List.length_drop, List.length_take, nm.wire.property] at hlen_eq
      have hpos : 0 < (Dns.Name.flat qName).length := by
        cases qName <;> simp [Dns.Name.flat]
      omega
    have hMineGe : ¬ (mine >= UScalar.cast .Usize nm.len) := by scalar_tac
    have hMine255 : mine.val < 255 := by omega
    have hMineWireLt : mine.val < nm.wire.val.length := by rw [nm.wire.property]; exact hMine255
    have hIdxM : Array.index_usize nm.wire mine = ok (nm.wire.val[mine.val]'hMineWireLt) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hMineWireLt]
    have hHeadQ : ((nm.wire.val.take nm.len.val).drop mine.val).head? =
        some (nm.wire.val[mine.val]'hMineWireLt) := by
      have hlt : mine.val < (nm.wire.val.take nm.len.val).length := by
        simp [List.length_take, nm.wire.property]; omega
      rw [List.drop_eq_getElem_cons hlt, List.head?_cons, List.getElem_take]
    cases qName with
    | nil =>
      have hWire0 : nm.wire.val[mine.val]'hMineWireLt = 0#u8 := by
        have hhd := congrArg List.head? hWQ
        rw [List.head?_map, hHeadQ] at hhd
        simp [Dns.Name.flat] at hhd
        exact UScalar.eq_of_val_eq (by simpa [u8ToByte_toNat] using congrArg UInt8.toNat hhd)
      have hloop : message.Message.label_is_loop here nm.wire mine bytes 0#u8 1#usize = ok true := by
        unfold message.Message.label_is_loop
        simp only [lift, bind_ok, show ¬ (1#usize <= UScalar.cast .Usize 0#u8) by scalar_tac, ↓reduceIte]
      have hlbl : message.Message.label_is octInst msg here nm mine = ok true := by
        unfold message.Message.label_is
        simp only [hoct, lift, bind_ok, hMineGe, ↓reduceIte, hoctH, hTag0, hIdxM, hWire0,
          bne_self_eq_false, Bool.false_eq_true, hloop]
      refine ⟨true, ?_, ?_⟩
      · unfold message.Message.name_is_loop
        simp only [hfuelPos, ↓reduceIte, hfuel1, bind_ok, hoctH, hTag0,
          show ¬ (0#u8 >= 192#u8) by decide, hlbl]
      · simp [Dns.Name.canon]
    | cons l ls =>
      have hlV := hVQ l (List.mem_cons_self ..)
      have hWireNe : nm.wire.val[mine.val]'hMineWireLt ≠ 0#u8 := by
        have hhd := congrArg List.head? hWQ
        rw [List.head?_map, hHeadQ, name_flat_cons] at hhd
        simp at hhd
        intro heq
        have h0 := congrArg UInt8.toNat hhd
        rw [heq] at h0
        have hlt256 : l.length < 256 := by have := hlV.2; omega
        have hmod : l.length.toUInt8.toNat = l.length := by
          simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
        rw [hmod] at h0
        have : (u8ToByte 0#u8).toNat = 0 := rfl
        have := hlV.1; omega
      have hbne : ((nm.wire.val[mine.val]'hMineWireLt) != 0#u8) = true := by simp [bne, hWireNe]
      have hlbl : message.Message.label_is octInst msg here nm mine = ok false := by
        unfold message.Message.label_is
        simp only [hoct, lift, bind_ok, hMineGe, ↓reduceIte, hoctH, hTag0, hIdxM, hbne]
      refine ⟨false, ?_, ?_⟩
      · unfold message.Message.name_is_loop
        simp only [hfuelPos, ↓reduceIte, hfuel1, bind_ok, hoctH, hTag0,
          show ¬ (0#u8 >= 192#u8) by decide, hlbl, Bool.false_eq_true]
      · simp [Dns.Name.canon]
  | cons l1 ls1 ih =>
    intro qName here mine fuel hVR hVQ hBR hFit hWQ hFuel
    have hl1V := hVR l1 (List.mem_cons_self ..)
    have hlt1 : l1.length < 256 := by have := hl1V.2; omega
    have hmod1 : l1.length.toUInt8.toNat = l1.length := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
    have hfuelPos : fuel > 0#usize := by scalar_tac
    obtain ⟨fuel1, hfuel1, hfuel1v⟩ := usize_sub_ok fuel 1#usize (by scalar_tac)
    have hLenFlat1 : (Dns.Name.flat (l1 :: ls1)).length = 1 + l1.length + (Dns.Name.flat ls1).length := by
      rw [name_flat_cons]; simp; omega
    have hHereLt : here.val < bytes.val.length := by
      change here.val < bytes.length; omega
    have hoctH : message.octet bytes here = ok (bytes.val[here.val]'hHereLt) := by
      unfold message.octet
      have hlt : here < Slice.len bytes := by scalar_tac
      simp [hlt, Slice.index_usize, List.getElem?_eq_getElem (by simpa using hHereLt)]
    set tag := bytes.val[here.val]'hHereLt
    have hTagVal : tag.val = l1.length := by
      have hhd := congrArg List.head? hBR
      have hTakePos : 0 < (Dns.Name.flat (l1 :: ls1)).length := by omega
      have hDropHead : ((bytes.val.drop here.val).take (Dns.Name.flat (l1 :: ls1)).length).head? = some tag := by
        cases hlen : (Dns.Name.flat (l1 :: ls1)).length with
        | zero => omega
        | succ m =>
          rw [List.drop_eq_getElem_cons hHereLt, List.take_succ_cons, List.head?_cons]
      rw [List.head?_map, hDropHead, name_flat_cons] at hhd
      simp at hhd
      have := congrArg UInt8.toNat hhd
      rwa [u8ToByte_toNat, hmod1] at this
    have hNotPtr : ¬ (tag >= 192#u8) := by have := hl1V.2; scalar_tac
    have hNotZero : tag ≠ 0#u8 := by
      intro h; have : tag.val = 0 := by rw [h]; rfl
      have := hl1V.1; omega
    have hMineLt : mine.val < nm.len.val := by
      have hlen_eq := congrArg List.length hWQ
      simp [List.length_map, List.length_drop, List.length_take, nm.wire.property] at hlen_eq
      have hpos : 0 < (Dns.Name.flat qName).length := by
        cases qName <;> simp [Dns.Name.flat]
      omega
    have hMineGe : ¬ (mine >= UScalar.cast .Usize nm.len) := by scalar_tac
    have hMine255 : mine.val < 255 := by omega
    have hMineWireLt : mine.val < nm.wire.val.length := by rw [nm.wire.property]; exact hMine255
    have hIdxM : Array.index_usize nm.wire mine = ok (nm.wire.val[mine.val]'hMineWireLt) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hMineWireLt]
    have hHeadQ : ((nm.wire.val.take nm.len.val).drop mine.val).head? =
        some (nm.wire.val[mine.val]'hMineWireLt) := by
      have hlt : mine.val < (nm.wire.val.take nm.len.val).length := by
        simp [List.length_take, nm.wire.property]; omega
      rw [List.drop_eq_getElem_cons hlt, List.head?_cons, List.getElem_take]
    cases qName with
    | nil =>
      have hWire0 : nm.wire.val[mine.val]'hMineWireLt = 0#u8 := by
        have hhd := congrArg List.head? hWQ
        rw [List.head?_map, hHeadQ] at hhd
        simp [Dns.Name.flat] at hhd
        exact UScalar.eq_of_val_eq (by simpa [u8ToByte_toNat] using congrArg UInt8.toNat hhd)
      have hNeTag : nm.wire.val[mine.val]'hMineWireLt ≠ tag := by
        rw [hWire0]; exact hNotZero.symm
      have hbne : ((nm.wire.val[mine.val]'hMineWireLt) != tag) = true := by simp [bne, hNeTag]
      have hlbl : message.Message.label_is octInst msg here nm mine = ok false := by
        unfold message.Message.label_is
        simp only [hoct, lift, bind_ok, hMineGe, ↓reduceIte, hoctH, hIdxM, hbne]
      refine ⟨false, ?_, ?_⟩
      · unfold message.Message.name_is_loop
        simp only [hfuelPos, ↓reduceIte, hfuel1, bind_ok, hoctH, hNotPtr, hlbl, Bool.false_eq_true]
      · simp [Dns.Name.canon]
    | cons l2 ls2 =>
      have hl2V := hVQ l2 (List.mem_cons_self ..)
      have hlt2 : l2.length < 256 := by have := hl2V.2; omega
      have hmod2 : l2.length.toUInt8.toNat = l2.length := by
        simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
      have hWireVal : (nm.wire.val[mine.val]'hMineWireLt).val = l2.length := by
        have hhd := congrArg List.head? hWQ
        rw [List.head?_map, hHeadQ, name_flat_cons] at hhd
        simp at hhd
        have := congrArg UInt8.toNat hhd
        rwa [u8ToByte_toNat, hmod2] at this
      by_cases hLenEq : l1.length = l2.length
      · have hWireEq : nm.wire.val[mine.val]'hMineWireLt = tag :=
          UScalar.eq_of_val_eq (by omega)
        have hLenFlat2 : (Dns.Name.flat (l2 :: ls2)).length = 1 + l2.length + (Dns.Name.flat ls2).length := by
          rw [name_flat_cons]; simp; omega
        have hMineFit : mine.val + tag.val < 255 := by
          have hlen_eq := congrArg List.length hWQ
          simp [List.length_map, List.length_drop, List.length_take, nm.wire.property] at hlen_eq
          have hpos2 : 0 < (Dns.Name.flat ls2).length := by cases ls2 <;> simp [Dns.Name.flat]
          omega
        have hHereFit : here.val + tag.val < bytes.length := by
          have hpos1 : 0 < (Dns.Name.flat ls1).length := by cases ls1 <;> simp [Dns.Name.flat]
          omega
        obtain ⟨bl, hbl, hbl_iff⟩ := label_is_loop_spec here nm.wire mine bytes tag
          hHereFit hMineFit tag.val 1#usize (by simp; omega)
        have hlbl : message.Message.label_is octInst msg here nm mine = ok bl := by
          unfold message.Message.label_is
          simp only [hoct, lift, bind_ok, hMineGe, ↓reduceIte, hoctH, hIdxM, hWireEq,
            bne_self_eq_false, Bool.false_eq_true, hbl]
        have hBytesElem : ∀ j (hj : j < l1.length),
            u8ToByte (bytes.val[here.val + 1 + j]'(by change here.val + 1 + j < bytes.length; omega)) = l1[j]'hj := by
          intro j hj
          have hget := congrArg (fun xs => xs[1 + j]?) hBR
          have hj_flat : 1 + j < (Dns.Name.flat (l1 :: ls1)).length := by omega
          have hblen : bytes.val.length = bytes.length := rfl
          have h_lhs : (((bytes.val.drop here.val).take (Dns.Name.flat (l1 :: ls1)).length).map u8ToByte)[1 + j]? =
              some (u8ToByte (bytes.val[here.val + 1 + j]'(by omega))) := by
            rw [List.getElem?_map, List.getElem?_take_of_lt hj_flat, List.getElem?_drop,
              show here.val + (1 + j) = here.val + 1 + j by omega,
              List.getElem?_eq_getElem (by omega)]
            rfl
          have h_rhs : (Dns.Name.flat (l1 :: ls1))[1 + j]? = some (l1[j]'hj) := by
            rw [name_flat_cons, show 1 + j = j + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
          rw [h_lhs, h_rhs] at hget
          exact Option.some.inj hget
        have hWireElem : ∀ j (hj : j < l2.length),
            u8ToByte (nm.wire.val[mine.val + 1 + j]'(by rw [nm.wire.property]; change mine.val + 1 + j < 255; omega)) = l2[j]'hj := by
          intro j hj
          have hget := congrArg (fun xs => xs[1 + j]?) hWQ
          have hlen_eq := congrArg List.length hWQ
          simp [List.length_map, List.length_drop, List.length_take, nm.wire.property] at hlen_eq
          have hlt_nm : mine.val + 1 + j < nm.len.val := by omega
          have hlt_w : mine.val + 1 + j < nm.wire.val.length := by rw [nm.wire.property]; change mine.val + 1 + j < 255; omega
          have h_lhs : (((nm.wire.val.take nm.len.val).drop mine.val).map u8ToByte)[1 + j]? =
              some (u8ToByte (nm.wire.val[mine.val + 1 + j]'hlt_w)) := by
            rw [List.getElem?_map, List.getElem?_drop,
              show mine.val + (1 + j) = mine.val + 1 + j by omega,
              List.getElem?_take_of_lt hlt_nm, List.getElem?_eq_getElem hlt_w]
            rfl
          have h_rhs : (Dns.Name.flat (l2 :: ls2))[1 + j]? = some (l2[j]'hj) := by
            rw [name_flat_cons, show 1 + j = j + 1 by omega, List.getElem?_cons_succ,
              List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
          rw [h_lhs, h_rhs] at hget
          exact Option.some.inj hget
        have hLblEqIff : bl = true ↔ l1.map Dns.foldCase = l2.map Dns.foldCase := by
          rw [hbl_iff]
          constructor
          · intro hall
            apply List.ext_getElem (by simp [hLenEq])
            intro j hj1 hj2
            simp only [List.length_map] at hj1 hj2
            simp only [List.getElem_map]
            have hstep := hall (1 + j) (by simp) (by omega)
            have h1 := hBytesElem j hj1
            have h2 := hWireElem j hj2
            have ha1 : here.val + (1 + j) = here.val + 1 + j := by omega
            have ha2 : mine.val + (1 + j) = mine.val + 1 + j := by omega
            simp only [ha1, ha2, h1, h2] at hstep
            exact hstep
          · intro hmap j hj1 hj2
            have hj' : j - 1 < l1.length := by simp at hj1; omega
            have hj2' : j - 1 < l2.length := by omega
            have h1 := hBytesElem (j - 1) hj'
            have h2 := hWireElem (j - 1) hj2'
            have heq := congrArg (fun xs => xs[j - 1]?) hmap
            simp [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj2'] at heq
            have hidx1 : here.val + j = here.val + 1 + (j - 1) := by simp at hj1; omega
            have hidx2 : mine.val + j = mine.val + 1 + (j - 1) := by simp at hj1; omega
            simp only [hidx1, hidx2]
            rw [h1, h2, heq]
        cases bl with
        | false =>
          refine ⟨false, ?_, ?_⟩
          · unfold message.Message.name_is_loop
            simp only [hfuelPos, ↓reduceIte, hfuel1, bind_ok, hoctH, hNotPtr, hlbl, Bool.false_eq_true]
          · constructor
            · intro h; cases h
            · intro hcanon
              simp only [Dns.Name.canon, Dns.Label.canon, List.map_cons, List.cons.injEq] at hcanon
              exact absurd (hLblEqIff.mpr hcanon.1) (by decide)
        | true =>
          have hL1EqL2 : l1.map Dns.foldCase = l2.map Dns.foldCase := hLblEqIff.mp rfl
          obtain ⟨step, hstep, hstepv⟩ := usize_add_ok (UScalar.cast .Usize tag) 1#usize (by scalar_tac)
          have hstep_eq : step.val = tag.val + 1 := by simp at hstepv; scalar_tac
          obtain ⟨here1, hhere1, hhere1v⟩ := usize_add_ok here step (by scalar_tac)
          obtain ⟨mine1, hmine1, hmine1v⟩ := usize_add_ok mine step (by scalar_tac)
          have hBR1 : ((bytes.val.drop here1.val).take (Dns.Name.flat ls1).length).map u8ToByte = Dns.Name.flat ls1 := by
            have hd := congrArg (List.drop (1 + l1.length)) hBR
            rw [← List.map_drop, List.drop_take, List.drop_drop, hLenFlat1, name_flat_cons] at hd
            have hsub1 : 1 + l1.length + (Dns.Name.flat ls1).length - (1 + l1.length) = (Dns.Name.flat ls1).length := by omega
            rw [hsub1, show here.val + (1 + l1.length) = here1.val by omega] at hd
            rw [show 1 + l1.length = l1.length + 1 by omega, List.drop_succ_cons,
              List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append] at hd
            exact hd
          have hWQ1 : ((nm.wire.val.take nm.len.val).drop mine1.val).map u8ToByte = Dns.Name.flat ls2 := by
            have hd := congrArg (List.drop (1 + l2.length)) hWQ
            rw [← List.map_drop, List.drop_drop, name_flat_cons] at hd
            rw [show mine.val + (1 + l2.length) = mine1.val by omega,
              show 1 + l2.length = l2.length + 1 by omega, List.drop_succ_cons,
              List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append] at hd
            exact hd
          obtain ⟨b, hb, hb_iff⟩ := ih ls2 here1 mine1 fuel1
            (fun l hl => hVR l (List.mem_cons_of_mem _ hl))
            (fun l hl => hVQ l (List.mem_cons_of_mem _ hl))
            hBR1 (by omega) hWQ1 (by simp at hFuel hfuel1v; omega)
          refine ⟨b, ?_, ?_⟩
          · unfold message.Message.name_is_loop
            simp only [hfuelPos, ↓reduceIte, hfuel1, bind_ok, hoctH, hNotPtr, hlbl, hNotZero, lift,
              hstep, hhere1, hmine1, hb]
          · rw [hb_iff]
            simp [Dns.Name.canon, Dns.Label.canon, hL1EqL2]
      · have hWireNe : nm.wire.val[mine.val]'hMineWireLt ≠ tag := by
          intro h; have := congrArg UScalar.val h; omega
        have hbne : ((nm.wire.val[mine.val]'hMineWireLt) != tag) = true := by simp [bne, hWireNe]
        have hlbl : message.Message.label_is octInst msg here nm mine = ok false := by
          unfold message.Message.label_is
          simp only [hoct, lift, bind_ok, hMineGe, ↓reduceIte, hoctH, hIdxM, hbne]
        refine ⟨false, ?_, ?_⟩
        · unfold message.Message.name_is_loop
          simp only [hfuelPos, ↓reduceIte, hfuel1, bind_ok, hoctH, hNotPtr, hlbl, Bool.false_eq_true]
        · constructor
          · intro h; cases h
          · intro hcanon
            simp only [Dns.Name.canon, List.map_cons, List.cons.injEq] at hcanon
            have := congrArg List.length hcanon.1
            simp only [Dns.Label.canon, List.length_map] at this
            exact False.elim (hLenEq this)

/-- RFC 1035 2.3.3, RFC 5452 9.1, RFC 7766 7: on a 1-question response (`QDCOUNT = 1`)
with an uncompressed question name, `reply::question_fits` accepts the response iff
the response's question matches the pending lookup's question (`Dns.QuestionMatches`,
hence `Dns.Pairwise₂ Dns.QuestionMatches [qq] [rq]`), checking QTYPE, QCLASS, and
case-insensitive QNAME equivalence. -/
theorem question_fits_one_rfc {B : Type} {R S A : Std.Usize}
    (octInst : message.Octets B) (msg : message.Message B R)
    (route : Route) (p : Pending S A)
    (bytes : Slice Std.U8) (qq rq : Dns.Question)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hqd1 : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4 = 1)
    (hAtEnd : msg.question_at.val + (Dns.Name.flat rq.qname).length + 4 = msg.question_end.val)
    (hEndLen : msg.question_end.val ≤ bytes.length)
    (hValidQ : Dns.Name.Valid qq.qname)
    (hValidR : Dns.Name.Valid rq.qname)
    (hNmLen : p.current.len.val ≤ 255)
    (hQName : (p.current.wire.val.take p.current.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) = Dns.Name.flat qq.qname)
    (hRName : ((bytes.val.drop msg.question_at.val).take (Dns.Name.flat rq.qname).length).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
      Dns.Name.flat rq.qname)
    (hRType : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) (msg.question_end.val - 4) = rq.qtype.val)
    (hRClass : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) (msg.question_end.val - 2) = rq.qclass.val)
    (hQType : p.request.question.qtype.val = qq.qtype.val)
    (hQClass : p.request.question.qclass.val = qq.qclass.val) :
    ∃ fits, reply.question_fits octInst msg route p = ok fits ∧
      (fits = true ↔ Dns.QuestionMatches qq rq) ∧
      (fits = true ↔ Dns.Pairwise₂ Dns.QuestionMatches [qq] [rq]) := by
  have hfn : (fun b : Std.U8 => UInt8.ofBitVec b.bv) = u8ToByte := rfl
  rw [hfn] at hqd1 hQName hRName hRType hRClass
  obtain ⟨qc, hqc_be, hqcv⟩ := message_be16_eq bytes 4#usize (by scalar_tac)
  have hqc1 : qc = 1#u16 := UScalar.eq_of_val_eq (by rw [hqcv, show (4#usize).val = 4 from rfl, hqd1]; rfl)
  have hqc : message.Message.question_count octInst msg = ok 1#u16 := by
    unfold message.Message.question_count
    simp [hoct, hqc_be, hqc1]
  have hEndGe4 : ¬ (UScalar.cast .Usize msg.question_end < 4#usize) := by scalar_tac
  obtain ⟨atT, hatT, hatTv⟩ := usize_sub_ok (UScalar.cast .Usize msg.question_end) 4#usize (by scalar_tac)
  obtain ⟨atC, hatC, hatCv⟩ := usize_sub_ok (UScalar.cast .Usize msg.question_end) 2#usize (by scalar_tac)
  have hatT_eq : atT.val = msg.question_end.val - 4 := by
    have : (UScalar.cast .Usize msg.question_end).val = msg.question_end.val := by scalar_tac
    simp at hatTv; omega
  have hatC_eq : atC.val = msg.question_end.val - 2 := by
    have : (UScalar.cast .Usize msg.question_end).val = msg.question_end.val := by scalar_tac
    simp at hatCv; omega
  obtain ⟨wt, hwt, hwtv⟩ := message_be16_eq bytes atT (by omega)
  obtain ⟨wc, hwc, hwcv⟩ := message_be16_eq bytes atC (by omega)
  have hwt_val : wt.val = rq.qtype.val := by rw [hwtv, hatT_eq, hRType]
  have hwc_val : wc.val = rq.qclass.val := by rw [hwcv, hatC_eq, hRClass]
  have hPair : ∀ b : Bool, (b = true ↔ Dns.QuestionMatches qq rq) →
      (b = true ↔ Dns.Pairwise₂ Dns.QuestionMatches [qq] [rq]) := by
    intro b h; simpa [Dns.Pairwise₂] using h
  have h1ne0 : ¬ (1#u16 = 0#u16) := by decide
  by_cases ht : wt = p.request.question.qtype
  · have hqtEq : qq.qtype = rq.qtype := Fin.ext (by have := congrArg UScalar.val ht; omega)
    by_cases hc : wc = p.request.question.qclass
    · have hqcEq : qq.qclass = rq.qclass := Fin.ext (by have := congrArg UScalar.val hc; omega)
      have hFlatGe : rq.qname.length + 1 ≤ (Dns.Name.flat rq.qname).length := by
        induction rq.qname with
        | nil => decide
        | cons l ls ih => rw [name_flat_cons]; simp; omega
      have hFuel : rq.qname.length + 1 ≤ (Slice.len bytes).val := by
        have : (Slice.len bytes).val = bytes.length := by scalar_tac
        omega
      have hAtCast : (UScalar.cast .Usize msg.question_at).val = msg.question_at.val := by scalar_tac
      obtain ⟨b, hb, hb_iff⟩ := name_is_loop_spec octInst msg bytes p.current hoct hNmLen
        rq.qname qq.qname (UScalar.cast .Usize msg.question_at) 0#usize (Slice.len bytes)
        hValidR.1 hValidQ.1
        (by rw [hAtCast]; exact hRName)
        (by rw [hAtCast]; omega)
        (by simpa using hQName) hFuel
      have hres : reply.question_fits octInst msg route p = ok b := by
        unfold reply.question_fits message.Message.question_is message.Message.name_is
        simp only [hqc, bind_ok, h1ne0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
          lift, hEndGe4, hoct, hatT, hwt, ht, hatC, hwc, hc, hb]
      have hiff : b = true ↔ Dns.QuestionMatches qq rq := by
        rw [hb_iff]
        unfold Dns.QuestionMatches Dns.Name.Equiv
        exact ⟨fun h => ⟨h.symm, hqtEq, hqcEq⟩, fun h => h.1.symm⟩
      exact ⟨b, hres, hiff, hPair b hiff⟩
    · have hbneC : (wc != p.request.question.qclass) = true := by simp [bne, hc]
      have hres : reply.question_fits octInst msg route p = ok false := by
        unfold reply.question_fits message.Message.question_is
        simp only [hqc, bind_ok, h1ne0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
          lift, hEndGe4, hoct, hatT, hwt, ht, hatC, hwc, hbneC]
      have hiff : false = true ↔ Dns.QuestionMatches qq rq := by
        constructor
        · intro h; cases h
        · intro h; exact False.elim (hc (UScalar.eq_of_val_eq (by have := congrArg Fin.val h.2.2; omega)))
      exact ⟨false, hres, hiff, hPair false hiff⟩
  · have hbneT : (wt != p.request.question.qtype) = true := by simp [bne, ht]
    have hres : reply.question_fits octInst msg route p = ok false := by
      unfold reply.question_fits message.Message.question_is
      simp only [hqc, bind_ok, h1ne0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
        lift, hEndGe4, hoct, hatT, hwt, hbneT]
    have hiff : false = true ↔ Dns.QuestionMatches qq rq := by
      constructor
      · intro h; cases h
      · intro h; exact False.elim (ht (UScalar.eq_of_val_eq (by have := congrArg Fin.val h.2.1; omega)))
    exact ⟨false, hres, hiff, hPair false hiff⟩

/-- RFC 5452 9.1 and RFC 1035 4.1.1: combining `reply::Answers::test` and
`reply::question_fits` on a 1-question UDP query/reply pair establishes full
`Dns.ResolverResponseMatches` (endpoints, ID, QR, and `Pairwise₂ QuestionMatches`
on the non-empty question section) and `Dns.ResponseMatches`. -/
theorem reply_matches_udp_rfc {B : Type} {R S A : Std.Usize}
    (octInst : message.Octets B) (msg : message.Message B R) (p : Pending S A)
    (qLocal qRemote rLocal rRemote : Endpoint)
    (qid rid : Std.U16) (opt : Option Std.U16) (sent : Std.U64) (size : Std.Usize)
    (bytes : Slice Std.U8) (q r : Dns.Message) (qq rq : Dns.Question)
    (hoct : octInst.octets msg.octets = ok bytes)
    (hlen : 12 ≤ bytes.length)
    (hqd1 : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) 4 = 1)
    (hAtEnd : msg.question_at.val + (Dns.Name.flat rq.qname).length + 4 = msg.question_end.val)
    (hEndLen : msg.question_end.val ≤ bytes.length)
    (hValidQ : Dns.Name.Valid qq.qname)
    (hValidR : Dns.Name.Valid rq.qname)
    (hNmLen : p.current.len.val ≤ 255)
    (hQName : (p.current.wire.val.take p.current.len.val).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) = Dns.Name.flat qq.qname)
    (hRName : ((bytes.val.drop msg.question_at.val).take (Dns.Name.flat rq.qname).length).map (fun b : Std.U8 => UInt8.ofBitVec b.bv) =
      Dns.Name.flat rq.qname)
    (hRType : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) (msg.question_end.val - 4) = rq.qtype.val)
    (hRClass : Dns.be16 (bytes.val.map (fun b : Std.U8 => UInt8.ofBitVec b.bv)) (msg.question_end.val - 2) = rq.qclass.val)
    (hQType : p.request.question.qtype.val = qq.qtype.val)
    (hQClass : p.request.question.qclass.val = qq.qclass.val)
    (hqQ : q.question = [qq]) (hrQ : r.question = [rq])
    (hqqr : q.header.qr = false) (hrqr : r.header.qr = true)
    (hqid : q.header.id.val = qid.val) (hrid : r.header.id.val = rid.val) :
    ∃ b1 b2,
      reply.Answers.Insts.Fictionet_engine_dnsTableTestAttempt.test
        { route := .Udp rLocal rRemote, id := rid, size }
        { route := .Udp qLocal qRemote, id := qid, opt, sent } = ok b1 ∧
      reply.question_fits octInst msg (.Udp rLocal rRemote) p = ok b2 ∧
      ((b1 && b2) = true →
        Dns.ResolverResponseMatches epOf(qLocal) epOf(qRemote) epOf(rRemote) epOf(rLocal) q r ∧
        Dns.ResponseMatches q r) ∧
      (rRemote.port = qRemote.port →
        (match opt with
          | some s => ∀ o : Dns.Opt, o.udpPayloadSize.val = s.val → size.val ≤ Dns.Opt.payloadSize o
          | none => size.val ≤ 512) →
        Dns.ResolverResponseMatches epOf(qLocal) epOf(qRemote) epOf(rRemote) epOf(rLocal) q r →
        (b1 && b2) = true) := by
  obtain ⟨b1, hb1, hb1_iff⟩ := answers_udp_rfc qLocal qRemote rLocal rRemote qid rid opt sent size
  obtain ⟨b2, hb2, hb2_qm, hb2_pw⟩ := question_fits_one_rfc octInst msg (.Udp rLocal rRemote) p
    bytes qq rq hoct hlen hqd1 hAtEnd hEndLen hValidQ hValidR hNmLen hQName hRName hRType hRClass hQType hQClass
  refine ⟨b1, b2, hb1, hb2, ?_, ?_⟩
  · intro hand
    rw [Bool.and_eq_true] at hand
    obtain ⟨hid, hl, hr, -⟩ := hb1_iff.mp hand.1
    have hpw := hb2_pw.mp hand.2
    have hIdEq : r.header.id = q.header.id := Fin.ext (by have := congrArg UScalar.val hid; omega)
    have hrAddr : (epOf(rRemote)).addr = (epOf(qRemote)).addr := congrArg Dns.Endpoint.addr hr.symm
    have hlAddr : (epOf(rLocal)).addr = (epOf(qLocal)).addr := congrArg Dns.Endpoint.addr hl.symm
    have hlPort : (epOf(rLocal)).port = (epOf(qLocal)).port := congrArg Dns.Endpoint.port hl.symm
    refine ⟨⟨hqqr, hrqr, hrAddr, hlAddr, hlPort, hIdEq, by rw [hqQ, hrQ]; exact hpw⟩,
      ⟨hrqr, hIdEq, fun _ => by rw [hqQ, hrQ]; exact hpw⟩⟩
  · intro hport hsz hrm
    rw [Bool.and_eq_true]
    obtain ⟨-, -, hrAddr, hlAddr, hlPort, hid, hpw⟩ := hrm
    have hidU : qid = rid := UScalar.eq_of_val_eq (by have := congrArg Fin.val hid; omega)
    have hlEq : epOf(qLocal) = epOf(rLocal) := by
      cases h1 : epOf(qLocal); cases h2 : epOf(rLocal)
      rw [h1, h2] at hlAddr hlPort
      exact congrArg₂ Dns.Endpoint.mk hlAddr.symm hlPort.symm
    have hrEq : epOf(qRemote) = epOf(rRemote) := by
      have hrPort : (epOf(qRemote)).port = (epOf(rRemote)).port := by
        apply Fin.ext; exact congrArg UScalar.val hport.symm
      cases h1 : epOf(qRemote); cases h2 : epOf(rRemote)
      rw [h1, h2] at hrAddr hrPort
      exact congrArg₂ Dns.Endpoint.mk hrAddr.symm hrPort
    rw [hqQ, hrQ] at hpw
    exact ⟨hb1_iff.mpr ⟨hidU, hlEq, hrEq, hsz⟩, hb2_pw.mpr hpw⟩

end DnsEngineReply
