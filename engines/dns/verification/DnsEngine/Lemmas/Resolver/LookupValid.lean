import FictionetEngineDns
import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.EndpointSame
import DnsEngine.Effect.Lookup.Valid
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Lemmas.Names.NameValid
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Record.Notation

/-! # `lookup::valid` against `rfc/dns`

`lookup_valid_rfc`: `lookup::valid` accepts a request only if its QNAME is
`Dns.Name.Valid`, it is not a zone transfer (`Dns.AxfrQueryTransportOk`), it
has a server, and every configured server is `Dns.Endpoint.Valid`
(RFC 1035 2.3.4, 4.2.1, RFC 791, RFC 8200). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineRetry

variable {S : Std.Usize}

/-- RFC 1035 2.3.4, 4.2.1 and RFC 791/8200: `lookup::valid` accepts a request
only when its QNAME is `Dns.Name.Valid`, it is never AXFR (so
`Dns.AxfrQueryTransportOk` holds even over UDP), it has at least one server,
and every server meets `Dns.Endpoint.Valid`. -/
theorem lookup_valid_rfc (req : Lookup S)
    (hok : lookup.valid req = ok true) :
    (∃ n : Dns.Name, Dns.Name.Valid n ∧
      (req.question.name.wire.val.take req.question.name.len.val).map
        (fun b : Std.U8 => UInt8.ofBitVec b.bv) = Dns.Name.flat n) ∧
    (∀ (m : Dns.Message) (qn : Dns.Question), m.question = [qn] →
      qn.qtype.val = req.question.qtype.val → Dns.AxfrQueryTransportOk m .udp) ∧
    0 < min req.server_count.val S.val ∧
    (∀ i (hi : i < S.val), i < min req.server_count.val S.val →
      Dns.Endpoint.Valid epOf(req.servers.val[i]'(by rw [req.servers.property]; exact hi))) := by
  obtain ⟨bn, hbn, hbn_iff⟩ := DnsEngineNames.name_valid_rfc req.question.name
  have hv : ∀ e : Endpoint, ∃ b, Endpoint.valid e = ok b ∧
      (b = true ↔ Dns.Endpoint.Valid epOf(e)) := fun e => DnsEngineConfig.endpoint_valid_rfc e
  have heq := DnsEffect.Lookup.valid_eq req bn hbn (fun e => Classical.choose (hv e))
    DnsEffect.Lib.endpointSame (fun e _ => (Classical.choose_spec (hv e)).1)
    (fun a _ b _ => DnsEffect.Lib.endpoint_same_eq a b)
  rw [hok] at heq
  have hall := (DnsEffect.Lib.ok_inj heq).symm
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨⟨hbn_t, htr⟩, hnz⟩, hok_s⟩ := hall
  have hcv := DnsEffect.Lookup.serverCount_val req
  have hnz' : (DnsEffect.Lookup.serverCount req).val ≠ 0 := of_decide_eq_true hnz
  refine ⟨hbn_iff.mp hbn_t, ?_, by omega, ?_⟩
  · intro m qn hmq hqt hax
    obtain ⟨q', hq', hq'ax⟩ := hax
    rw [hmq, List.mem_singleton] at hq'
    subst hq'
    have h252 : req.question.qtype = 252#u16 :=
      UScalar.eq_of_val_eq (by rw [← hqt, hq'ax]; rfl)
    have htt : DnsEffect.Lookup.transferType req = true := by
      simp [DnsEffect.Lookup.transferType, h252]
    rw [htt] at htr
    exact absurd htr (by decide)
  · intro i hi hlt
    unfold DnsEffect.Lookup.serversOk at hok_s
    rw [List.all_eq_true] at hok_s
    have hok_i := hok_s i (List.mem_range.mpr (by omega))
    unfold DnsEffect.Lookup.serverOk at hok_i
    have hval := ((Bool.and_eq_true _ _).mp hok_i).1
    have hl : i < req.servers.val.length := by rw [req.servers.property]; exact hi
    have hget : req.servers.val.getD i Endpoint.ZERO = req.servers.val[i]'hl := by
      simp [List.getD, List.getElem?_eq_getElem hl]
    rw [hget] at hval
    exact (Classical.choose_spec (hv _)).2.mp hval

end DnsEngineRetry
