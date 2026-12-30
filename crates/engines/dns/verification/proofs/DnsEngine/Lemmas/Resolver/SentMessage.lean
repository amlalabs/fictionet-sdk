import DnsEngine.Effect.DnsMessage.ScratchNew
import DnsEngine.Lemmas.Resolver.QueryWire
import DnsEngine.Top.Resolver.Sends

/-! # The octets of a query keep the message rules

`query_message_ok`: what `query_wire` writes for a question is a query that `SentOk`
allows, so its rules on the message hold of every query the engine gives. -/

open Aeneas Aeneas.Std Result
open Dns

namespace DnsResolver

/-- A UDP-sized buffer for the query writer. -/
theorem buffer_512 : ∃ out : Slice U8, out.length = 512 := by
  refine ⟨⟨_, Aeneas.Data.ListN.ListN.fromList (List.replicate 512 (0#u8 : U8)), ?_⟩, ?_⟩
  · rw [List.length_replicate]; scalar_tac
  · simp only [Slice.length, Slice.val, Aeneas.Data.ListN.ListN.from_to_inverse,
      List.length_replicate]

/-- The query `s` asks `question` (its name, QTYPE and QCLASS). For a valid name, no
zone-transfer QTYPE and an OPT offer the host can receive, its standard query keeps
the message rules of `SentOk`. -/
theorem query_message_ok (question : fictionet_engine_dns.Question) (s : Sent) (route : Route)
    (hqn : s.qname = DnsQueryWire.nameOf question) (hqt : s.qtype = question.qtype)
    (hqc : s.qclass = question.qclass)
    (hname : ∃ n, Name.Valid n ∧ DnsQueryWire.nameOf question = Name.flat n)
    (hq : question.qtype.val ≠ 252) (receivable : Nat)
    (hopt : ∀ sz, s.payload = some sz → 512 ≤ receivable ∧ sz.val ≤ receivable) :
    ∃ n, Name.Valid n ∧ s.qname = Name.flat n ∧
      let query := DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload
      QuerySenderRules query ∧ Encodes query (Encode.message query) ∧
      UdpRequestFits none (Encode.message query) ∧ AxfrQueryTransportOk query route.transport ∧
      ∀ o, query.opt? = some o → PayloadAdvertisementRecommended receivable o := by
  obtain ⟨buf, hbuf⟩ := buffer_512
  -- A scratch area for the encoder: the one `Scratch::new` makes.
  have sc0 := DnsEffect.DnsMessage.scratchNew
  obtain ⟨res, sc', out', hqw⟩ := DnsQueryWire.query_wire_named s.id question s.payload sc0 buf
    (by rw [hbuf]) (by rw [hbuf]; scalar_tac)
  cases res with
  | none => exact absurd hname (hqw.refused rfl)
  | some len =>
    obtain ⟨n, hw⟩ := hqw.written len rfl
    have hv : Name.Valid n := hw.valid
    have htake := hw.encoded
    have henc := hw.encodes
    have hfits := hw.fits
    rw [htake] at henc hfits
    have hsr := (DnsQueryWire.queryMessage_fits s.id n hv s.qtype s.qclass s.payload).2
    have _hqh := DnsQueryWire.queryMessage_header s.id n s.qtype s.qclass s.payload
    have hqr := _hqh.qr; have hop := _hqh.opcode
    have hopc : (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).header.opcode.val ≤
        Opcode.status := by rw [hop]; decide
    have hver : ∀ o, (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).opt? = some o →
        o.version.val = 0 := by
      intro o ho
      cases hp : s.payload with
      | none => simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
      | some sz =>
        simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
        subst ho; rfl
    have htsig : ∀ r ∈ (DnsQueryWire.queryMessage s.id n s.qtype s.qclass s.payload).additionalRRs,
        r.type.val = 250 → ∀ f ns t, r.rdata = .fields f ns t → be16 t (10 + be16 t 8 + 2) = 0 := by
      intro r hr
      cases hp : s.payload <;>
        simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.additionalRRs] at hr
    refine ⟨n, hv, by rw [hqn]; exact hw.name_eq, by repeat' (first | assumption | apply And.intro),
      by rw [hqt, hqc]; exact henc, by rw [hqt, hqc]; exact hfits, ?_, ?_⟩
    · rintro ⟨qn, hqn', hax⟩
      simp [DnsQueryWire.queryMessage] at hqn'
      subst hqn'
      rw [hqt] at hax
      exact absurd (by simpa [DnsQueryWire.u16Fin, RRType.axfr] using hax) hq
    · intro o ho
      cases hp : s.payload with
      | none => simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
      | some sz =>
        simp [hp, DnsQueryWire.queryMessage, DnsQueryWire.queryOpt, Message.opt?] at ho
        subst ho
        obtain ⟨h512, hsz⟩ := hopt sz hp
        simp only [PayloadAdvertisementRecommended, Opt.payloadSize, DnsQueryWire.u16Fin]
        omega

end DnsResolver
