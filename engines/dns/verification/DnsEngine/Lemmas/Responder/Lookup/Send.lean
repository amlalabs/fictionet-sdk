import DnsEngine.Lemmas.Responder.Lookup.Done

/-! # The sender rules of a complete answer

`ContentOk.send` asks the full reply of a complete answer to meet
`Dns.SenderRules`, and `ContentOk.rules` asks, among the RRSet rules, for no
SOA in the additional section (RFC 2181 7.1). This file proves both from what
the reply's RRs carry:

* `HeldSend`: what an RR of the zones held carries for the sender rules: a
  TTL in the low 31 bits (RFC 2181 8), a TYPE that is not a QTYPE, OPT or TSIG
  (RFC 1035 3.2.3, RFC 6891 6.1.1, RFC 8945 4.1), a CLASS of a zone (not 0,
  not a QCLASS, RFC 1035 3.2.4, 3.2.5) and the SRV form in class IN (RFC
  2782). `held_send`: every held RR carries it.
* `fromZones_send`: an RR the lookup takes from the zones (`FromZones`)
  carries it when its TTL is in the low 31 bits.
* `senderRules_full`: the full reply meets `Dns.SenderRules` when every RR
  carries `HeldSend` and the additional section holds only addresses.
* `noSoaAdditional_full`: no SOA in the additional section, from the same
  fact about the addresses. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderLookupBuilt DnsResponderLookupDone

namespace DnsResponderLookupSend

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- What an RR of the zones carries for the sender rules: a TTL with the sign
bit clear (RFC 2181 8), a TYPE a zone may hold (`ZoneType`: not 0, OPT, TKEY,
TSIG or a QTYPE), a zone's CLASS (1 to 253) and, for SRV in class IN, the SRV
form with one target (RFC 2782). -/
structure HeldSend (a : Dns.RR) : Prop where
  ttl : a.ttlRaw.val < 2 ^ 31
  kind : DnsResponderStore.ZoneType a.type.val
  cls : 1 ≤ a.rclass.val ∧ a.rclass.val < 254
  srv : a.type.val = 33 → a.rclass.val = Dns.RRClass.inet →
    ∃ fixed n, a.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid

theorem fin32_val (k : U32) : (fin32 k).val = k.val := rfl

/-- Every RR of the zones held carries `HeldSend`. -/
theorem held_send (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) :
    ∀ a ∈ (dataOf MI s).held, HeldSend a := by
  intro a ha
  simp only [dataOf, List.mem_filterMap] at ha
  obtain ⟨r, hr, hra⟩ := ha
  obtain ⟨x, hx⟩ := hg.rows r hr
  have hxa : x = a := Option.some.inj (hx.rr.symm.trans hra)
  subst hxa
  obtain ⟨hty, hcl, htt⟩ := DnsResponderStore.rrOf_fields hx.rr
  have hlim : s.octets_len.val ≤ (octetsOf MI s).length := hg.sizes.octets
  have hcls : 1 ≤ r.class.val ∧ r.class.val < 254 := by
    have hz := hx.zone
    cases hzr : (zoneRows MI s)[r.zone.val]? with
    | none => rw [hzr] at hz; cases hz
    | some zr =>
      rw [hzr] at hz
      simp only [Option.map_some, Option.some.injEq] at hz
      obtain ⟨hzl, hze⟩ := List.getElem?_eq_some_iff.mp hzr
      have hc := (hg.zoneRowsOk r.zone.val hzl).cls
      rw [hze, hz] at hc
      exact hc
  refine ⟨?_, ?_, ?_, (DnsResponderStore.rowOk_rrFits hx hlim).2⟩
  · rw [htt, fin32_val]; exact hx.ttl
  · rw [hty, DnsResponderStore.fin16_val]; exact hx.kind
  · rw [hcl, DnsResponderStore.fin16_val]; exact hcls

/-- An RR the lookup takes from the zones carries `HeldSend` when its TTL is
in the low 31 bits: a held RR with another owner (a wildcard's answer), a
held SOA with another TTL (a negative answer's) or a CNAME made from a held
DNAME. -/
theorem fromZones_send {held : List Dns.RR} (hheld : ∀ a ∈ held, HeldSend a) {x : Dns.RR}
    (hx : FromZones held x) (httl : x.ttlRaw.val < 2 ^ 31) : HeldSend x := by
  rcases hx with ⟨a, ha, hxa⟩ | ⟨a, ha, hsoa, ⟨-, hxa⟩⟩ | ⟨d, hd, hdt, ⟨hct, hcl, htl, ⟨n, hn, hv⟩⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hheld a ha
    rw [hxa]
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨-, h2, h3, -⟩ := hheld a ha
    rw [hxa]
    refine ⟨httl, h2, h3, fun h => ?_⟩
    simp only at h
    rw [hsoa] at h
    exact absurd h (by decide)
  · obtain ⟨-, -, h3, -⟩ := hheld d hd
    refine ⟨httl, ?_, by rw [hcl]; exact h3, fun h => ?_⟩
    · rw [hct]; simp only [Dns.RRType.cname]
      exact {
        ne_zero := by omega, ne_opt := by omega, ne_tkey := by omega, ne_tsig := by omega,
        not_qtype := by omega }
    · rw [hct] at h; exact absurd h (by decide)

/-- An RR the lookup takes from the zones has its TTL in the low 31 bits:
a held RR's, at most a held SOA's (the negative answer's TTL, RFC 2308 5), or
a held DNAME's (RFC 6672 3.1). -/
theorem fromZones_ttl {held : List Dns.RR} (hheld : ∀ a ∈ held, HeldSend a) {x : Dns.RR}
    (hx : FromZones held x) : x.ttlRaw.val < 2 ^ 31 := by
  rcases hx with ⟨a, ha, hxa⟩ | ⟨a, ha, -, ⟨hle, -⟩⟩ | ⟨d, hd, -, ⟨-, -, htl, -⟩⟩
  · rw [hxa]; exact (hheld a ha).ttl
  · exact Nat.lt_of_le_of_lt hle (hheld a ha).ttl
  · rw [htl]; exact (hheld d hd).ttl

/-- Every RR of a reply the lookup builds (`AllFrom`) carries `HeldSend`. -/
theorem allFrom_send (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {L : Secs}
    (hf : AllFrom (dataOf MI s).held L) : ∀ x ∈ L.all, HeldSend x := fun x hx =>
  fromZones_send (held_send MI hg) (hf.1 x hx) (fromZones_ttl (held_send MI hg) (hf.1 x hx))

/-- `x` is in the additional section of the full reply as an RR exactly
when it is a glue or other address RR. -/
theorem full_additional_rr (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) (x : Dns.RR) :
    Dns.AdditionalRecord.rr x ∈ (fullOf payload Q rp q L).additional ↔ x ∈ L.gl ++ L.ex := by
  unfold fullOf DnsResponderTrunc.reply
  cases optFor payload Q rp <;> simp [DnsResponderError.addsOf]

theorem full_records (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) : (fullOf payload Q rp q L).records = L.all := by
  unfold Dns.Message.records fullOf
  rw [DnsResponderTrunc.reply_additionalRRs]
  simp [DnsResponderTrunc.reply, Secs.all, List.append_assoc]

theorem full_additionalRRs (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs) : (fullOf payload Q rp q L).additionalRRs = L.gl ++ L.ex := by
  unfold fullOf
  rw [DnsResponderTrunc.reply_additionalRRs]

/-- `Dns.SenderRules` for the full reply of a complete answer: Z clear and
the RCODE a response may carry (RFC 1035 4.1.1, RFC 6672 3.2), every RR
carrying `HeldSend` (TTLs in 31 bits, RFC 2181 8; no QTYPE as a TYPE, RFC
1035 3.2.3; SRV with one target, RFC 2782; no CLASS ANY and no TSIG, RFC 1035
3.2.5, RFC 8945 4.1), the OPT record with Z clear and no reserved option (RFC
6891 6.1.4, 9), no TSIG or SIG(0) in the additional section, which holds only
A and AAAA RRs (RFC 6891 6.1.1), and one question (RFC 9619 4). -/
theorem senderRules_full (query : Slice U8) (h12 : 12 ≤ query.val.length) (Q : responder.read.Query)
    (hid : Q.id.val = Dns.be16 (wireOf query.val) 0) (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (payload : Std.U16) (rp : responder.write.Reply) (hrc : rp.rcode.val ≤ 6) (q : Dns.Question)
    (L : Secs) (hsend : ∀ x ∈ L.all, HeldSend x)
    (hadd : ∀ x ∈ L.gl ++ L.ex, x.type.val = Dns.RRType.a ∨ x.type.val = Dns.RRType.aaaa) :
    Dns.SenderRules (fullOf payload Q rp q L) := by
  have _hhf := hdr_facts query.val h12 Q.id.val Q.flags.val rp.rcode.val rp.aa hid hfl _ rfl
  have eqr := _hhf.qr; have ez := _hhf.z_lt
  have hid16 : Q.id.val < 2 ^ 16 := by scalar_tac
  have hrcv := full_rcode payload Q rp q L hid16 hrc
  have hrec := full_records payload Q rp q L
  have hadr := full_additionalRRs payload Q rp q L
  have hall : ∀ x ∈ L.an ++ L.ns, x ∈ L.all := by
    intro x hx; simp only [Secs.all, List.mem_append] at hx ⊢; tauto
  have haddAll : ∀ x ∈ L.gl ++ L.ex, x ∈ L.all := by
    intro x hx; simp only [Secs.all, List.mem_append] at hx ⊢; tauto
  -- an additional record is the OPT record or an address RR
  have hadd' : ∀ r ∈ (fullOf payload Q rp q L).additional,
      (∃ o, r = .opt o) ∨ ∃ x, r = .rr x ∧ x ∈ L.gl ++ L.ex := by
    intro r hr
    cases r with
    | opt o => exact Or.inl ⟨o, rfl⟩
    | rr x => exact Or.inr ⟨x, rfl, (full_additional_rr payload Q rp q L x).mp hr⟩
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩⟩⟩⟩
  · rw [full_header]; exact ez
  · left
    rw [hrcv, full_header]
    unfold hdrOf
    rw [eqr]
    exact hrc
  · intro r hr; rw [hrec] at hr; exact (hsend r hr).ttl
  · intro r hr
    rw [hrec] at hr
    have hk := (hsend r hr).kind
    have hq := hk.not_qtype
    simp only [Dns.RRType.isQueryOnly, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  · intro r hr; rw [hrec] at hr; exact (hsend r hr).srv
  · intro r hr x hrx hcl
    subst hrx
    have hx := (full_additional_rr payload Q rp q L x).mp hr
    have := (hsend x (haddAll x hx)).cls
    simp only [Dns.RRClass.any] at hcl
    omega
  · intro r hr
    have := (hsend r (hall r (by simpa [fullOf, DnsResponderTrunc.reply] using hr))).cls
    simp only [Dns.RRClass.any]
    omega
  · intro r hr
    have hk := (hsend r (hall r (by simpa [fullOf, DnsResponderTrunc.reply] using hr))).kind
    exact hk.ne_tsig
  · intro r hr ht
    rw [hadr] at hr
    have hk := (hsend r (haddAll r hr)).kind
    have h1 := hk.ne_zero; have h2 := hk.ne_opt; have h3 := hk.ne_tkey
    have h4 := hk.ne_tsig; have h5 := hk.not_qtype
    omega
  · intro o ho
    rw [full_opt] at ho
    unfold optFor at ho
    split at ho
    · simp only [Option.some.injEq] at ho
      subst ho
      refine ⟨rfl, fun op hop => ?_⟩
      simp only [optOf] at hop
      split at hop
      · simp only [List.mem_singleton] at hop; subst hop; decide
      · simp at hop
    · cases ho
  · intro pre x post hx ht
    have hxm : x ∈ (fullOf payload Q rp q L).additional := by rw [hx]; simp
    rcases hadd' x hxm with ⟨o, rfl⟩ | ⟨y, rfl, hy⟩
    · simp [Dns.isTsigOrSig0] at ht
    · rcases hadd y hy with h | h <;>
        simp [Dns.isTsigOrSig0, h, Dns.RRType.a, Dns.RRType.aaaa] at ht
  · intro _
    show [q].length ≤ 1
    simp

/-- RFC 2181 7.1, the last conjunct of `Dns.ResponseRRSetRules`: no SOA in
the additional section, which holds only A and AAAA RRs. -/
theorem noSoaAdditional_full (payload : Std.U16) (Q : responder.read.Query) (rp : responder.write.Reply)
    (q : Dns.Question) (L : Secs)
    (hadd : ∀ x ∈ L.gl ++ L.ex, x.type.val = Dns.RRType.a ∨ x.type.val = Dns.RRType.aaaa) :
    ∀ r ∈ (fullOf payload Q rp q L).additionalRRs, r.type.val ≠ Dns.RRType.soa := by
  intro r hr
  rw [full_additionalRRs] at hr
  rcases hadd r hr with h | h <;> rw [h] <;> decide

/-- `senderRules_full` for a reply the lookup builds from the zones held. -/
theorem senderRules_built (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    (query : Slice U8) (h12 : 12 ≤ query.val.length) (Q : responder.read.Query)
    (hid : Q.id.val = Dns.be16 (wireOf query.val) 0) (hfl : Q.flags.val = Dns.be16 (wireOf query.val) 2)
    (payload : Std.U16) (rp : responder.write.Reply) (hrc : rp.rcode.val ≤ 6) (q : Dns.Question)
    (L : Secs) (hf : AllFrom (dataOf MI s).held L) :
    Dns.SenderRules (fullOf payload Q rp q L) :=
  senderRules_full query h12 Q hid hfl payload rp hrc q L (allFrom_send MI hg hf) hf.2

/-- `noSoaAdditional_full` for a reply the lookup builds from the zones held. -/
theorem noSoaAdditional_built {held : List Dns.RR} (payload : Std.U16) (Q : responder.read.Query)
    (rp : responder.write.Reply) (q : Dns.Question) (L : Secs) (hf : AllFrom held L) :
    ∀ r ∈ (fullOf payload Q rp q L).additionalRRs, r.type.val ≠ Dns.RRType.soa :=
  noSoaAdditional_full payload Q rp q L hf.2

end DnsResponderLookupSend

#print axioms DnsResponderLookupSend.held_send
#print axioms DnsResponderLookupSend.fromZones_send
#print axioms DnsResponderLookupSend.senderRules_full
#print axioms DnsResponderLookupSend.noSoaAdditional_full
#print axioms DnsResponderLookupSend.fromZones_ttl
#print axioms DnsResponderLookupSend.allFrom_send
#print axioms DnsResponderLookupSend.senderRules_built
#print axioms DnsResponderLookupSend.noSoaAdditional_built
