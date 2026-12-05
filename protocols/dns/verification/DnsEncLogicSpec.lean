import DnsEncLogicRec

/-! # Spec-side facts the emitter's checks are compared with

The header's bits, the SRV shape, the OPT record `Message.opt?` finds, the
membership facts the sender rules quantify over, and RCODE. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncAccept

open DnsEncWalk

theorem beBytes_two (v : Nat) :
    Dns.beBytes 2 v = [((v / 256) % 256).toUInt8, (v % 256).toUInt8] := by
  simp [Dns.beBytes]

/-- The header bits of a message the emitter writes (RFC 1035 4.1.1). -/
theorem header_facts (msg : dns_message.Message) (m : Dns.Message)
    (hhdr : m.header = Dns.decodeHeader (Dns.beBytes 2 msg.id.val ++ Dns.beBytes 2 msg.flags.val))
    (hf : msg.flags.val < 2 ^ 16) :
    m.header.qr = (msg.flags.val / 2 ^ 15 % 2 == 1) ∧ m.header.z.val = msg.flags.val / 16 % 8 ∧
      m.header.opcode.val = msg.flags.val / 2 ^ 11 % 16 ∧
      m.header.rcode.val = msg.flags.val % 16 := by
  rw [hhdr, beBytes_two msg.id.val, beBytes_two msg.flags.val]
  simp [Dns.decodeHeader, Dns.octet, Dns.bits]
  repeat' apply And.intro
  all_goals omega

/-- A question name written in full is valid (RFC 1035 2.3.4). -/
theorem qvalid_all {bytes : Slice U8} {qs : List dns_message.Question} {xs : List Dns.Question}
    (h : List.Forall₂ (QMean bytes) qs xs) : ∀ x ∈ xs, x.qname.Valid := by
  induction h with
  | nil => intro x hx; simp at hx
  | @cons q x qs' xs' hq _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · obtain ⟨h1, ⟨t, hd⟩, _, _⟩ := hq
      exact (DnsEncFlat.decodeName_nil (spec bytes) _ _ hd (by rw [spec_length]; exact h1)).2.2.2
    · exact ih y hy

/-- SRV in class IN carries one target name and six fixed octets (RFC 2782). -/
theorem fits_srv {rd : Dns.RData} (hf : Dns.Wire.RData.Fits (.srv) rd) :
    ∃ f n, rd = .fields f [n] [] ∧ f.length = 6 ∧ n.Valid := by
  obtain ⟨f, ns, t, rfl⟩ : ∃ f ns t, rd = .fields f ns t := by
    cases rd <;> first | exact ⟨_, _, _, rfl⟩ | simp [Dns.Wire.RData.Fits] at hf
  simp only [Dns.Wire.RData.Fits, Dns.Wire.ExtFits] at hf
  obtain ⟨hv, hl, ht⟩ := hf
  have hl' : f.length = 6 ∧ ns.length = 1 := hl
  have ht' : t = [] := ht
  obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp hl'.2
  exact ⟨f, n, by rw [ht'], hl'.1, hv n (List.mem_singleton_self n)⟩

theorem srv_of_fits {x : Dns.RR} (h : Dns.Wire.RRFits x) (ht : x.type.val = 33)
    (hc : x.rclass.val = 1) :
    ∃ fixed n, x.rdata = .fields fixed [n] [] ∧ fixed.length = 6 ∧ n.Valid := by
  obtain ⟨_, _, hf, _⟩ := h
  have hfmt : Dns.rdataFormat x.type.val x.rclass.val = .srv := by
    rw [ht, hc]; rfl
  rw [hfmt] at hf
  exact fits_srv hf

theorem exists_rr_iff_mem (xs : List Dns.AdditionalRecord) (r : Dns.RR) :
    (∃ a ∈ xs, (match a with
      | .rr r' => some r'
      | .opt _ => none) = some r) ↔ Dns.AdditionalRecord.rr r ∈ xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.mem_cons, exists_eq_or_imp, ih]
    cases a with
    | rr r' =>
      simp only [Option.some.injEq, Dns.AdditionalRecord.rr.injEq]
      exact or_congr eq_comm Iff.rfl
    | opt o => simp

/-- A record of `Message.additionalRRs` is an RR of the additional section. -/
theorem mem_additionalRRs (m : Dns.Message) (r : Dns.RR) :
    r ∈ m.additionalRRs ↔ Dns.AdditionalRecord.rr r ∈ m.additional := by
  rw [Dns.Message.additionalRRs, List.mem_filterMap]
  exact exists_rr_iff_mem m.additional r

/-- The OPT record `Message.opt?` finds (its `findSome?` form). -/
theorem opt?_eq (m : Dns.Message) : m.opt? = m.additional.findSome? optOfA := by
  unfold Dns.Message.opt?
  congr 1

theorem optCount_opt_pos (o : Dns.Opt) (xs : List Dns.AdditionalRecord)
    (h : Dns.AdditionalRecord.opt o ∈ xs) : 1 ≤ Dns.optCount xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [optCount_cons]
    rcases List.mem_cons.mp h with rfl | h2
    · simp [isOptA]
    · have := ih h2
      cases a <;> simp [isOptA, this]

theorem findSome_opt_of_mem (xs : List Dns.AdditionalRecord) (o : Dns.Opt)
    (h : Dns.AdditionalRecord.opt o ∈ xs) (hc : Dns.optCount xs ≤ 1) :
    xs.findSome? optOfA = some o := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [optCount_cons] at hc
    rcases List.mem_cons.mp h with rfl | h2
    · simp [List.findSome?, optOfA]
    · have hpos := optCount_opt_pos o xs h2
      cases a with
      | opt o' =>
        simp [isOptA] at hc
        omega
      | rr x =>
        simp only [isOptA] at hc
        simp only [List.findSome?, optOfA]
        exact ih h2 (by simpa using hc)

/-- RCODE (RFC 1035 4.1.1, RFC 6891 6.1.3): the extended code of the OPT
record, if any, and the header's four bits, against the sender's rule. -/
theorem rcode_iff (m : Dns.Message) (flags : Nat) (st : St)
    (hqr : m.header.qr = (flags / 2 ^ 15 % 2 == 1)) (hrc : m.header.rcode.val = flags % 16)
    (hopt : st.opt = m.opt?.isSome)
    (hext : ∀ o, m.opt? = some o → st.optTtl / 2 ^ 24 = o.extendedRcode.val) :
    rcodeOk flags st = true ↔
      (m.rcode ≤ Dns.Rcode.baseLimit m.header.qr ∨
        (m.header.qr = true ∧ m.rcode = 9) ∨
        (m.header.qr = true ∧ m.rcode = Dns.Rcode.badVers ∧ m.opt?.isSome)) := by
  cases hm : m.opt? with
  | none =>
    have hs : st.opt = false := by rw [hopt, hm]; rfl
    have hr : m.rcode = flags % 16 := by
      unfold Dns.Message.rcode; rw [hm, hrc]
    unfold rcodeOk Dns.Rcode.baseLimit
    simp [hs, hqr, hr, Dns.Rcode.noError, Dns.Rcode.yxDomain, Dns.Rcode.badVers]
    split_ifs <;> omega
  | some o =>
    have hs : st.opt = true := by rw [hopt, hm]; rfl
    have he : st.optTtl / 16777216 = o.extendedRcode.val := hext o hm
    have hr : m.rcode = o.extendedRcode.val * 16 + flags % 16 := by
      unfold Dns.Message.rcode; rw [hm, hrc]
    unfold rcodeOk Dns.Rcode.baseLimit
    simp [hs, he, hqr, hr, Dns.Rcode.noError, Dns.Rcode.yxDomain, Dns.Rcode.badVers]
    split_ifs <;> omega

end DnsEncAccept
