import DnsEngine.Lemmas.Responder.Served

/-! # The three replies `finish` sends, against `Dns.Truncation`

`responder::write::Server::finish` sends the full response when it fits the
channel; else the response without its additional addresses that are not
in-domain glue, when that fits; else the header, the question and OPT with TC
set (RFC 1035 4.2.1, RFC 2181 9, RFC 6891 7, RFC 9471 3.1).

* `reply`: a message of a header, the question, the answer and authority
  RRs, OPT when there is one, and additional RRs.
* `sub_rules`: a reply with some of a reply's records (answer and authority
  sublists, additional RRs a prefix) and the same header up to TC is within
  the limits and meets the sender rules, the RRSet rules and `ResponseTo` when
  the full reply does.
* `truncation_whole_reply`, `truncation_partial`, `truncation_minimal`: each
  of the three is a `Truncation` of the full reply, when every authority RR is
  required (`AuthorityRequired`), the additional RRs kept are the in-domain
  glue (`InDomainGlue`) and those left out are not, and none left out shares
  an RRSet with one kept. -/

open Dns DnsResponderError

namespace DnsResponderTrunc

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A reply: header, question, answer, authority, OPT when there is one, and
additional RRs after it. -/
def reply (H : Header) (qs : List Question) (an ns : List RR) (oo : Option Opt) (ar : List RR) :
    Message :=
  { header := H, question := qs, answer := an, authority := ns,
    additional := addsOf oo ++ ar.map .rr }

theorem reply_additionalRRs (H : Header) (qs : List Question) (an ns : List RR) (oo : Option Opt)
    (ar : List RR) : (reply H qs an ns oo ar).additionalRRs = ar := by
  cases oo <;> simp [reply, addsOf, Message.additionalRRs, List.filterMap_map]

theorem reply_records (H : Header) (qs : List Question) (an ns : List RR) (oo : Option Opt)
    (ar : List RR) : (reply H qs an ns oo ar).records = an ++ ns ++ ar := by
  unfold Message.records
  rw [reply_additionalRRs]
  rfl

theorem reply_opt (H : Header) (qs : List Question) (an ns : List RR) (oo : Option Opt)
    (ar : List RR) : (reply H qs an ns oo ar).opt? = oo := by
  cases oo with
  | none =>
    simp only [reply, addsOf, List.nil_append, Message.opt?]
    induction ar with
    | nil => rfl
    | cons a rest ih => simp [List.findSome?_cons]
  | some o => simp [reply, addsOf, Message.opt?]

theorem reply_rcode (H H' : Header) (qs qs' : List Question) (an ns an' ns' : List RR)
    (oo : Option Opt) (ar ar' : List RR) (hr : H'.rcode = H.rcode) :
    (reply H' qs' an' ns' oo ar').rcode = (reply H qs an ns oo ar).rcode := by
  unfold Message.rcode
  rw [reply_opt, reply_opt]
  cases oo <;> simp [reply, hr]

theorem optCount_reply (oo : Option Opt) (ar : List RR) :
    optCount (addsOf oo ++ ar.map .rr) = optCount (addsOf oo) := by
  cases oo <;> simp [optCount, addsOf, List.filter_append, List.filter_map]

/-! ## A reply with some of the records -/

/-- A reply with the same header up to TC, the same question and OPT, answer
and authority sublists and an additional prefix is within the limits and meets
the sender rules, the RRSet rules and `ResponseTo q` when the full one does. -/
theorem sub_rules (q : Message) (H H' : Header) (qs : List Question) (an ns an' ns' : List RR)
    (oo : Option Opt) (ar ar' : List RR)
    (hH : H' = { H with tc := H'.tc }) (han : an'.Sublist an) (hns : ns'.Sublist ns)
    (har : ar' <+: ar)
    (hfits : Wire.MessageFits (reply H qs an ns oo ar)) (hsend : SenderRules (reply H qs an ns oo ar))
    (hrules : ResponseRRSetRules (reply H qs an ns oo ar)) :
    Wire.MessageFits (reply H' qs an' ns' oo ar') ∧ SenderRules (reply H' qs an' ns' oo ar') ∧
      ResponseRRSetRules (reply H' qs an' ns' oo ar') ∧
      (ResponseTo q (reply H qs an ns oo ar) → ResponseTo q (reply H' qs an' ns' oo ar')) := by
  have hrc : (reply H' qs an' ns' oo ar').rcode = (reply H qs an ns oo ar).rcode :=
    reply_rcode H H' qs qs an ns an' ns' oo ar ar' (by rw [hH])
  have hsubR : (an' ++ ns' ++ ar').Sublist (an ++ ns ++ ar) :=
    (han.append hns).append har.sublist
  have hmemR : ∀ r ∈ (reply H' qs an' ns' oo ar').records, r ∈ (reply H qs an ns oo ar).records := by
    intro r hr; rw [reply_records] at hr ⊢; exact hsubR.subset hr
  have hpre : (reply H' qs an' ns' oo ar').additional <+: (reply H qs an ns oo ar).additional := by
    simp only [reply]
    obtain ⟨t, ht⟩ := har
    exact ⟨t.map .rr, by rw [List.append_assoc, ← List.map_append, ht]⟩
  have hmemA : ∀ a ∈ (reply H' qs an' ns' oo ar').additional, a ∈ (reply H qs an ns oo ar).additional :=
    fun a ha => hpre.subset ha
  have hmemAN : ∀ r ∈ (reply H' qs an' ns' oo ar').answer ++ (reply H' qs an' ns' oo ar').authority,
      r ∈ (reply H qs an ns oo ar).answer ++ (reply H qs an ns oo ar).authority := by
    intro r hr
    simp only [reply, List.mem_append] at hr ⊢
    rcases hr with h | h
    · exact Or.inl (han.subset h)
    · exact Or.inr (hns.subset h)
  have hmemAR : ∀ r ∈ (reply H' qs an' ns' oo ar').additionalRRs,
      r ∈ (reply H qs an ns oo ar).additionalRRs := by
    intro r hr
    rw [reply_additionalRRs] at hr ⊢
    exact har.subset hr
  have hopt : (reply H' qs an' ns' oo ar').opt? = (reply H qs an ns oo ar).opt? := by
    rw [reply_opt, reply_opt]
  have hhdr : ∀ f : Header → Prop, (∀ h, f { h with tc := H'.tc } ↔ f h) →
      f (reply H' qs an' ns' oo ar').header → f (reply H qs an ns oo ar).header := by
    intro f hf h
    simp only [reply] at h ⊢
    rw [hH] at h
    exact (hf H).mp h
  -- MessageFits
  have hF : Wire.MessageFits (reply H' qs an' ns' oo ar') := by
    obtain ⟨h1, h2, h3, _hr5⟩ := hfits; obtain ⟨h4, h5, h6⟩ := _hr5
    refine ⟨h1, fun r hr => h2 r (han.subset hr), fun r hr => h3 r (hns.subset hr), ⟨fun a ha => h4 a (hmemA a ha), ?_, ?_⟩⟩
    · simp only [reply] at h5 ⊢
      rw [optCount_reply] at h5 ⊢
      exact h5
    · obtain ⟨c1, c2, c3, c4⟩ := h6
      refine ⟨c1, lt_of_le_of_lt han.length_le c2, lt_of_le_of_lt hns.length_le c3,
        lt_of_le_of_lt hpre.length_le c4⟩
  -- SenderRules
  have hS : SenderRules (reply H' qs an' ns' oo ar') := by
    obtain ⟨s1, s2, s3, _hr2⟩ := hsend; obtain ⟨s4, s5, s6, _hr3⟩ := _hr2
    obtain ⟨s7, s8, s9, _hr4⟩ := _hr3; obtain ⟨s10, s11, s12⟩ := _hr4
    refine ⟨?_, ?_, fun r hr => s3 r (hmemR r hr), ⟨fun r hr => s4 r (hmemR r hr), fun r hr => s5 r (hmemR r hr), fun r hr => s6 r (hmemA r hr), ⟨fun r hr => s7 r (hmemAN r hr), fun r hr => s8 r (hmemAN r hr), fun r hr => s9 r (hmemAR r hr), ⟨fun o ho => s10 o (by rw [← hopt]; exact ho), ?_, ?_⟩⟩⟩⟩
    · simp only [reply] at s1 ⊢; rw [hH]; exact s1
    · rw [hrc]
      have hqr : (reply H' qs an' ns' oo ar').header.qr = (reply H qs an ns oo ar).header.qr := by
        simp only [reply]; rw [hH]
      rw [hqr, hopt]; exact s2
    · intro pre x post h ht
      obtain ⟨suf, hsuf⟩ := hpre
      have h2 := s11 pre x (post ++ suf) (by rw [← hsuf, h, List.append_assoc]; rfl) ht
      exact List.eq_nil_of_append_eq_nil (l₂ := suf) (by simpa using h2) |>.1
    · intro h0
      have : (reply H' qs an' ns' oo ar').header.opcode = (reply H qs an ns oo ar).header.opcode := by
        simp only [reply]; rw [hH]
      simp only [reply] at s12 ⊢
      rw [this] at h0
      exact s12 h0
  -- ResponseRRSetRules
  have hR : ResponseRRSetRules (reply H' qs an' ns' oo ar') := by
    obtain ⟨r1, r2, r3, _hr1⟩ := hrules; obtain ⟨r4, r5⟩ := _hr1
    refine ⟨fun a ha b hb => r1 a (hmemR a ha) b (hmemR b hb), ?_, ?_, ⟨?_, ?_⟩⟩
    · rw [reply_records] at r2 ⊢; exact r2.sublist hsubR
    · intro a ha b hb
      simp only [reply] at ha
      rw [List.mem_append, reply_additionalRRs] at hb
      refine r3 a (han.subset ha) b ?_
      rw [List.mem_append, reply_additionalRRs]
      rcases hb with hb | hb
      · exact Or.inl (hns.subset (by simpa [reply] using hb))
      · exact Or.inr (har.subset hb)
    · intro a ha b hb
      simp only [reply] at ha
      rw [reply_additionalRRs] at hb
      exact r4 a (hns.subset ha) b (by rw [reply_additionalRRs]; exact har.subset hb)
    · intro r hr; exact r5 r (hmemAR r hr)
  refine ⟨hF, hS, hR, ?_⟩
  rintro ⟨t1, t2, t3, ⟨t4, t5, t6, ⟨t7, t8, t9, ⟨-, -⟩⟩⟩⟩
  have hfield : ∀ (g : Header → Bool), (∀ h : Header, g { h with tc := H'.tc } = g h) →
      g (reply H' qs an' ns' oo ar').header = g (reply H qs an ns oo ar).header := by
    intro g hg; simp only [reply]; rw [hH, hg]
  refine ⟨t1, ?_, ?_, ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ⟨hR, hS⟩⟩⟩⟩
  · rw [← t2]; exact hfield Header.qr (fun _ => rfl)
  · simp only [reply] at t3 ⊢; rw [hH]; exact t3
  · simp only [reply] at t4 ⊢; rw [hH]; exact t4
  · rw [← t5]; exact hfield Header.rd (fun _ => rfl)
  · rw [hrc]; simpa [reply] using t6
  · intro h; rw [hrc]; exact t7 h
  · intro h; rw [hopt]; exact t8 h
  · intro o ho
    obtain ⟨⟨o', ho', hv, hdo⟩, hiff⟩ := t9 o ho
    exact ⟨⟨o', by rw [hopt]; exact ho', hv, hdo⟩, fun h => by rw [hrc]; exact hiff h⟩

/-! ## The three replies -/

theorem header_length (h : Header) (qd an ns ar : Nat) :
    (Encode.header h qd an ns ar).length = 12 := by
  simp [Encode.header, Wire.length_beBytes]

/-- The encoding's length does not depend on the header's flags. -/
theorem message_length_header (H H' : Header) (qs : List Question) (an ns : List RR)
    (oo : Option Opt) (ar : List RR) :
    (Encode.message (reply H' qs an ns oo ar)).length = (Encode.message (reply H qs an ns oo ar)).length := by
  simp only [Encode.message, List.length_append, reply, header_length]

/-- A reply sent whole is a `Truncation` of itself. -/
theorem truncation_whole_reply (limit : Nat) (q : Message) (M : Message)
    (hresp : ResponseTo q M) (htc : M.header.tc = false) (hfits : Wire.MessageFits M)
    (hlen : (Encode.message M).length ≤ limit) :
    Truncation limit q M (some (Encode.message M)) M (Encode.message M) :=
  by
  have hsend : Dns.SenderRules M := by
    have h0 := hresp
    obtain ⟨-, -, -, h1⟩ := h0; obtain ⟨-, -, -, h2⟩ := h1; obtain ⟨-, -, -, h3⟩ := h2; exact h3.2
  exact DnsResponderServed.truncation_whole hresp htc (Spelling.encodes_message hfits hsend)
    hlen

/-- RFC 2181 9: the full reply without additional RRs that are not in-domain
glue, when the full reply does not fit and that one does, goes out with TC
clear: nothing left out is needed (`NeededInResponse`), and nothing left out
shares an RRSet with what is sent. -/
theorem truncation_partial (limit : Nat) (q : Message) (H : Header) (qs : List Question)
    (an ns : List RR) (oo : Option Opt) (glue extra : List RR)
    (hresp : ResponseTo q (reply H qs an ns oo (glue ++ extra))) (htc : H.tc = false)
    (hfits : Wire.MessageFits (reply H qs an ns oo (glue ++ extra)))
    (hbig : limit < (Encode.message (reply H qs an ns oo (glue ++ extra))).length)
    (hpart : (Encode.message (reply H qs an ns oo glue)).length ≤ limit)
    (hextra : ∀ r ∈ extra, ¬ InDomainGlue q (reply H qs an ns oo (glue ++ extra)) r)
    (hsep : ∀ r ∈ extra, ∀ x ∈ an ++ ns ++ glue, ¬ SameRRSet x r) :
    Truncation limit q (reply H qs an ns oo (glue ++ extra))
      (some (Encode.message (reply H qs an ns oo (glue ++ extra))))
      (reply H qs an ns oo glue) (Encode.message (reply H qs an ns oo glue)) := by
  have _hr0 := hresp; obtain ⟨-, -, -, _hr1⟩ := _hr0; obtain ⟨-, -, -, _hr2⟩ := _hr1; obtain ⟨-, -, -, _hr3⟩ := _hr2
  have hrules := _hr3.1; have hsend := _hr3.2
  obtain ⟨hF, hS, -, hT⟩ := sub_rules q H H qs an ns an ns oo (glue ++ extra) glue
    (by cases H; rfl) (List.Sublist.refl _) (List.Sublist.refl _) (List.prefix_append _ _) hfits hsend hrules
  refine ⟨hresp, htc, Spelling.encodes_message hfits hsend, ⟨hT hresp, Spelling.encodes_message hF hS, hpart, ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩⟩⟩
  · intro b hb hl
    simp only [Option.some.injEq] at hb
    subst hb
    omega
  · intro h
    have h' : (reply H qs an ns oo glue).header.tc = false := htc
    rw [h'] at h; cases h
  · refine ⟨by cases H; rfl, List.Sublist.refl _, List.Sublist.refl _, ⟨List.Sublist.refl _, ?_, ?_⟩⟩
    · rw [reply_additionalRRs, reply_additionalRRs]; exact List.sublist_append_left _ _
    · intro o ho
      rw [reply_opt] at ho
      refine ⟨o, by rw [reply_opt]; exact ho, rfl, ⟨rfl, rfl, rfl, ⟨rfl, List.Sublist.refl _⟩⟩⟩
  · have h' : (reply H qs an ns oo glue).header.tc = false := htc
    rw [h']
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro r hr hneed hnot
    rw [reply_records] at hr hnot
    have hre : r ∈ extra := by
      simp only [List.mem_append, not_or] at hr hnot
      rcases hr with (h | h) | h | h
      · exact absurd h hnot.1.1
      · exact absurd h hnot.1.2
      · exact absurd h hnot.2
      · exact h
    rcases hneed with h | ⟨h, -⟩ | ⟨-, h⟩
    · change r ∈ an at h
      exact hnot (by simp [h])
    · change r ∈ ns at h
      exact hnot (by simp [h])
    · exact hextra r hre h
  · intro r hr hnot
    left
    intro x hx
    rw [reply_records] at hr hnot hx
    have hre : r ∈ extra := by
      simp only [List.mem_append, not_or] at hr hnot
      rcases hr with (h | h) | h | h
      · exact absurd h hnot.1.1
      · exact absurd h hnot.1.2
      · exact absurd h hnot.2
      · exact h
    exact hsep r hre x hx

/-- RFC 2181 9, RFC 6891 7, RFC 9471 3.1: when even the reply without
additional RRs that are not in-domain glue does not fit, the header, the
question and OPT go out with TC set: the required part (every answer RR,
every authority RR, the in-domain glue) exceeds the channel, and a needed RR
is left out. -/
theorem truncation_minimal (limit : Nat) (q : Message) (H : Header) (qs : List Question)
    (an ns : List RR) (oo : Option Opt) (glue extra : List RR)
    (hresp : ResponseTo q (reply H qs an ns oo (glue ++ extra))) (htc : H.tc = false)
    (hfits : Wire.MessageFits (reply H qs an ns oo (glue ++ extra)))
    (hbig : limit < (Encode.message (reply H qs an ns oo (glue ++ extra))).length)
    (hpart : limit < (Encode.message (reply H qs an ns oo glue)).length)
    (hmin : (Encode.message (reply { H with tc := true } qs [] [] oo [])).length ≤ limit)
    (hauth : ∀ r ∈ ns, AuthorityRequired q (reply H qs an ns oo (glue ++ extra)) r)
    (hglue : ∀ r ∈ glue, InDomainGlue q (reply H qs an ns oo (glue ++ extra)) r)
    (hextra : ∀ r ∈ extra, ¬ InDomainGlue q (reply H qs an ns oo (glue ++ extra)) r) :
    Truncation limit q (reply H qs an ns oo (glue ++ extra))
      (some (Encode.message (reply H qs an ns oo (glue ++ extra))))
      (reply { H with tc := true } qs [] [] oo [])
      (Encode.message (reply { H with tc := true } qs [] [] oo [])) := by
  have _hr0 := hresp; obtain ⟨-, -, -, _hr1⟩ := _hr0; obtain ⟨-, -, -, _hr2⟩ := _hr1; obtain ⟨-, -, -, _hr3⟩ := _hr2
  have hrules := _hr3.1; have hsend := _hr3.2
  obtain ⟨hF, hS, -, hT⟩ := sub_rules q H { H with tc := true } qs an ns [] [] oo (glue ++ extra) []
    rfl (List.nil_sublist _) (List.nil_sublist _) (List.nil_prefix) hfits hsend hrules
  obtain ⟨hFp, hSp, -, -⟩ := sub_rules q H H qs an ns an ns oo (glue ++ extra) glue
    (by cases H; rfl) (List.Sublist.refl _) (List.Sublist.refl _) (List.prefix_append _ _) hfits hsend hrules
  -- the required part is the reply without the other additional RRs
  have hreq : RequiredPart q (reply H qs an ns oo (glue ++ extra)) = reply H qs an ns oo glue := by
    unfold RequiredPart
    have hFa : (reply H qs an ns oo (glue ++ extra)).additional =
        addsOf oo ++ glue.map .rr ++ extra.map .rr := by
      simp [reply, List.map_append]
    have hFn : (reply H qs an ns oo (glue ++ extra)).authority = ns := rfl
    generalize hF : reply H qs an ns oo (glue ++ extra) = F at hauth hglue hextra hFa hFn ⊢
    rw [hFa, hFn, List.filter_eq_self.mpr (fun r hr => by simpa using hauth r hr),
      List.filter_append, List.filter_append]
    have h1 : ∀ P : AdditionalRecord → Bool, (∀ o, P (.opt o) = true) →
        (addsOf oo).filter P = addsOf oo := by
      intro P hP; cases oo <;> simp [addsOf, hP]
    rw [h1 _ (fun _ => rfl), List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
    · rw [← hF]; rfl
    · intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      simpa using hextra r hr
    · intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      simpa using hglue r hr
  have hne : ∃ r, r ∈ an ++ ns ++ glue := by
    by_contra hno
    have han : an = [] := by
      cases an with
      | nil => rfl
      | cons a _ => exact absurd ⟨a, by simp⟩ hno
    have hns : ns = [] := by
      cases ns with
      | nil => rfl
      | cons a _ => exact absurd ⟨a, by simp⟩ hno
    have hgl : glue = [] := by
      cases glue with
      | nil => rfl
      | cons a _ => exact absurd ⟨a, by simp⟩ hno
    subst han hns hgl
    rw [← message_length_header H { H with tc := true }] at hpart
    omega
  refine ⟨hresp, htc, Spelling.encodes_message hfits hsend, ⟨hT hresp, Spelling.encodes_message hF hS, hmin, ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩⟩⟩
  · intro b hb hl
    simp only [Option.some.injEq] at hb
    subst hb
    omega
  · intro _
    rw [hreq]
    exact Or.inr ⟨_, Spelling.encodes_message hFp hSp, hpart⟩
  · refine ⟨rfl, List.Sublist.refl _, List.nil_sublist _, ⟨List.nil_sublist _, ?_, ?_⟩⟩
    · rw [reply_additionalRRs]; exact List.nil_sublist _
    · intro o ho
      rw [reply_opt] at ho
      refine ⟨o, by rw [reply_opt]; exact ho, rfl, ⟨rfl, rfl, rfl, ⟨rfl, List.Sublist.refl _⟩⟩⟩
  · have h' : (reply { H with tc := true } qs [] [] oo []).header.tc = true := rfl
    rw [h']
    simp only [true_iff]
    obtain ⟨r, hr⟩ := hne
    refine ⟨r, ?_, ?_, ?_⟩
    · rw [reply_records]
      simp only [List.mem_append] at hr ⊢
      rcases hr with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
    · simp only [List.mem_append] at hr
      rcases hr with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h, hauth r h⟩)
      · exact Or.inr (Or.inr ⟨by rw [reply_additionalRRs]; simp [h], hglue r h⟩)
    · rw [reply_records]; simp
  · intro r _ _
    left
    intro x hx
    rw [reply_records] at hx
    simp at hx

end DnsResponderTrunc
