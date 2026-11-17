import DnsEngineSpec

namespace DnsEngine.Interface

theorem sameRRSet_refl (r : Dns.RR) : Dns.SameRRSet r r :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem sameRRSet_symm {r s : Dns.RR} (h : Dns.SameRRSet r s) : Dns.SameRRSet s r := by
  obtain ⟨hn, hc, ht, hcovered, hdata⟩ := h
  exact ⟨hn.symm, hc.symm, ht.symm, hcovered.symm, fun h30 => (hdata (ht ▸ h30)).symm⟩

theorem sameRRSet_trans {r s t : Dns.RR} (h : Dns.SameRRSet r s) (g : Dns.SameRRSet s t) :
    Dns.SameRRSet r t := by
  obtain ⟨hn, hc, ht, hcovered, hdata⟩ := h
  obtain ⟨gn, gc, gt, gcovered, gdata⟩ := g
  exact ⟨hn.trans gn, hc.trans gc, ht.trans gt, hcovered.trans gcovered,
    fun h30 => (hdata h30).trans (gdata (ht ▸ h30))⟩

theorem exists_least_ttl (src : List Dns.RR) (P : Dns.RR → Prop)
    (hne : ∃ r ∈ src, P r) :
    ∃ r ∈ src, P r ∧ ∀ s ∈ src, P s → r.ttlRaw.val ≤ s.ttlRaw.val := by
  classical
  induction src with
  | nil => simp at hne
  | cons r rs ih =>
    by_cases htail : ∃ s ∈ rs, P s
    · obtain ⟨s, hs, hp, hmin⟩ := ih htail
      by_cases hpr : P r
      · by_cases hle : r.ttlRaw.val ≤ s.ttlRaw.val
        · refine ⟨r, List.mem_cons_self, hpr, ?_⟩
          intro t ht hpt
          rcases List.mem_cons.mp ht with rfl | ht
          · exact Nat.le_refl _
          · exact Nat.le_trans hle (hmin t ht hpt)
        · refine ⟨s, List.mem_cons_of_mem r hs, hp, ?_⟩
          intro t ht hpt
          rcases List.mem_cons.mp ht with rfl | ht
          · omega
          · exact hmin t ht hpt
      · refine ⟨s, List.mem_cons_of_mem r hs, hp, ?_⟩
        intro t ht hpt
        rcases List.mem_cons.mp ht with rfl | ht
        · exact False.elim (hpr hpt)
        · exact hmin t ht hpt
    · obtain ⟨s, hs, hp⟩ := hne
      rcases List.mem_cons.mp hs with rfl | hs
      · refine ⟨s, List.mem_cons_self, hp, ?_⟩
        intro t ht hpt
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Nat.le_refl _
        · exact False.elim (htail ⟨t, ht, hpt⟩)
      · exact False.elim (htail ⟨s, hs, hp⟩)

theorem exists_set_least_ttl (src : List Dns.RR) (r : Dns.RR) (hr : r ∈ src) :
    ∃ s ∈ src, Dns.SameRRSet s r ∧
      ∀ t ∈ src, Dns.SameRRSet t r → s.ttlRaw.val ≤ t.ttlRaw.val :=
  exists_least_ttl src (fun s => Dns.SameRRSet s r) ⟨r, hr, sameRRSet_refl r⟩

noncomputable def minimumTtl (src : List Dns.RR) (r : Dns.RR) : Fin (2^32) :=
  if h : r ∈ src then (Classical.choose (exists_set_least_ttl src r h)).ttlRaw else r.ttlRaw

noncomputable def equalizeTtl (src : List Dns.RR) (r : Dns.RR) : Dns.RR :=
  {r with ttlRaw := minimumTtl src r}

theorem minimumTtl_spec {src : List Dns.RR} {r : Dns.RR} (hr : r ∈ src) :
    ∃ s ∈ src, Dns.SameRRSet s r ∧ s.ttlRaw = minimumTtl src r ∧
      ∀ t ∈ src, Dns.SameRRSet t r → s.ttlRaw.val ≤ t.ttlRaw.val := by
  classical
  have hs := Classical.choose_spec (exists_set_least_ttl src r hr)
  exact ⟨_, hs.1, hs.2.1, by simp only [minimumTtl, dite_eq_left hr], hs.2.2⟩

theorem sameRRSet_equalizeTtl_left (src : List Dns.RR) (r s : Dns.RR) :
    Dns.SameRRSet (equalizeTtl src r) s ↔ Dns.SameRRSet r s := by
  rfl

theorem sameRRSet_equalizeTtl_right (src : List Dns.RR) (r s : Dns.RR) :
    Dns.SameRRSet r (equalizeTtl src s) ↔ Dns.SameRRSet r s := by
  rfl

theorem equalizeTtl_sameRR (src : List Dns.RR) (r : Dns.RR) : Dns.SameRR (equalizeTtl src r) r :=
  ⟨sameRRSet_refl r, rfl⟩

theorem equalizeTtl_lowest {src : List Dns.RR} {r : Dns.RR} (hr : r ∈ src) :
    LowestTtlFrom src (equalizeTtl src r) := by
  obtain ⟨s, hs, hset, httl, hmin⟩ := minimumTtl_spec hr
  exact ⟨s, hs, hset, httl.symm, hmin⟩

theorem equalizeTtl_le {src : List Dns.RR} {r : Dns.RR} (hr : r ∈ src) :
    (equalizeTtl src r).ttlRaw.val ≤ r.ttlRaw.val := by
  obtain ⟨s, _, _, httl, hmin⟩ := minimumTtl_spec hr
  change (minimumTtl src r).val ≤ r.ttlRaw.val
  rw [← httl]
  exact hmin r hr (sameRRSet_refl r)

theorem equalizeTtl_uniform {src : List Dns.RR} {r s : Dns.RR} (hr : r ∈ src) (hs : s ∈ src)
    (hset : Dns.SameRRSet r s) : (equalizeTtl src r).ttlRaw = (equalizeTtl src s).ttlRaw := by
  obtain ⟨x, hx, hxset, hxttl, hxmin⟩ := minimumTtl_spec hr
  obtain ⟨y, hy, hyset, hyttl, hymin⟩ := minimumTtl_spec hs
  change minimumTtl src r = minimumTtl src s
  rw [← hxttl, ← hyttl]
  apply Fin.ext
  apply Nat.le_antisymm
  · exact hxmin y hy (sameRRSet_trans hyset (sameRRSet_symm hset))
  · exact hymin x hx (sameRRSet_trans hxset hset)

theorem sameRR_refl (r : Dns.RR) : Dns.SameRR r r := ⟨sameRRSet_refl r, rfl⟩

theorem sameRR_symm {r s : Dns.RR} (h : Dns.SameRR r s) : Dns.SameRR s r :=
  ⟨sameRRSet_symm h.1, h.2.symm⟩

theorem sameRR_trans {r s t : Dns.RR} (h : Dns.SameRR r s) (g : Dns.SameRR s t) :
    Dns.SameRR r t := ⟨sameRRSet_trans h.1 g.1, h.2.trans g.2⟩

noncomputable def distinctRR : List Dns.RR → List Dns.RR :=
  open Classical in
  fun src => match src with
  | [] => []
  | r :: rs =>
    let tail := distinctRR rs
    if ∃s ∈ tail, Dns.SameRR r s then tail else r :: tail

theorem distinctRR_mem {src : List Dns.RR} {r : Dns.RR} (h : r ∈ distinctRR src) : r ∈ src := by
  classical
  induction src with
  | nil => cases h
  | cons s src ih =>
    simp only [distinctRR] at h
    split at h
    · exact List.mem_cons_of_mem s (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem s (ih h)

theorem distinctRR_covers (src : List Dns.RR) :
    ∀ r ∈ src, ∃ s ∈ distinctRR src, Dns.SameRR s r := by
  classical
  induction src with
  | nil => simp
  | cons r src ih =>
    intro s hs
    simp only [distinctRR]
    split
    · rename_i h
      rcases List.mem_cons.mp hs with rfl | hs
      · obtain ⟨t, ht, hsame⟩ := h
        exact ⟨t, ht, sameRR_symm hsame⟩
      · exact ih s hs
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨s, List.mem_cons_self, sameRR_refl s⟩
      · obtain ⟨t, ht, hsame⟩ := ih s hs
        exact ⟨t, List.mem_cons_of_mem r ht, hsame⟩

theorem distinctRR_pairwise (src : List Dns.RR) :
    (distinctRR src).Pairwise (fun r s => ¬ Dns.SameRR r s) := by
  classical
  induction src with
  | nil => exact List.Pairwise.nil
  | cons r src ih =>
    simp only [distinctRR]
    split
    · exact ih
    · rename_i h
      exact List.pairwise_cons.mpr ⟨fun s hs hsame => h ⟨s, hs, hsame⟩, ih⟩

noncomputable def equalizeSection (src : List Dns.RR) : List Dns.RR :=
  distinctRR (src.map (equalizeTtl src))

theorem equalizeSection_source {src : List Dns.RR} {r : Dns.RR} (hr : r ∈ equalizeSection src) :
    ∃ s ∈ src, r = equalizeTtl src s := by
  obtain ⟨s, hs, heq⟩ := List.mem_map.mp (distinctRR_mem hr)
  exact ⟨s, hs, heq.symm⟩

theorem equalizeSection_covers (src : List Dns.RR) (r : Dns.RR) (hr : r ∈ src) :
    ∃ s ∈ equalizeSection src, Dns.SameRR s r := by
  obtain ⟨s, hs, hsame⟩ := distinctRR_covers (src.map (equalizeTtl src))
    (equalizeTtl src r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  exact ⟨s, hs, sameRR_trans hsame (equalizeTtl_sameRR src r)⟩

theorem equalizeSection_lowest {src : List Dns.RR} {r : Dns.RR} (hr : r ∈ equalizeSection src) :
    LowestTtlFrom src r := by
  obtain ⟨s, hs, rfl⟩ := equalizeSection_source hr
  exact equalizeTtl_lowest hs

theorem equalizeSection_uniform {src : List Dns.RR} {r s : Dns.RR}
    (hr : r ∈ equalizeSection src) (hs : s ∈ equalizeSection src)
    (hset : Dns.SameRRSet r s) : r.ttlRaw = s.ttlRaw := by
  obtain ⟨x, hx, rfl⟩ := equalizeSection_source hr
  obtain ⟨y, hy, rfl⟩ := equalizeSection_source hs
  exact equalizeTtl_uniform hx hy hset

theorem equalizeSection_pairwise (src : List Dns.RR) :
    (equalizeSection src).Pairwise (fun r s => ¬ Dns.SameRR r s) := distinctRR_pairwise _

theorem equalizeSection_sameRR_source {src : List Dns.RR} {r : Dns.RR}
    (hr : r ∈ equalizeSection src) : ∃ s ∈ src, Dns.SameRR r s := by
  obtain ⟨s, hs, rfl⟩ := equalizeSection_source hr
  exact ⟨s, hs, equalizeTtl_sameRR src s⟩

theorem equalizeTtl_sameSpelling (src : List Dns.RR) (r : Dns.RR) :
    SameSpelling (equalizeTtl src r) r := ⟨rfl,rfl,rfl,rfl⟩

theorem equalizeSection_spelling_source {src : List Dns.RR} {r : Dns.RR}
    (hr : r ∈ equalizeSection src) : ∃ s ∈ src, SameSpelling r s := by
  obtain ⟨s,hs,rfl⟩ := equalizeSection_source hr
  exact ⟨s,hs,equalizeTtl_sameSpelling src s⟩

noncomputable def packetAddresses (held answer : List Dns.RR) : List Dns.RR :=
  open Classical in
  (equalizeSection held).filter fun r => decide (¬ ∃ a ∈ answer, Dns.SameRRSet r a)

noncomputable def normalizedPacket (held : List Dns.RR) (m : Dns.Message) : Dns.Message :=
  {m with answer := equalizeSection m.answer
          authority := equalizeSection m.authority
          additional := (packetAddresses held m.answer).map .rr ++ m.opt?.toList.map .opt}

theorem rr_option_opt (rs : List Dns.RR) (opt : Option Dns.Opt) :
    Dns.Message.opt? ⟨h, qs, an, ns, rs.map .rr ++ opt.toList.map .opt⟩ = opt := by
  induction rs with
  | nil => cases opt <;> rfl
  | cons r rs ih => exact ih

theorem rr_option_additionalRRs (rs : List Dns.RR) (opt : Option Dns.Opt) :
    Dns.Message.additionalRRs ⟨h, qs, an, ns, rs.map .rr ++ opt.toList.map .opt⟩ = rs := by
  induction rs with
  | nil => cases opt <;> rfl
  | cons r rs ih => exact congrArg (List.cons r) ih

theorem normalizedPacket_additionalRRs (held : List Dns.RR) (m : Dns.Message) :
    (normalizedPacket held m).additionalRRs = packetAddresses held m.answer := rr_option_additionalRRs _ _

theorem packetAddresses_source {held answer : List Dns.RR} {r : Dns.RR}
    (hr : r ∈ packetAddresses held answer) : ∃ s ∈ held, Dns.SameRR r s :=
  equalizeSection_sameRR_source (List.mem_filter.mp hr).1

theorem packetAddresses_spelling_source {held answer : List Dns.RR} {r : Dns.RR}
    (hr : r ∈ packetAddresses held answer) : ∃ s ∈ held, SameSpelling r s :=
  equalizeSection_spelling_source (List.mem_filter.mp hr).1

theorem normalizedPacket_addresses (held : List Dns.RR) (m : Dns.Message)
    (hcover : ∀a ∈ held, ∀ b ∈ m.answer, Dns.SameRRSet a b → ∃ x ∈ m.answer, Dns.SameRR x a) :
    Dns.AdditionalAddresses held (normalizedPacket held m) := by
  classical
  intro r hr n six htarget a ha hname hclass htype
  by_cases hanswer : ∃ b ∈ m.answer, Dns.SameRRSet a b
  · obtain ⟨b, hb, hset⟩ := hanswer
    obtain ⟨x, hx, hsame⟩ := hcover a ha b hb hset
    obtain ⟨y, hy, hyn⟩ := equalizeSection_covers m.answer x hx
    exact ⟨y, List.mem_append_left _ hy, sameRR_trans hyn hsame⟩
  · obtain ⟨x, hx, hsame⟩ := equalizeSection_covers held a ha
    have hkeep : ¬ ∃ b ∈ m.answer, Dns.SameRRSet x b := by
      rintro ⟨b, hb, hset⟩
      exact hanswer ⟨b, hb, sameRRSet_trans (sameRRSet_symm hsame.1) hset⟩
    have hx' : x ∈ packetAddresses held m.answer := List.mem_filter.mpr ⟨hx, by simpa using hkeep⟩
    refine ⟨x, ?_, hsame⟩
    rw [normalizedPacket_additionalRRs]
    exact List.mem_append_right _ hx'

theorem normalizedPacket_packetized (held : List Dns.RR) (m : Dns.Message)
    (hcover : ∀a ∈ held, ∀ b ∈ m.answer, Dns.SameRRSet a b → ∃ x ∈ m.answer, Dns.SameRR x a) :
    Packetized held m (normalizedPacket held m) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, rr_option_opt _ _, ?_, normalizedPacket_addresses held m hcover, ?_, ?_, ?_⟩
  · exact equalizeSection_covers m.answer
  · exact fun x hx => equalizeSection_spelling_source hx
  · exact equalizeSection_covers m.authority
  · exact fun x hx => equalizeSection_spelling_source hx
  · intro x hx
    rw [normalizedPacket_additionalRRs] at hx
    exact packetAddresses_spelling_source hx
  · exact fun x hx => equalizeSection_lowest hx
  · exact fun x hx => equalizeSection_lowest hx
  · intro x hx
    rw [normalizedPacket_additionalRRs] at hx
    exact equalizeSection_lowest (List.mem_filter.mp hx).1

theorem packetAddresses_no_answer {held answer : List Dns.RR} {r s : Dns.RR}
    (hr : r ∈ equalizeSection answer) (hs : s ∈ packetAddresses held answer) :
    ¬ Dns.SameRRSet r s := by
  classical
  obtain ⟨x, hx, rfl⟩ := equalizeSection_source hr
  have hkeep : ¬∃ a ∈ answer, Dns.SameRRSet s a := by
    simpa only [packetAddresses, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp hs).2
  intro hset
  exact hkeep ⟨x, hx, sameRRSet_symm hset⟩

theorem equalizeSection_disjoint {as bs : List Dns.RR}
    (h : ∀a ∈ as, ∀b ∈ bs, ¬ Dns.SameRRSet a b)
    {r s : Dns.RR} (hr : r ∈ equalizeSection as) (hs : s ∈ equalizeSection bs) :
    ¬ Dns.SameRRSet r s := by
  obtain ⟨x, hx, rfl⟩ := equalizeSection_source hr
  obtain ⟨y, hy, rfl⟩ := equalizeSection_source hs
  exact h x hx y hy

theorem packetAddresses_no_authority {held answer authority : List Dns.RR}
    (hheld : ∀a ∈ held, a.type.val = 1 ∨ a.type.val = 28)
    (hauth : ∀a ∈ authority, a.type.val ≠ 1 ∧ a.type.val ≠ 28)
    {r s : Dns.RR} (hr : r ∈ equalizeSection authority) (hs : s ∈ packetAddresses held answer) :
    ¬ Dns.SameRRSet r s := by
  obtain ⟨x, hx, rfl⟩ := equalizeSection_source hr
  obtain ⟨y, hy, rfl⟩ := equalizeSection_source (List.mem_filter.mp hs).1
  intro hset
  have htype := congrArg Fin.val hset.2.2.1
  change x.type.val = y.type.val at htype
  obtain ⟨h1,h28⟩ := hauth x hx
  rcases hheld y hy with h | h <;> omega

theorem normalizedPacket_rrsetRules (held : List Dns.RR) (m : Dns.Message)
    (hheld : ∀a ∈ held, a.type.val = 1 ∨ a.type.val = 28)
    (hauth : ∀a ∈ m.authority, a.type.val ≠ 1 ∧ a.type.val ≠ 28)
    (hsep : ∀a ∈ m.answer, ∀b ∈ m.authority, ¬ Dns.SameRRSet a b) :
    Dns.ResponseRRSetRules (normalizedPacket held m) := by
  have has (r s) (hr : r ∈ equalizeSection m.answer) (hs : s ∈ equalizeSection m.authority) :=
    equalizeSection_disjoint hsep hr hs
  have hae (r s) (hr : r ∈ equalizeSection m.answer) (hs : s ∈ packetAddresses held m.answer) :=
    packetAddresses_no_answer hr hs
  have hse (r s) (hr : r ∈ equalizeSection m.authority) (hs : s ∈ packetAddresses held m.answer) :=
    packetAddresses_no_authority hheld hauth hr hs
  have hrecords : (normalizedPacket held m).records = equalizeSection m.answer ++
      equalizeSection m.authority ++ packetAddresses held m.answer := by
    rw [Dns.Message.records, normalizedPacket_additionalRRs]
    rfl
  have huniform : ∀r ∈ (normalizedPacket held m).records,
      ∀s ∈ (normalizedPacket held m).records, Dns.SameRRSet r s → r.ttlRaw = s.ttlRaw := by
    intro r hr s hs hset
    rw [hrecords] at hr hs
    simp only [List.mem_append] at hr hs
    rcases hr with (hr|hr)|hr <;> rcases hs with (hs|hs)|hs
    · exact equalizeSection_uniform hr hs hset
    · exact False.elim (has r s hr hs hset)
    · exact False.elim (hae r s hr hs hset)
    · exact False.elim (has s r hs hr (sameRRSet_symm hset))
    · exact equalizeSection_uniform hr hs hset
    · exact False.elim (hse r s hr hs hset)
    · exact False.elim (hae s r hs hr (sameRRSet_symm hset))
    · exact False.elim (hse s r hs hr (sameRRSet_symm hset))
    · exact equalizeSection_uniform (List.mem_filter.mp hr).1 (List.mem_filter.mp hs).1 hset
  refine ⟨huniform, ?_, ?_, ?_, ?_⟩
  · rw [hrecords]
    simp only [List.pairwise_append]
    refine ⟨⟨equalizeSection_pairwise _, equalizeSection_pairwise _, ?_⟩, ?_, ?_⟩
    · exact fun a ha b hb hsame => has a b ha hb hsame.1
    · exact List.Pairwise.filter _ (equalizeSection_pairwise held)
    · intro a ha b hb hsame
      rcases List.mem_append.mp ha with ha | ha
      · exact hae a b ha hb hsame.1
      · exact hse a b ha hb hsame.1
  · intro a ha b hb
    rw [normalizedPacket_additionalRRs] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact has a b ha hb
    · exact hae a b ha hb
  · intro a ha b hb
    rw [normalizedPacket_additionalRRs] at hb
    exact hse a b ha hb
  · intro r hr
    rw [normalizedPacket_additionalRRs] at hr
    obtain ⟨s, hs, rfl⟩ := equalizeSection_source (List.mem_filter.mp hr).1
    rcases hheld s hs with h | h <;> change s.type.val ≠ 6 <;> omega

#print axioms packetAddresses_no_answer
#print axioms equalizeSection_disjoint
#print axioms packetAddresses_no_authority
#print axioms normalizedPacket_rrsetRules

#print axioms equalizeSection_sameRR_source
#print axioms equalizeTtl_sameSpelling
#print axioms equalizeSection_spelling_source
#print axioms rr_option_opt
#print axioms rr_option_additionalRRs
#print axioms normalizedPacket_additionalRRs
#print axioms packetAddresses_source
#print axioms packetAddresses_spelling_source
#print axioms normalizedPacket_addresses
#print axioms normalizedPacket_packetized

#print axioms sameRR_refl
#print axioms sameRR_symm
#print axioms sameRR_trans
#print axioms distinctRR_mem
#print axioms distinctRR_covers
#print axioms distinctRR_pairwise
#print axioms equalizeSection_source
#print axioms equalizeSection_covers
#print axioms equalizeSection_lowest
#print axioms equalizeSection_uniform
#print axioms equalizeSection_pairwise

#print axioms sameRRSet_refl
#print axioms sameRRSet_symm
#print axioms sameRRSet_trans
#print axioms exists_least_ttl
#print axioms exists_set_least_ttl
#print axioms minimumTtl_spec
#print axioms sameRRSet_equalizeTtl_left
#print axioms sameRRSet_equalizeTtl_right
#print axioms equalizeTtl_sameRR
#print axioms equalizeTtl_lowest
#print axioms equalizeTtl_le
#print axioms equalizeTtl_uniform

end DnsEngine.Interface
