import DnsEngine.Lemmas.Responder.Lookup.Exact.SameData

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish
open DnsResponderLookupNegative (AInv negative_ainv additional_ainv)

namespace DnsResponderLookupExact
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}
variable (MI : responder.Memory M Z R B O S X)

/-- `beside_answers`: whether the staged name `m` owns a row of zone `z` of
TYPE `qtype`, a TYPE that may be beside a CNAME (`BesideAt`). -/
theorem beside_answers_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hg : StoreGood MI config s)
    (z at_ : Usize) (qtype : U16) (m : Dns.Name) (hmv : m.Valid) (hm : StagedName MI s rp at_ m) :
    ∃ b, responder.resolve.Server.beside_answers MI s z at_ qtype = ok b ∧
      (b = true ↔ BesideAt (recordRows MI s) (octetsOf MI s) z qtype m) := by
  unfold responder.resolve.Server.beside_answers
  rw [beside_cname_eq]
  simp only [bind_ok]
  by_cases hb : Beside qtype.val
  · simp only [decide_eq_true_eq, hb, ↓reduceIte]
    obtain ⟨st, _, _, _hr12⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr12
    obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
    obtain ⟨o, ho, hiff⟩ := first_at_spec MI hlaw (hg.toW MI none) z st at_ (some qtype) m rest hmv hrest
    simp only [hst, ho, bind_ok]
    refine ⟨_, rfl, ?_⟩
    constructor
    · intro hs
      cases o with
      | none => simp [core.option.Option.is_some] at hs
      | some c =>
        obtain ⟨hil, y, _hfas⟩ := first_at_some MI hlaw hg z st at_ _ m rest hmv hrest c ho
        have hy := _hfas.rr_eq; have hcz := _hfas.zone_eq; have hk := _hfas.kind_eq; have he := _hfas.name_equiv
        exact ⟨hb, _, List.getElem_mem hil, ⟨y, hy, hcz, ⟨hk _ rfl, he⟩⟩⟩
    · rintro ⟨-, r, hr, ⟨y, hy, hrz, ⟨hrk, he⟩⟩⟩
      cases o with
      | none =>
        exfalso
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
        exact (hiff.mp rfl) j hj y hy hrz (fun kk hkk => by cases hkk; exact hrk) he
      | some c => rfl
  · simp only [decide_eq_true_eq, hb, ↓reduceIte]
    exact ⟨false, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun h => hb h.1⟩

/-- `node` at the name `m` of zone `z` (RFC 1034 4.3.2 step 3a). With QTYPE
neither CNAME nor `*` and a CNAME row of the zone at `m`: that row's RR goes to
the answer section and the lookup goes on to its target. Otherwise, on a reply
with no answer yet: every row of the zone owned by `m` that the QTYPE selects
goes to the answer, and nothing else; with none, NODATA (RCODE NOERROR). -/
theorem node_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (z at_ len : Usize) (hz : z.val < s.zones_len.val)
    (m : Dns.Name) (hmv : m.Valid) (hm : StagedName MI s rp at_ m) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (∀ a l, r = .Ok (.Next a l) → rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY ∧
      ¬ BesideAt (recordRows MI s) (octetsOf MI s) z rp.qtype m ∧ SameHead rp rp' ∧ ∃ c ∈ recordRows MI s, ∃ y, rrOf (octetsOf MI s) c = some y ∧ c.zone = z ∧
        c.kind = responder.store.CNAME ∧ Dns.Name.Equiv y.name m ∧
        AInv MI config held .Answer (A ++ [y]) s' rp' ∧
        ∃ t, y.rdata = .cname t ∧ t.Valid ∧ l.val = t.flat.length ∧ StagedName MI s' rp' a t) ∧
    (r = .Ok .Done →
      (rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY ∨
        ¬ CnameAt (recordRows MI s) (octetsOf MI s) z m ∨
        BesideAt (recordRows MI s) (octetsOf MI s) z rp.qtype m) ∧
      ∃ Bs ph, AInv MI config held ph (A ++ Bs) s' rp' ∧
        (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z rp.qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z rp.qtype m (A ++ Bs) ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR)) := by
  have hg := hI.good
  have hloop : ∀ fresh,
      (responder.resolve.Server.node_loop0 MI s rp z at_ rp.qtype fresh 0#i32 0#usize = ok (r, s', rp') ∨
        responder.resolve.Server.node_loop1 MI s rp z at_ rp.qtype fresh 0#i32 0#usize = ok (r, s', rp')) →
      ∀ st, r = .Ok st → st = .Done ∧
      ∃ Bs ph, AInv MI config held ph (A ++ Bs) s' rp' ∧
        (∀ x ∈ Bs, SelRR (recordRows MI s) (octetsOf MI s) z rp.qtype m x) ∧
        SelIn (recordRows MI s) (octetsOf MI s) z rp.qtype m (A ++ Bs) ∧
        rp'.aa = rp.aa ∧ rp'.blocked = rp.blocked ∧
        (rp'.rcode = rp.rcode ∨ rp'.rcode = responder.write.NOERROR) := by
    intro fresh hl st hst
    have hI' : AInv MI config held .Answer (A ++ []) s rp := by simpa using hI
    have hS0 : SelIn ((recordRows MI s).take (0#usize).val) (octetsOf MI s) z rp.qtype m (A ++ []) := by
      intro r0 hr0; simp at hr0
    rcases hl with hl | hl
    · exact node_loop0_scan MI hlaw z at_ rp.qtype m hmv A fresh _ s rp 0#i32 0#usize [] r s' rp' le_rfl hI' hz hm
        (fun x hx => by simp at hx) hS0 hl st hst
    · exact node_loop1_scan MI hlaw z at_ rp.qtype m hmv A fresh _ s rp 0#i32 0#usize [] r s' rp' le_rfl hI' hz hm
        (fun x hx => by simp at hx) hS0 hl st hst
  unfold responder.resolve.Server.node at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok h
  obtain ⟨b', hb', hbiff⟩ := beside_answers_spec MI hlaw hg z at_ rp.qtype m hmv hm
  rw [hb', ok.injEq] at hb; subst hb
  split at h
  · rename_i hq
    have hq' : rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY ∧ b' = false := by
      revert hq; cases b' <;> simp
    obtain ⟨hq1, hq2, hqb⟩ := hq'
    have hnb : ¬ BesideAt (recordRows MI s) (octetsOf MI s) z rp.qtype m := fun hB => by
      have := hbiff.mpr hB; rw [hqb] at this; cases this
    obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
    split at h
    · obtain ⟨o', ho', hiff⟩ := first_at_spec MI hlaw (hg.toW MI none) z st at_ (some responder.store.CNAME) m rest
        hmv hrest
      rw [ho, ok.injEq] at ho'; subst ho'
      have hnoc : ¬ CnameAt (recordRows MI s) (octetsOf MI s) z m := by
        rintro ⟨c, hc, y, ⟨hy, hcz, hck, he⟩⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
        exact (hiff.mp rfl) j hj y hy hcz (fun kk hkk => by cases hkk; exact hck) he
      refine ⟨fun a l hal => ?_, fun hst' => ?_⟩
      · exact absurd hal (node_loop0_no_next MI hlaw z at_ rp.qtype _ _ s rp 0#i32 0#usize r s' rp' le_rfl h a l)
      · exact ⟨Or.inr (Or.inr (Or.inl hnoc)), (hloop _ (Or.inl h) _ hst').2⟩
    · rename_i c
      obtain ⟨hil, y, _hfas⟩ := first_at_some MI hlaw hg z st at_ _ m rest hmv hrest c ho
      have hc := _hfas.in_records; have hy := _hfas.rr_eq; have hcz := _hfas.zone_eq; have hk := _hfas.kind_eq
      have he := _hfas.name_equiv
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, hsh, hadd⟩ := add_answer_ainv MI hlaw hI c hc h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        obtain ⟨hil', y', hy', _hr11⟩ := hadd val hr1; obtain ⟨I1, hdl, hat⟩ := _hr11
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [hm1.keeps.record] at hrow
        obtain ⟨hil2, y2, hrec, hrowok⟩ := row_view MI hlaw (hg.toW MI none) c hc
        rw [hrec, ok.injEq] at hrow; subst hrow
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hy, Option.some.injEq] at hy'; subst hy'
        refine ⟨fun a l hal => ?_, fun hst' => ?_⟩
        · simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
          obtain ⟨rfl, rfl⟩ := hal
          rw [hrowok.rr, Option.some.injEq] at hy; subst hy
          obtain ⟨t, ht, htv, -⟩ := DnsResponderLookupBuilt.cname_target hrowok hg.sizes.octets (hk _ rfl)
          have hdlen : (Dns.flatRData y2.rdata).length = ((recordRows MI s)[c.val]'hil).data_len.val := by
            have := congrArg List.length hrowok.flat
            have hd := hrowok.data
            have := hg.sizes.octets
            simp only [Dns.slice, List.length_take, List.length_drop] at *
            omega
          refine ⟨hq1, hq2, hnb, ⟨hsh, _, List.getElem_mem hil, ⟨y2, hrowok.rr, hcz, ⟨hk _ rfl, he, I1, ⟨t, ht, htv, ⟨by rw [← hdlen, ht]; rfl, fun st h => ?_⟩⟩⟩⟩⟩⟩
          have := hat st h; rw [ht] at this; exact this
        · cases hst'
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        exact ⟨fun a l hal => (by cases hal), fun hst' => (by cases hst')⟩
  · rename_i hq
    refine ⟨fun a l hal => ?_, fun hst' => ?_⟩
    · exact absurd hal (node_loop1_no_next MI hlaw z at_ rp.qtype _ _ s rp 0#i32 0#usize r s' rp' le_rfl h a l)
    · have hq' : rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY ∨ b' = true := by
        by_cases h1 : rp.qtype = responder.store.CNAME
        · exact Or.inl h1
        · by_cases h2 : rp.qtype = responder.resolve.ANY
          · exact Or.inr (Or.inl h2)
          · right; right; revert hq; cases b' <;> simp [h1, h2]
      refine ⟨?_, (hloop _ (Or.inr h) _ hst').2⟩
      rcases hq' with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (hbiff.mp h1)))




/-! ## `dname`: a name below a DNAME -/

/-- `inv_restage` with the answer section's RRs. -/
theorem ainv_restage (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AInv MI config held ph A s rp)
    (t : S) (i : Usize) (hm : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t } }
      { rp with staged := i })
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → i.val ≤ st.length) :
    AInv MI config held ph A { s with arenas := { s.arenas with stage := t } } { rp with staged := i } := by
  have _hs9 := hI; have hg := _hs9.good; have hd := _hs9.data; obtain ⟨L, hb, hf, _hr10⟩ := _hs9.rows
  obtain ⟨ho, ha⟩ := _hr10
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hg
  refine {
    good := hg',
    data := (by rw [hd', hd]),
    rows := ⟨L, ?_, hf, ⟨ho, ha⟩⟩ }
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
  have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
  obtain ⟨st', hst', hl, htk⟩ := hm.keeps.stage hst
  have hi := hm.staged
  have hp : st.val.take rp.staged.val <+: st'.val.take i.val := by
    rw [← htk]
    have : st'.val.take rp.staged.val = (st'.val.take i.val).take rp.staged.val := by
      rw [List.take_take, Nat.min_eq_left (by simpa using hi)]
    rw [this]; exact List.take_prefix _ _
  exact ⟨st', rows, {
      stage_ref := hst',
      sections_ref := hrows,
      staged_le := (by rw [hl]; exact hle st hst),
      answers_len := hA,
      authorities_len := hN,
      glue_len := hG,
      extra_len := hE,
      sections_fit := hcnt,
      answers_flat := forall₂_prefix hp fA,
      authorities_flat := forall₂_prefix hp fN,
      glue_flat := forall₂_prefix hp fG,
      extra_flat := forall₂_prefix hp fE }⟩

/-- The CNAME `dname` makes for the name `m` below the DNAME `y` with target
`t`: owned by `m`, the DNAME's CLASS and TTL, pointing at `m` with the
DNAME's owner replaced by `t` (RFC 6672 3.1). -/
def synthCname (m : Dns.Name) (y : Dns.RR) (t : Dns.Name) : Dns.RR :=
  {
    «name» := m,
    type := fin16 responder.store.CNAME,
    rclass := y.rclass,
    ttlRaw := y.ttlRaw,
    rdata := .cname (m.take (m.length - y.name.length) ++ t) }

/-- `dname` at the name `m` below the DNAME row `d` of target `t` (RFC 6672
3.2 step 3c): the DNAME's RR goes to the answer section unless a SameRR copy
is there; then YXDOMAIN when the name with the DNAME's owner replaced by `t`
is longer than 255 octets (RFC 6672 2.2), otherwise the synthesized CNAME
(`synthCname`) goes at the end and the lookup goes on to that name. -/
structure DnameAInvAt (config : responder.Config) (held A : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (d : Usize) (m : Dns.Name)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply)
    (hil : d.val < (recordRows MI s).length) (y : Dns.RR) (t : Dns.Name) : Prop where
  rr_eq : rrOf (octetsOf MI s) ((recordRows MI s)[d.val]'hil) = some y
  rdata_eq : y.rdata = .fields [] [t] []
  target_valid : t.Valid
  type_dname : y.type.val = 39
  on_done : r = .Ok .Done → ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
    ((AInv MI config held .Answer A1 s' rp' ∧ rp'.rcode = responder.write.YXDOMAIN ∧ rp'.aa = rp.aa ∧
      rp'.blocked = rp.blocked ∧ y.name.length ≤ m.length ∧
      255 < (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length) ∨
     ((rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY) ∧ SameHead rp rp' ∧
      y.name.length ≤ m.length ∧ Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) ∧
      AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp'))
  on_next : ∀ a l, r = .Ok (.Next a l) → ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
    SameHead rp rp' ∧ y.name.length ≤ m.length ∧
    Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) ∧
    l.val = (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length ∧
    StagedName MI s' rp' a (m.take (m.length - y.name.length) ++ t) ∧
    AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp' ∧
    rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY

theorem dname_ainv (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (m : Dns.Name) (hmv : m.Valid) (hml : len.val = m.flat.length) (hm : StagedName MI s rp at_ m) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    ∃ (hil : d.val < (recordRows MI s).length) (y : Dns.RR) (t : Dns.Name),
      DnameAInvAt MI config held A s rp d m r s' rp' hil y t := by
  obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hI.good.toW MI none) d hd
  obtain ⟨t, hyt, htv, hy39⟩ := dname_target hrow hI.good.sizes.octets (hdk hil)
  obtain ⟨hyty, hycl, hytt⟩ := rrOf_fields hrow.rr
  suffices hbody :
      (r = .Ok .Done → ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
        ((AInv MI config held .Answer A1 s' rp' ∧ rp'.rcode = responder.write.YXDOMAIN ∧ rp'.aa = rp.aa ∧
          rp'.blocked = rp.blocked ∧ y.name.length ≤ m.length ∧
          255 < (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length) ∨
         ((rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY) ∧ SameHead rp rp' ∧
          y.name.length ≤ m.length ∧ Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) ∧
          AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp'))) ∧
      (∀ a l, r = .Ok (.Next a l) → ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
        SameHead rp rp' ∧ y.name.length ≤ m.length ∧
        Dns.Name.Valid (m.take (m.length - y.name.length) ++ t) ∧
        l.val = (Dns.Name.flat (m.take (m.length - y.name.length) ++ t)).length ∧
        StagedName MI s' rp' a (m.take (m.length - y.name.length) ++ t) ∧
        AInv MI config held .Answer (A1 ++ [synthCname m y t]) s' rp' ∧
        rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY) by
    exact ⟨hil, y, t, {
      rr_eq := hrow.rr, rdata_eq := hyt, target_valid := htv, type_dname := hy39,
      on_done := hbody.1, on_next := hbody.2 }⟩
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hsh1, hm1, hadd1⟩ := add_once_ainv MI hlaw hI d hd h1
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  obtain ⟨hil', y', hy', hcase⟩ := hadd1 (branch_cont hcf)
  rw [hrow.rr, Option.some.injEq] at hy'; subst hy'
  obtain ⟨A1, hA1, I1⟩ : ∃ A1, ((A1 = A ∧ ∃ x ∈ A, Dns.SameRR x y) ∨ A1 = A ++ [y]) ∧
      AInv MI config held .Answer A1 s1 rp1 := by
    rcases hcase with ⟨I1, hc⟩ | I1
    · exact ⟨A, Or.inl ⟨rfl, hc⟩, I1⟩
    · exact ⟨A ++ [y], Or.inr rfl, I1⟩
  have hn1 := StagedName.moves MI hlaw hm hm1
  obtain ⟨row, hrow1, h⟩ := bind_eq_ok h
  rw [hm1.keeps.record, hrec, ok.injEq] at hrow1; subst hrow1
  obtain ⟨st1, hst1, h⟩ := bind_eq_ok h
  obtain ⟨oc, hoc, h⟩ := bind_eq_ok h
  obtain ⟨above, habove, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨pre, hpre, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have hi3v := add_val hi3
  have hov : octetsOf MI s = wireOf oc.val := by
    obtain ⟨oc', hoc', hov⟩ := octets_ok MI hlaw s
    have hoc1 : responder.store.Server.octets MI s1 = responder.store.Server.octets MI s := by
      obtain ⟨t1, t2, he, _hr8⟩ := hm1.keeps; obtain ⟨-, -⟩ := _hr8; rw [he]; rfl
    rw [hoc1, hoc', ok.injEq] at hoc; rw [hov, hoc]
  -- the DNAME's owner, its labels
  obtain ⟨av, hav, havv⟩ := DnsEngineNames.zones_labels_rfc oc _ y.name _ hrow.owner.1
    (drop_of_nameAt oc hov hrow.owner)
  rw [hav, ok.injEq] at habove
  have hav' : above.val = y.name.length := by rw [← habove]; exact havv
  -- the name at `at_`, its labels and the octets of its first `i1` labels
  obtain ⟨rest, hrest⟩ := drop_of_at (hn1 st1 hst1)
  obtain ⟨iv, hiv, hivv⟩ := DnsEngineNames.zones_labels_rfc st1 at_ m rest hmv hrest
  rw [hi, ok.injEq] at hiv; subst hiv
  have hi1v := sub_val hi1
  have hle : y.name.length ≤ m.length := by omega
  have hi1m : i1.val = m.length - y.name.length := by omega
  obtain ⟨pos, hpos, hposd⟩ := skip_spec st1 at_ i1 m rest (by omega) hmv.1 hrest
  rw [hi2, ok.injEq] at hpos; subst hpos
  have hprev := sub_val hpre
  have hflat := flat_split m i1.val
  have hfl0 : 0 < (Dns.Name.flat (m.drop i1.val)).length := by simp [flat_eq]
  have hpre_len : pre.val = (encs (m.take i1.val)).length := by
    have e1 := congrArg List.length hrest
    have e2 := congrArg List.length hposd
    rw [hflat] at e1
    simp only [List.length_map, List.length_drop, List.length_append] at e1 e2
    omega
  have hA : wireOf ((st1.val.drop at_.val).take pre.val) = encs (m.take i1.val) := by
    have : wireOf ((st1.val.drop at_.val).take pre.val) =
        ((st1.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv)).take pre.val := by
      simp [wireOf, List.map_take]
    rw [this, hrest, hflat, List.append_assoc, hpre_len, List.take_left]
  have hB : wireOf ((oc.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
      ((recordRows MI s)[d.val]'hil).data_len.val) = t.flat := by
    rw [wireOf_seg, ← hov, hrow.flat, hyt]
    simp [Dns.flatRData]
  have htl : t.flat.length = ((recordRows MI s)[d.val]'hil).data_len.val := by
    rw [← hB, wireOf_length, List.length_take, List.length_drop]
    have := hrow.data; have := hI.good.sizes.octets
    have : (octetsOf MI s).length = oc.val.length := by rw [hov, wireOf_length]
    omega
  have hm'len0 : (Dns.Name.flat (m.take i1.val ++ t)).length = i3.val := by
    rw [flat_append, List.length_append, ← hpre_len, htl, hi3v]
  rw [← hi1m]
  split at h
  · rename_i hg3
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun _ => ⟨A1, hA1, Or.inl ⟨I1.head _ _ _, rfl, hsh1.2.1, ⟨hsh1.2.2, hle, ?_⟩⟩⟩, fun a l h => (by cases h)⟩
    rw [hm'len0]
    simp only [responder.names.NAME_MAX, gt_iff_lt] at hg3; scalar_tac
  rename_i hg3
  have hi3le : i3.val ≤ 255 := by
    simp only [responder.names.NAME_MAX, gt_iff_lt, not_lt] at hg3; scalar_tac
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  rename_i nm
  obtain ⟨t2, st2, i', _hsap⟩ :=
    stage_again_prefix MI hlaw s1 rp1 at_ pre st1 hst1 h2
  have hs2 := _hsap.server_eq; have hst2 := _hsap.stage_ref; have hl2 := _hsap.len_eq; have hnm := _hsap.at_eq
  have hrp2 := _hsap.reply_eq; have hi'v := _hsap.staged_val; have hfit2 := _hsap.src_le; have hi'le := _hsap.dst_le
  have hP2 := _hsap.prefix_eq
  obtain ⟨hm2, -, -⟩ := stage_again_moves MI hlaw s1 rp1 at_ pre rp1.staged.val le_rfl Ls1 hLs1 h2
  subst hs2 hrp2 hnm
  have I2 := ainv_restage MI hlaw I1 t2 i' hm2
    (fun st h' => by rw [hst1, ok.injEq] at h'; subst h'; exact hi'le)
  obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hoc2 : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref
      ({ s1 with arenas := { s1.arenas with stage := t2 } } : responder.Server M Z R B O S X).arenas.octets =
      ok oc := hoc
  obtain ⟨t3, st3, hs3, _hr7⟩ := stage_octets_prefix MI hlaw _ _ _ _ st2 hst2
    (by rw [hl2]; exact hi'le) oc hoc2 h3
  obtain ⟨hst3, hl3, hc3⟩ := _hr7
  have hm3 := (stage_octets_moves MI hlaw _ { rp1 with staged := i' } _ _ i'.val le_rfl _
    (hm2.keeps.stageLen hLs1 hlaw) h3).1
  rcases hc3 with ⟨ho3, hrp3, -⟩ | ⟨ho3, hfit3, hroom3, ⟨i'', hi''v, hrp3, hP3⟩⟩
  · subst ho3
    simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  subst ho3
  simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  have I3 := ainv_restage MI hlaw I2 t3 i'' (by rw [← hrp3]; exact hs3 ▸ hm3) (fun st h' => by
    rw [hst2, ok.injEq] at h'; subst h'; rw [hi''v]; exact hroom3)
  subst hs3 hrp3
  obtain ⟨e4, he4, h⟩ := bind_eq_ok h
  obtain ⟨e5, he5, h⟩ := bind_eq_ok h
  obtain ⟨e6, he6, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have he4v := add_val he4
  have he5v := add_val he5
  have he6v := add_val he6
  -- the staged octets
  obtain ⟨L1, ⟨st1', rows1, _hba⟩, -⟩ := I1.rows
  have hst1' := _hba.stage_ref; have hstg1 := _hba.staged_le
  rw [hst1, ok.injEq] at hst1'; subst hst1'
  have hP1l : (st1.val.take rp1.staged.val).length = rp1.staged.val := by
    simp only [List.length_take, Slice.length] at hstg1 ⊢; omega
  set SA := (st1.val.drop at_.val).take pre.val with hAdef
  set SB := (oc.val.drop ((recordRows MI s)[d.val]'hil).data.val).take
    ((recordRows MI s)[d.val]'hil).data_len.val with hBdef
  have hP : st3.val.take i''.val = st1.val.take rp1.staged.val ++ (SA ++ SB) := by
    rw [hP3, hP2, List.append_assoc]
  set m' : Dns.Name := m.take i1.val ++ t with hm'
  have hm'flat : m'.flat = wireOf (SA ++ SB) := by
    rw [hm', flat_append, wireOf_append, hA, hB]
  have hm'len : m'.flat.length = i3.val := hm'len0
  have hm'v : m'.Valid := by
    refine valid_append (fun l hl => hmv.1 l (List.mem_of_mem_take hl)) htv.1 (by rw [← hm', hm'len]; exact hi3le)
  have hatm : Dns.Wire.At (wireOf (st3.val.take i''.val)) rp1.staged.val m'.flat := by
    rw [hP, hm'flat]
    have := at_mid (st1.val.take rp1.staged.val) (SA ++ SB) []
    rwa [List.append_nil, hP1l] at this
  have hp13 : st1.val.take rp1.staged.val <+: st3.val.take i''.val := by rw [hP]; exact List.prefix_append _ _
  let x : Dns.RR := {
    «name» := m,
    type := fin16 responder.store.CNAME,
    rclass := fin16 ((recordRows MI s)[d.val]'hil).«class»,
    ttlRaw := fin32 ((recordRows MI s)[d.val]'hil).ttl,
    rdata := .cname m' }
  have hx : ∀ st : Slice U8, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref t3 = ok st →
      RowFlat (st.val.take i''.val)
        { responder.write.EMPTY with
          «name».wire.start := at_, «name».wire.«end» := e4, kind := responder.store.CNAME,
          «class» := ((recordRows MI s)[d.val]'hil).«class»,
          ttl := ((recordRows MI s)[d.val]'hil).ttl, data.start := rp1.staged, data.«end» := e6 } x := by
    intro st h'
    rw [hst3, ok.injEq] at h'; subst h'
    exact {
      not_opt := by rw [CNAME_val]; decide
      type_eq := rfl
      class_eq := rfl
      ttl_eq := rfl
      name_end := by show e4.val = at_.val + m.flat.length; rw [he4v, hml]
      name_at := by show Dns.Wire.At _ at_.val m.flat; exact at_prefix hp13 (hn1 st1 hst1)
      data_end := by
        show e6.val = rp1.staged.val + (Dns.flatRData (.cname m')).length
        show e6.val = rp1.staged.val + m'.flat.length
        rw [he6v, he5v, hm'len, hi3v]; omega
      data_at := by show Dns.Wire.At _ rp1.staged.val (Dns.flatRData (.cname m')); exact hatm
      data_le := by
        show e6.val ≤ (st3.val.take i''.val).length
        rw [hP, List.length_append, hP1l, ← wireOf_length (SA ++ SB), ← hm'flat, hm'len, he6v, he5v, hi3v]; omega
      name_valid := hmv
      rdata_fits := by
        show Dns.Wire.RData.Fits (Dns.rdataFormat (fin16 responder.store.CNAME).val _) (.cname m')
        rw [fin16_val, CNAME_val, rdataFormat_cname]; exact hm'v
    }
  have g3 := I3.good
  have d3 := I3.data
  have _hs5 := I3; obtain ⟨L3, hb3, hf3, _hr6⟩ := _hs5.rows; obtain ⟨ho3, ha3⟩ := _hr6
  have _hpb := push_built MI hlaw _ _ L3 .Answer _ x hb3 ho3 hx h4
  have e1 := _hpb.staged; have ee2 := _hpb.rcode; have ee3 := _hpb.aa; have ee4 := _hpb.blocked; have hpush := _hpb.built_ok
  have hm4 := push_moves MI hlaw _ _ .Answer _ 0 (Nat.zero_le _) h4
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    exact ⟨fun h => (by cases h), fun a l h => (by cases h)⟩
  obtain ⟨g4, d4⟩ := keeps_good MI hm4.keeps g3
  have hyh := held_of_row MI s _ hil hrow.rr
  have hfx : FromZones held x := by
    rw [hI.data] at hyh
    refine Or.inr (Or.inr ⟨y, hyh, hy39, ⟨?_, ?_, ?_, ⟨m', rfl, hm'v⟩⟩⟩)
    · show (fin16 responder.store.CNAME).val = 5
      rw [fin16_val, CNAME_val]
    · show fin16 _ = y.rclass; rw [hycl]
    · show fin32 _ = y.ttlRaw; rw [hytt]
  have hs4 : s4.arenas.stage = t3 := by
    obtain ⟨_, rows3, _hba3⟩ := hb3
    have hrows3 := _hba3.sections_ref
    obtain ⟨t4, rfl, -⟩ := push_spec MI hlaw _ _ .Answer _ rows3 hrows3 h4
    rfl
  have hxe : x = synthCname m y t := by
    unfold synthCname; rw [hycl, hytt, ← hi1m]
  have answerInv : AInv MI config held .Answer (A1 ++ [synthCname m y t]) s4 rp4 := by
    rw [← hxe]
    exact {
      good := g4,
      data := (by rw [d4, d3]),
      rows := ⟨_, hpush (branch_cont hcf1), allFrom_add hf3 hfx (by simp [rank]), ⟨open_add _ ho3, by rw [show (L3.add .Answer x).an = L3.an ++ [x] from rfl, ha3]⟩⟩ }
  have headSame : SameHead rp rp4 :=
    ⟨ee2.trans hsh1.1, ee3.trans hsh1.2.1, ee4.trans hsh1.2.2⟩
  have queryType : rp4.qtype = rp.qtype :=
    hm4.qtype.trans (hm3.qtype.trans (hm2.qtype.trans hm1.qtype))
  split at h
  · rename_i stop
    have stopType : rp.qtype = responder.store.CNAME ∨ rp.qtype = responder.resolve.ANY := by
      simpa only [queryType, Bool.or_eq_true, decide_eq_true_eq] using stop
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => ⟨A1, hA1, Or.inr ⟨stopType, headSame, hle, ⟨hm'v, answerInv⟩⟩⟩,
      fun _ _ impossible => by cases impossible⟩
  · rename_i follows
    have followType : rp.qtype ≠ responder.store.CNAME ∧ rp.qtype ≠ responder.resolve.ANY := by
      constructor <;> intro same <;> apply follows <;> simp [queryType, same]
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
    simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    refine ⟨A1, hA1, headSame, ⟨hle, hm'v, hm'len.symm, ⟨?_, answerInv, followType⟩⟩⟩
    intro st h'
    rw [hs4, hst3, ok.injEq] at h'; subst h'
    rw [e1]; exact hatm

/-! ## `followed`: a CNAME loop -/

/-- `followed` at the name `m`: true exactly when a CNAME in the answer
section is owned by `m` (RFC 1034 3.6.2: the name was followed before). -/
theorem followed_spec (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {held : List Dns.RR} {A : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : AInv MI config held .Answer A s rp) (at_ : Usize) (m : Dns.Name) (hmv : m.Valid)
    (hm : StagedName MI s rp at_ m) {b : Bool}
    (h : responder.resolve.Server.followed MI s rp at_ = ok b) :
    b = true ↔ ∃ x ∈ A, x.type.val = Dns.RRType.cname ∧ Dns.Name.Equiv x.name m := by
  have _hs2 := hI; obtain ⟨L, hb, _, _hr3⟩ := _hs2.rows; obtain ⟨-, ha⟩ := _hr3
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hcnt := _hba.sections_fit; have fA := _hba.answers_flat
  unfold responder.resolve.Server.followed at h
  obtain ⟨st', hst', h⟩ := bind_eq_ok h
  rw [hst, ok.injEq] at hst'; subst hst'
  obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
  have hsl : ∀ n, n < rp.answers.val → n < (rows.val.slice 0 rp.answers.val).length := by
    intro n hn; rw [List.slice_length]; simp [Slice.length] at hcnt ⊢; have := optN_le rp; omega
  have hal : ∀ n, n < rp.answers.val → n < L.an.length := by intro n hn; rw [hA]; exact hn
  have hrow : ∀ n (hn : n < rp.answers.val), ∃ hr : n < rows.val.length,
      RowFlat (st.val.take rp.staged.val) (rows.val[n]'hr) (L.an[n]'(hal n hn)) := by
    intro n hn
    have hr : n < rows.val.length := by simp [Slice.length] at hcnt; have := optN_le rp; omega
    refine ⟨hr, ?_⟩
    have := forall₂_getElem fA n (hsl n hn) (hal n hn)
    have e : (rows.val.slice 0 rp.answers.val)[n]'(hsl n hn) = rows.val[n]'hr := by simp [List.slice]
    rwa [e] at this
  suffices H : ∀ k (n : Usize) b, rp.answers.val - n.val ≤ k →
      responder.resolve.Server.followed_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp at_ st n = ok b →
      (b = true ↔ ∃ j, n.val ≤ j ∧ ∃ hj : j < rp.answers.val, (L.an[j]'(hal j hj)).type.val = Dns.RRType.cname ∧
        Dns.Name.Equiv (L.an[j]'(hal j hj)).name m) by
    rw [H _ 0#usize b le_rfl h, ← ha]
    constructor
    · rintro ⟨j, -, hj, ⟨ht, he⟩⟩; exact ⟨_, List.getElem_mem _, ht, he⟩
    · rintro ⟨x, hx, ht, he⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact ⟨j, by simp, by rw [← hA]; exact hj, ⟨ht, he⟩⟩
  intro k
  induction k with
  | zero =>
    intro n b hn h
    rw [responder.resolve.Server.followed_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte, ok.injEq] at h
    subst h
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj1 hj2; omega
  | succ k ih =>
    intro n b hn h
    rw [responder.resolve.Server.followed_loop] at h
    split at h
    swap
    · rename_i hlt
      have : rp.answers.val ≤ n.val := by simpa using hlt
      rw [ok.injEq] at h; subst h
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj1 hj2; omega
    rename_i hlt
    have hnl : n.val < rp.answers.val := by simpa using hlt
    obtain ⟨hr, hrf⟩ := hrow n.val hnl
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok h
    change responder.write.Server.row MI s n = ok r0 at hr0
    have hrs : responder.write.Server.row MI s n = ok (rows.val[n.val]'hr) := row_spec MI s rows hrows n hr
    rw [hrs, ok.injEq] at hr0; subst hr0
    have _hs1 := hrf; have hk41 := _hs1.not_opt; have htype := _hs1.type_eq; have hnat := _hs1.name_at
    have hxv := _hs1.name_valid
    have hstep : ∀ n1 : Usize, n1.val = n.val + 1 →
        (∀ j, n.val ≤ j → ∀ hj : j < rp.answers.val, j = n.val →
          ¬ ((L.an[j]'(hal j hj)).type.val = Dns.RRType.cname ∧ Dns.Name.Equiv (L.an[j]'(hal j hj)).name m)) →
        responder.resolve.Server.followed_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
          s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
          s.scratch rp at_ st n1 = ok b →
        (b = true ↔ ∃ j, n.val ≤ j ∧ ∃ hj : j < rp.answers.val, (L.an[j]'(hal j hj)).type.val = Dns.RRType.cname ∧
          Dns.Name.Equiv (L.an[j]'(hal j hj)).name m) := by
      intro n1 hn1 hnot h'
      rw [ih n1 b (by omega) h']
      constructor
      · rintro ⟨j, hj1, hj, hjc⟩; exact ⟨j, by omega, hj, hjc⟩
      · rintro ⟨j, hj1, hj, hjc⟩
        by_cases hje : j = n.val
        · exact absurd hjc (hnot j hj1 hj hje)
        · exact ⟨j, by omega, hj, hjc⟩
    split at h
    · rename_i hck
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      obtain ⟨rest1, hrest1⟩ := drop_of_at hnat
      obtain ⟨c', hc', hcv⟩ := DnsEngineNames.zones_same_name_rfc st st _ at_ _ m _ _ hxv hmv hrest1 hrest
      rw [hc', ok.injEq] at hc; subst hc
      split at h
      · rename_i hct
        rw [ok.injEq] at h; subst h
        refine ⟨fun _ => ⟨n.val, le_rfl, hnl, ⟨?_, hcv.mp hct⟩⟩, fun _ => rfl⟩
        rw [htype, hck, CNAME_val]; rfl
      · rename_i hcf
        obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        exact hstep n1 (add_one_val hn1) (fun j _ hj hje ⟨_, he⟩ => by
          subst hje; exact hcf (hcv.mpr he)) h
    · rename_i hck
      obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
      exact hstep n1 (add_one_val hn1) (fun j _ hj hje ⟨ht, _⟩ => by
        subst hje; apply hck; rw [htype] at ht
        have : (rows.val[n.val]'hr).kind.val = responder.store.CNAME.val := by rw [CNAME_val]; exact ht
        scalar_tac) h

end DnsResponderLookupExact

#print axioms DnsResponderLookupExact.zoneWildcardRules_of_parts
#print axioms DnsResponderLookupExact.contains_row_unique
#print axioms DnsResponderLookupExact.mem_zones
#print axioms DnsResponderLookupExact.mem_zoneRRs
#print axioms DnsResponderLookupExact.name_exists_spec
#print axioms DnsResponderLookupExact.best_zone_full
#print axioms DnsResponderLookupExact.node_ainv
#print axioms DnsResponderLookupExact.same_data_true
#print axioms DnsResponderLookupExact.same_as_row_true
#print axioms DnsResponderLookupExact.add_once_ainv
#print axioms DnsResponderLookupExact.dname_ainv
#print axioms DnsResponderLookupExact.followed_spec
