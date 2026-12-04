import DnsEngine.Lemmas.Responder.Lookup.Send
import DnsEngine.Lemmas.Responder.Lookup.Negative.Walk

/-! # The reply's RRSets: what the additional section's guards refuse

`Server::addresses_of` adds a held address row only when
`rrset_in_reply` finds no answer row of its RRSet (RFC 2181 5.5: "A Resource
Record Set should only be included once in any DNS reply"). This file states
that guard against the reply's RRs (`Built`):

* `rrset_in_reply_false`: when `rrset_in_reply` answers false for a zone
  row, no RR of the answer section has the row's owner (case-insensitively),
  class and type, so none is of the row's RRSet (`Dns.SameRRSet`).
* `AnSep`: no glue or other address RR is of an answer RR's RRSet;
  `addresses_of_loop_sep`: `addresses_of` keeps it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderLookupFrame DnsResponderLookupBuilt

namespace DnsResponderLookupRRSets

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

theorem forall₂_getElem {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ →
      ∀ j (h₁ : j < l₁.length) (h₂ : j < l₂.length), Rel (l₁[j]'h₁) (l₂[j]'h₂)
  | _, _, .nil, j, h₁, _ => absurd h₁ (by simp)
  | _, _, .cons h t, 0, _, _ => h
  | _, _, .cons h t, j + 1, h₁, h₂ => forall₂_getElem t j (by simpa using h₁) (by simpa using h₂)

/-- The answer RR `x` and the zone RR `y` have the same owner, class and type. -/
def SameOwnerClassType (x y : Dns.RR) : Prop :=
  Dns.Name.Equiv x.name y.name ∧ x.rclass = y.rclass ∧ x.type = y.type

theorem not_sameRRSet {x y : Dns.RR} (h : ¬ SameOwnerClassType x y) : ¬ Dns.SameRRSet x y :=
  fun ⟨hn, hc, ht, ⟨_, _⟩⟩ => h ⟨hn, hc, ht⟩

theorem fin_eq_of_val {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b := Fin.ext h

/-- The loop of `rrset_in_reply` from answer row `n`: false means no answer
RR from row `n` on has the zone row's owner, class and type. -/
theorem rrset_in_reply_loop_false (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : DnsResponderStore.RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    ∀ k (n : Usize), rp.answers.val - n.val ≤ k →
      responder.resolve.Server.rrset_in_reply_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
        s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
        s.arenas.sections s.scratch rp row st n = ok false →
      ∀ j (hj : n.val ≤ j) (hja : j < L.an.length), ¬ SameOwnerClassType (L.an[j]'hja) y := by
  obtain ⟨st', rows, _hba⟩ := hb
  have hst' := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hcnt := _hba.sections_fit; have fA := _hba.answers_flat
  rw [hst, ok.injEq] at hst'; subst hst'
  intro k
  induction k with
  | zero =>
    intro n hn h j hj hja
    have := hja; rw [hA] at this
    omega
  | succ k ih =>
    intro n hn h j hj hja
    rw [responder.resolve.Server.rrset_in_reply_loop] at h
    split at h
    · rename_i hlt
      have hnv : n.val < rp.answers.val := by simpa using hlt
      have hnr : n.val < rows.length := by omega
      have hrs := row_spec MI s rows hrows n hnr
      obtain ⟨r, hr, h⟩ := bind_eq_ok h
      have hr' : responder.write.Server.row MI s n = ok r := hr
      rw [hrs, ok.injEq] at hr'
      subst hr'
      -- the answer RR at row `n`
      have hsl : (rows.val.slice 0 rp.answers.val).length = rp.answers.val := by
        simp [List.slice, Slice.length] at hcnt ⊢; omega
      have hflat : ∀ (hna : n.val < L.an.length),
          RowFlat (st.val.take rp.staged.val) (rows.val[n.val]'(by simpa [Slice.length] using hnr))
            (L.an[n.val]'hna) := by
        intro hna
        have := forall₂_getElem fA n.val (by rw [hsl]; exact hnv) hna
        simpa [List.slice] using this
      have hnext : ∀ n1 : Usize, n1.val = n.val + 1 →
          responder.resolve.Server.rrset_in_reply_loop MI s.zones_len s.records_len s.blocked_len
            s.octets_len s.config s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets
            s.arenas.stage s.arenas.sections s.scratch rp row st n1 = ok false →
          ∀ j (hj : n.val + 1 ≤ j) (hja : j < L.an.length), ¬ SameOwnerClassType (L.an[j]'hja) y := by
        intro n1 hn1 h1 j hj hja
        exact ih n1 (by omega) h1 j (by omega) hja
      have here : ∀ (hna : n.val < L.an.length),
          (rows.val[n.val]'(by simpa [Slice.length] using hnr)).kind = row.kind →
          (rows.val[n.val]'(by simpa [Slice.length] using hnr)).«class» = row.«class» →
          ¬ Dns.Name.Equiv (L.an[n.val]'hna).name y.name → ¬ SameOwnerClassType (L.an[n.val]'hna) y := by
        intro hna _ _ hne hs; exact hne hs.1
      have other : ∀ (hna : n.val < L.an.length),
          ¬ ((rows.val[n.val]'(by simpa [Slice.length] using hnr)).kind = row.kind ∧
            (rows.val[n.val]'(by simpa [Slice.length] using hnr)).«class» = row.«class») →
          ¬ SameOwnerClassType (L.an[n.val]'hna) y := by
        intro hna hkc hs
        have hc' := hs.2.1
        have ht' := hs.2.2
        obtain ⟨-, hty, hcl, -⟩ := hflat hna
        obtain ⟨hyt, hyc, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
        apply hkc
        constructor
        · apply UScalar.eq_of_val_eq
          rw [← hty, ht', hyt, DnsResponderStore.fin16_val]
        · apply UScalar.eq_of_val_eq
          rw [← hcl, hc', hyc, DnsResponderStore.fin16_val]
      split at h
      · rename_i hkc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hkc
        obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
        obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        have ho1' : responder.store.Server.octets MI s = ok o1 := ho1
        rw [hoc, ok.injEq] at ho1'; subst ho1'
        obtain ⟨b, hb', h⟩ := bind_eq_ok h
        split at h
        · simp at h
        · rename_i hbf
          obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have hn1v := add_one_val hn1
          by_cases hjn : j = n.val
          · subst hjn
            refine here hja hkc.1 hkc.2 (fun hne => hbf ?_)
            have _hs2 := hflat hja; have hat := _hs2.name_at; have hv := _hs2.name_valid
            obtain ⟨rest, hrest⟩ := drop_of_at hat
            obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ _ y.name _ _ hv hrow.owner.1
              hrest (DnsResponderStore.drop_of_nameAt oc hov hrow.owner)
            rw [hc, ok.injEq] at hb'; subst hb'
            exact hcv.mpr hne
          · exact hnext n1 hn1v h j (by omega) hja
      · rename_i hkc
        obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have hn1v := add_one_val hn1
        by_cases hjn : j = n.val
        · subst hjn
          exact other hja (fun ⟨a, b⟩ => hkc (by simp [a, b]))
        · exact hnext n1 hn1v h j (by omega) hja
    · rename_i hlt
      have : rp.answers.val ≤ n.val := by scalar_tac
      have := hja; rw [hA] at this
      omega

/-- `rrset_in_reply` false for zone row `row` (RR `y`): no answer RR is of
`y`'s RRSet. -/
theorem rrset_in_reply_false (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : DnsResponderStore.RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.rrset_in_reply MI s rp row = ok false) :
    ∀ x ∈ L.an, ¬ Dns.SameRRSet x y := by
  unfold responder.resolve.Server.rrset_in_reply at h
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  intro x hx
  obtain ⟨j, hja, rfl⟩ := List.getElem_of_mem hx
  exact not_sameRRSet
    (rrset_in_reply_loop_false MI hlaw hg hb row hrow st hst _ 0#usize le_rfl h j (Nat.zero_le _) hja)

/-- No glue or other address RR of the reply is of an answer RR's RRSet. -/
def AnSep (L : Secs) : Prop := ∀ r ∈ L.gl ++ L.ex, ∀ x ∈ L.an, ¬ Dns.SameRRSet x r

/-- `AnSep` of whatever RRs the rows of `rp` stand for. -/
def RepSep (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop := ∀ L, Built MI s rp L → AnSep L

theorem anSep_add {L : Secs} {part : responder.resolve.Part} (hpart : 1 ≤ rank part) {y : Dns.RR}
    (h : AnSep L) (hy : ∀ x ∈ L.an, ¬ Dns.SameRRSet x y) : AnSep (L.add part y) := by
  intro r hr x hx
  rw [DnsResponderLookupNegative.add_an L part hpart y] at hx
  have key : r ∈ L.gl ++ L.ex ∨ r = y := by
    cases part <;> simp [Secs.add] at hr ⊢ <;> tauto
  rcases key with hr | rfl
  · exact h r hr x hx
  · exact hy x hx

/-- `addresses_of`'s loop, adding into a section after the answer, keeps
`RepSep`: each row it adds passed `rrset_in_reply`. -/
theorem addresses_of_loop_sep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : 1 ≤ rank part) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank part →
      RepSep MI s rp →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      r = .Ok () → RepSep MI s' rp' := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph hS h
    rw [responder.resolve.Server.addresses_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun _ => hS
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph hS h
    rw [responder.resolve.Server.addresses_of_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      split at h
      · rename_i hcond
        obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
          obtain ⟨b2, -, h⟩ := bind_eq_ok h
          split at h
          · rename_i hnb
            have hb1f : b1 = false := by revert hnb; cases b1 <;> simp
            have hb1' : responder.resolve.Server.rrset_in_reply MI s rp row = ok false := by
              rw [← hb1f]; exact hb1
            obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            have _hadd := add_inv MI hlaw hI part hph i .Own [] hi (fun a l h => by cases h)
              (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) h1
            have hm1 := _hadd.moves; have e1 := _hadd.rcode; have e2 := _hadd.aa; have e3 := _hadd.blocked
            have hadd := _hadd.on_ok
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              -- the reply after the add
              obtain ⟨L, hb, -, ho⟩ := hI.rows
              have hS1 : RepSep MI s1 rp1 := by
                intro L' hb'
                obtain ⟨-, -, -, hadd'⟩ := add_built MI hlaw hI.good rp L part i .Own [] hi hb (open_mono ho hph)
                  (fun a l h => by cases h) h1
                obtain ⟨hil, y, hy, _hr1⟩ := hadd' _ (branch_cont hcf); obtain ⟨hbL, -, -⟩ := _hr1
                rw [← DnsResponderLookupNegative.built_unique hbL hb']
                obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hI.good.sizes.records i hi
                rw [hrec, ok.injEq] at hrow
                subst hrow
                obtain ⟨y', hy'⟩ := hI.good.rows _ (List.getElem_mem hil')
                have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
                subst hyy
                exact anSep_add hpart (hS L hb) (rrset_in_reply_false MI hlaw hI.good hb _ hy' hb1')
              exact ih part s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl hS1 h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              obtain ⟨e, rfl⟩ := from_residual_err hr2
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact fun h => by cases h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            exact ih ph s rp i1 r s' rp' (by omega) hI hph hS h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph hS h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph hS h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun _ => hS

end DnsResponderLookupRRSets

#print axioms DnsResponderLookupRRSets.rrset_in_reply_false
#print axioms DnsResponderLookupRRSets.addresses_of_loop_sep
