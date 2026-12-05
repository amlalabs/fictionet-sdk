import DnsEngine.Effect.Responder.Resolve.RrsetInReply
import DnsEngine.Effect.Responder.Resolve.AddressesOf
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
  `addresses_of_walk_sep`: `addresses_of` keeps it. -/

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
  fun hs => by obtain ⟨hn, hc, ht, -⟩ := hs; exact h ⟨hn, hc, ht⟩

theorem fin_eq_of_val {n : Nat} {a b : Fin n} (h : a.val = b.val) : a = b := Fin.ext h

/-- The walk of `rrset_in_reply` from answer row `n`: false means no answer
RR from row `n` on has the zone row's owner, class and type. -/
theorem rrset_in_reply_walk_false (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : DnsResponderStore.RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (st : Slice U8) (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    ∀ (n : Usize) b, DnsEffect.Responder.Resolve.RrsetInReply.Walk MI s rp row st n b → b = false →
      ∀ j (hj : n.val ≤ j) (hja : j < L.an.length), ¬ SameOwnerClassType (L.an[j]'hja) y := by
  obtain ⟨st', rows, _hba⟩ := hb
  have hst' := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hcnt := _hba.sections_fit; have fA := _hba.answers_flat
  rw [hst, ok.injEq] at hst'; subst hst'
  -- the answer RR at row `n`
  have hflat : ∀ (n : Usize) (r : fictionet_proto_dns.dns_message.Record), n.val < rp.answers.val →
      responder.write.Server.row MI s n = ok r → ∀ (hna : n.val < L.an.length),
      RowFlat (st.val.take rp.staged.val) r (L.an[n.val]'hna) := by
    intro n r hnv read hna
    have hnr : n.val < rows.length := by omega
    rw [row_spec MI s rows hrows n hnr, ok.injEq] at read; subst read
    have hsl : (rows.val.slice 0 rp.answers.val).length = rp.answers.val := by
      simp [List.slice, Slice.length] at hcnt ⊢; omega
    have := forall₂_getElem fA n.val (by rw [hsl]; exact hnv) hna
    simpa [List.slice] using this
  intro n b w
  induction w with
  | done past =>
    intro _ j hj hja
    have := hja; rw [hA] at this
    omega
  | @otherType n n1 r b lt read differs step rest ih =>
    intro hbf j hj hja
    by_cases hjn : j = n.val
    · subst hjn
      intro hs
      have hc' := hs.2.1
      have ht' := hs.2.2
      obtain ⟨-, hty, hcl, -⟩ := hflat n r lt read hja
      obtain ⟨hyt, hyc, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
      apply differs
      constructor
      · apply UScalar.eq_of_val_eq
        rw [← hty, ht', hyt, DnsResponderStore.fin16_val]
      · apply UScalar.eq_of_val_eq
        rw [← hcl, hc', hyc, DnsResponderStore.fin16_val]
    · exact ih hbf j (by omega) hja
  | @otherOwner n n1 r o b lt read kind class_ octets owner step rest ih =>
    intro hbf j hj hja
    by_cases hjn : j = n.val
    · subst hjn
      intro hs
      obtain ⟨oc, hoc, hov⟩ := DnsResponderStore.octets_ok MI hlaw s
      rw [hoc, ok.injEq] at octets; subst octets
      have _hs2 := hflat n r lt read hja; have hat := _hs2.name_at; have hv := _hs2.name_valid
      obtain ⟨rest', hrest⟩ := drop_of_at hat
      obtain ⟨c, hc, hcv⟩ := DnsEngineNames.zones_same_name_rfc st oc _ _ _ y.name _ _ hv hrow.owner.1
        hrest (DnsResponderStore.drop_of_nameAt oc hov hrow.owner)
      rw [hc, ok.injEq] at owner; subst owner
      exact Bool.false_ne_true (hcv.mpr hs.1)
    · exact ih hbf j (by omega) hja
  | found lt read kind class_ octets owner => intro hbf; cases hbf

/-- `rrset_in_reply` false for zone row `row` (RR `y`): no answer RR is of
`y`'s RRSet. -/
theorem rrset_in_reply_false (MI : responder.Memory M Z R B O S X)
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s)
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) (row : responder.RecordRow) {y : Dns.RR}
    (hrow : DnsResponderStore.RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (h : responder.resolve.Server.rrset_in_reply MI s rp row = ok false) :
    ∀ x ∈ L.an, ¬ Dns.SameRRSet x y := by
  intro x hx
  obtain ⟨j, hja, rfl⟩ := List.getElem_of_mem hx
  cases (DnsEffect.Responder.Resolve.rrset_in_reply_effect MI s rp row false).mp h with
  | mk view walk =>
    exact not_sameRRSet
      (rrset_in_reply_walk_false MI hlaw hg hb row hrow _ view _ _ walk rfl j (Nat.zero_le _) hja)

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

/-- `addresses_of`'s walk, adding into a section after the answer, keeps
`RepSep`: each row it adds passed `rrset_in_reply`. -/
theorem addresses_of_walk_sep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : 1 ≤ rank part) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      Inv MI config held ph s rp → rank ph ≤ rank part → RepSep MI s rp →
      DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part s rp i r s' rp' →
      r = .Ok () → RepSep MI s' rp' := by
  intro ph s rp i r s' rp' hI hph hS w
  revert hI hph hS
  induction w generalizing ph with
  | done past => intro hI hph hS _; exact hS
  | pass at_ step rest ih => intro hI hph hS; exact ih ph hI hph hS
  | present at_ rrset record inReply step rest ih => intro hI hph hS; exact ih ph hI hph hS
  | @added s s1 s' rp rp1 rp' i i1 d row res at_ rrset record add step rest ih =>
    intro hI hph hS
    cases at_ with
    | wanted hi hrow hcond octets view owner =>
      have _hadd := add_inv MI hlaw hI part hph i .Own [] hi (fun a l h => by cases h)
        (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) add
      have hadd := _hadd.on_ok
      obtain ⟨I1, -⟩ := hadd _ rfl
      -- the reply after the add
      obtain ⟨L, hR309⟩ := hI.rows; have hb := hR309.built; have ho := hR309.isOpen
      have hS1 : RepSep MI s1 rp1 := by
        intro L' hb'
        have hAB7 := add_built MI hlaw hI.good rp L part i .Own [] hi hb (open_mono ho hph)
          (fun a l h => by cases h) add
        have hadd' := hAB7.on_ok
        obtain ⟨hil, y, hAA8⟩ := hadd' _ rfl; have hy := hAA8.rr
        have hbL : Built MI s1 rp1 (L.add part { y with «name» := ownerName .Own y.name [] }) := hAA8.built
        rw [← DnsResponderLookupNegative.built_unique hbL hb']
        obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hI.good.sizes.records i hi
        rw [hrec, ok.injEq] at hrow
        subst hrow
        obtain ⟨y', hy'⟩ := hI.good.rows _ (List.getElem_mem hil')
        have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
        subst hyy
        exact anSep_add hpart (hS L hb) (rrset_in_reply_false MI hlaw hI.good hb _ hy' rrset)
      exact ih part I1 le_rfl hS1
  | full at_ rrset record add => intro hI hph hS h; cases h

end DnsResponderLookupRRSets

#print axioms DnsResponderLookupRRSets.rrset_in_reply_false
#print axioms DnsResponderLookupRRSets.addresses_of_walk_sep
