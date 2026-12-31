import DnsEngine.Effect.Responder.Resolve.RrsetAmong
import DnsEngine.Effect.Responder.Resolve.AddressesOf
import DnsEngine.Lemmas.Responder.Lookup.Send
import DnsEngine.Lemmas.Responder.Lookup.Negative.Walk

/-! # The reply's RRSets: what the additional section's guards refuse

`Server::addresses_of` adds a held address row only when
`rrset_among` finds no answer row of its RRSet (RFC 2181 5.5: "A Resource
Record Set should only be included once in any DNS reply"). This file states
that guard against the reply's RRs (`Built`):

* `rrset_among_rfc`: `rrset_among` tells whether an RR of a run of the
  reply's rows has a zone row's owner (case-insensitively), class and type.
* `not_answered`: when it answers false for the answer section, none there is
  of the row's RRSet (`Dns.SameRRSet`).
* `AnSep`: no glue or other address RR is of an answer RR's RRSet;
  `addresses_of_walk_sep`: `addresses_of` keeps it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderFinish DnsResponderLookupFrame DnsResponderLookupBuilt

namespace DnsResponderLookupRRSets


variable {M Z R B O S X : Type}

/-- The RRs `x` and `y` have the same owner, class and type. -/
def SameOwnerClassType (x y : Dns.RR) : Prop :=
  Dns.Name.Equiv x.name y.name ∧ x.rclass = y.rclass ∧ x.type = y.type

/-- `rrset_among` tells whether one of the reply's rows from `first` up to `stop`, which stand for the RRs `X`, has the owner,
class and type of the zone row `row`, which holds the RR `y`. -/
theorem rrset_among_rfc {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {s : responder.Server M Z R B O S X} {st : Slice U8} {rows : Slice fictionet_proto_dns.dns_message.Record}
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (sections : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    {k : Nat} {first stop : Usize} (fit : stop.val ≤ rows.length) {xs : List Dns.RR}
    (flat : List.Forall₂ (RowFlat (st.val.take k)) (rows.val.slice first.val stop.val) xs) {row : responder.RecordRow} {y : Dns.RR}
    (held : DnsResponderStore.RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) {b : Bool}
    (run : responder.resolve.Server.rrset_among MI s first stop row = ok b) : b = true ↔ ∃ x ∈ xs, SameOwnerClassType x y := by
  obtain ⟨o, octets, octetsAre⟩ := DnsResponderStore.octets_ok MI hlaw s
  obtain ⟨type, cls, -⟩ := DnsResponderStore.rrOf_fields held.rr
  cases (DnsEffect.Responder.Resolve.rrset_among_effect ..).mp run with
  | mk view' walk =>
  obtain rfl := DnsEffect.Lib.ok_inj (view.symm.trans view')
  clear run
  -- the walk's next row is the first of the RRs that are left
  have next {n : Usize} {r : fictionet_proto_dns.dns_message.Record} {xs : List Dns.RR} (lt : n.val < stop.val)
      (read : responder.write.Server.row MI s n = ok r) (flat : List.Forall₂ (RowFlat (st.val.take k)) (rows.val.slice n.val stop.val) xs) :
      ∃ x rest, xs = x :: rest ∧ RowFlat (st.val.take k) r x ∧
        List.Forall₂ (RowFlat (st.val.take k)) (rows.val.slice (n.val + 1) stop.val) rest := by
    rw [slice_cons_at _ _ _ lt fit] at flat
    obtain _ | ⟨here, rest⟩ := flat
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans (row_spec MI s rows sections n (by omega)))
    exact ⟨_, _, rfl, here, rest⟩
  have owners {r : fictionet_proto_dns.dns_message.Record} {x : Dns.RR} {o' : Slice U8} {b : Bool} (here : RowFlat (st.val.take k) r x)
      (octets' : responder.store.Server.octets MI s = ok o') (owner : zones.same_name st r.name.wire.start o' row.owner = ok b) :
      b = true ↔ Dns.Name.Equiv x.name y.name := by
    obtain rfl := DnsEffect.Lib.ok_inj (octets.symm.trans octets')
    obtain ⟨_, drop⟩ := drop_of_at here.name_at
    obtain ⟨_, run, same⟩ := DnsEngineNames.zones_same_name_rfc st o _ _ x.name y.name _ _ here.name_valid held.owner.1
      drop (DnsResponderStore.drop_of_nameAt o octetsAre held.owner)
    exact DnsEffect.Lib.ok_inj (run.symm.trans owner) ▸ same
  induction walk generalizing xs with
  | done past =>
    rw [List.slice, Nat.sub_eq_zero_of_le past, List.take_zero] at flat
    cases flat
    simp
  | otherType lt read differs step _ ih =>
    obtain ⟨x, rest, rfl, here, flat⟩ := next lt read flat
    have other : ¬ SameOwnerClassType x y := fun same => differs
      ⟨UScalar.eq_of_val_eq (by rw [← here.type_eq, same.2.2, type, DnsResponderStore.fin16_val]),
        UScalar.eq_of_val_eq (by rw [← here.class_eq, same.2.1, cls, DnsResponderStore.fin16_val])⟩
    simp [ih (step ▸ flat), other]
  | otherOwner lt read _ _ octets' owner step _ ih =>
    obtain ⟨x, rest, rfl, here, flat⟩ := next lt read flat
    have other : ¬ SameOwnerClassType x y := fun same => nomatch (owners here octets' owner).mpr same.1
    simp [ih (step ▸ flat), other]
  | found lt read kind class_ octets' owner =>
    obtain ⟨x, rest, rfl, here, -⟩ := next lt read flat
    exact iff_of_true rfl ⟨x, List.mem_cons_self, (owners here octets' owner).mp rfl,
      Fin.ext (by rw [here.class_eq, class_, cls, DnsResponderStore.fin16_val]),
      Fin.ext (by rw [here.type_eq, kind, type, DnsResponderStore.fin16_val])⟩

/-- `rrset_among` for the answer section. -/
theorem answered_rfc {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (built : Built MI s rp L) {row : responder.RecordRow} {y : Dns.RR}
    (held : DnsResponderStore.RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) {b : Bool}
    (run : responder.resolve.Server.rrset_among MI s 0#usize rp.answers row = ok b) :
    b = true ↔ ∃ x ∈ L.an, SameOwnerClassType x y := by
  obtain ⟨_, _, at_⟩ := built
  exact rrset_among_rfc hlaw at_.stage_ref at_.sections_ref (by have := at_.sections_fit; omega) at_.answers_flat held run

/-- When `rrset_among` finds none in the answer section, no RR there is of the RRSet of `y`. -/
theorem not_answered {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (built : Built MI s rp L) {row : responder.RecordRow} {y : Dns.RR}
    (held : DnsResponderStore.RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y)
    (run : responder.resolve.Server.rrset_among MI s 0#usize rp.answers row = ok false) : ∀ x ∈ L.an, ¬ Dns.SameRRSet x y :=
  fun x mem same => nomatch (answered_rfc hlaw built held run).mpr ⟨x, mem, same.1, same.2.1, same.2.2.1⟩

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
`RepSep`: `rrset_among` found each row it adds in no answer. -/
theorem addresses_of_walk_sep (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (t : Usize) {first stop : Usize} (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : 1 ≤ rank part) :
    ∀ ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      Inv MI config held ph s rp → rank ph ≤ rank part → RepSep MI s rp →
      DnsEffect.Responder.Resolve.AddressesOf.Walk MI t six cls part first stop s rp i r s' rp' →
      r = .Ok () → RepSep MI s' rp' := by
  intro ph s rp i r s' rp' hI hph hS w
  revert hI hph hS
  induction w generalizing ph with
  | done past => intro hI hph hS _; exact hS
  | pass at_ step rest ih => intro hI hph hS; exact ih ph hI hph hS
  | present at_ answered there inReply step rest ih => intro hI hph hS; exact ih ph hI hph hS
  | @added s s1 s' rp rp1 rp' i i1 d row res at_ answered there add step rest ih =>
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
        exact anSep_add hpart (hS L hb) (not_answered hlaw hb hy' answered)
      exact ih part I1 le_rfl hS1
  | full at_ answered there add => intro hI hph hS h; cases h

end DnsResponderLookupRRSets

