import DnsEngine.Lemmas.Responder.Lookup.RRSets
import DnsEngine.Lemmas.Responder.Lookup.Referral
import DnsEngine.Lemmas.Responder.Lookup.Absent

/-! # The sections of a complete answer, at its last name

`Server::follow` adds to the authority and additional sections only at the
name that completes the answer, from a reply with nothing past the answer
section: `negative` puts the zone's SOA in the authority section (RFC 2308
2.1, 2.2); `additional` the addresses of the answer's targets (RFC 1034
4.3.2 step 6, RFC 3596 3); `referral` the cut's NS RRs and the addresses of
their targets (RFC 1034 4.3.2 step 3b, RFC 9471 3.1). Every other branch
leaves the answer section alone.

* `Shape`: what the sections hold in each of those cases.
* `Fin`: every `Secs` the reply's rows stand for has a `Shape`, and with an
  authority RR the answer section the last name started from.
* `one_name_fin`: the name that completes the answer ends in a `Fin` reply. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupRRSets (AnSep anSep_add rrset_in_reply_false)
open DnsResponderLookupReferral (RefAddr)

namespace DnsResponderLookupTail

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- The sections of a complete answer: nothing in the authority section or
the glue, and the other addresses, of no answer RR's RRSet, only with an
answer; or nothing past the authority section, which holds SOA RRs; or a
referral: NS RRs of one owner `on`, glue and other addresses of their
targets (`RefAddr`), of no answer RR's RRSet. -/
def Shape (L : Secs) : Prop :=
  (L.ns = [] ∧ L.gl = [] ∧ AnSep L ∧ (L.ex ≠ [] → L.an ≠ [])) ∨
  (L.gl = [] ∧ L.ex = [] ∧ ∀ x ∈ L.ns, x.type.val = Dns.RRType.soa) ∨
  (∃ on : Dns.Name, (∀ x ∈ L.ns, x.type.val = Dns.RRType.ns ∧ Dns.Name.Equiv x.name on) ∧
    (∀ y ∈ L.gl, RefAddr .Glue L.ns y) ∧ (∀ y ∈ L.ex, RefAddr .NotGlue L.ns y) ∧ AnSep L)

/-- The rows of `rp` stand only for RRs with answer section `A`. -/
def AnIs (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (A : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → L.an = A

theorem AnIs.head {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {A : List Dns.RR} (h : AnIs MI s rp A) (c : U16) (a b : Bool) :
    AnIs MI s { rp with rcode := c, aa := a, blocked := b } A := fun L hb => h L hb

/-- The glue and other addresses are RRs of `H`, and so are the authority
RRs unless there is at most one. -/
def Tl (H : List Dns.RR) (L : Secs) : Prop :=
  (∀ x ∈ L.gl ++ L.ex, x ∈ H) ∧ (L.ns.length ≤ 1 ∨ ∀ x ∈ L.ns, x ∈ H)

/-- Whatever RRs the rows of `rp` stand for have a `Shape`, and, with an
authority RR, the answer section `A` of the reply the last name started
from; past the answer section they are RRs of `H` (`Tl`). -/
def Fin (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (A H : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → Shape L ∧ (L.ns ≠ [] → L.an = A) ∧ Tl H L

theorem fin_done {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {A H : List Dns.RR} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : Fin MI s rp A H) : r = .Ok .Done → Fin MI s rp A H := fun _ => h

theorem fin_res {Q : Prop} {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
      (core.convert.FromSame responder.resolve.Full) r = ok r1) : r1 = .Ok .Done → Q := by
  obtain ⟨e, rfl⟩ := from_residual_err h
  exact fun h => by cases h

/-- A reply with nothing past the answer section. -/
theorem fin_answer {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {A : List Dns.RR} (hI : Inv MI config held .Answer s rp) : Fin MI s rp A held := by
  obtain ⟨-, -, L, hb, -, ho⟩ := hI
  intro L' hb'
  rw [← DnsResponderLookupNegative.built_unique hb hb']
  obtain ⟨hn, hg, he⟩ := ho
  exact ⟨Or.inl ⟨hn, hg, fun x hx => by simp [hg, he] at hx, fun h => absurd he h⟩, fun h => absurd hn h,
    fun x hx => by simp [hg, he] at hx, Or.inl (by simp [hn])⟩

/-! ## `negative` -/

/-- `negative` from a reply with nothing past the answer section: the
authority section holds the zone's SOA RR only. -/
theorem negative_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    True ∧ (r = .Ok () → Fin MI s' rp' A held ∧ True) := by
  refine ⟨trivial, fun hr => ⟨?_, trivial⟩⟩
  obtain ⟨hg, hd, L, hb, hf, ho⟩ := hI
  have hAL := hA L hb
  obtain ⟨hn0, hg0, he0⟩ := ho
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, hrs, hrz, hrk, -, -⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hsoa : ((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val < s.records_len.val := by
    have := (List.getElem?_eq_some_iff.mp hrs).1
    rw [DnsResponderStore.recordRows_length MI (hg.toW MI none)] at this; exact this
  unfold responder.resolve.Server.negative at h
  obtain ⟨zr, hzr', h⟩ := bind_eq_ok h
  rw [hzr, ok.injEq] at hzr'; subst hzr'
  obtain ⟨row, hrow, h⟩ := bind_eq_ok h
  obtain ⟨oc, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨mn, -, h⟩ := bind_eq_ok h
  obtain ⟨cl, -, h⟩ := bind_eq_ok h
  obtain ⟨ttl, httl, h⟩ := bind_eq_ok h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  have hb' : Built MI s { rp with rcode := rcode } L := hb
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
    ⟨hg0, he0⟩ (fun a l h => by cases h) h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have hr1 := branch_cont hcf
    obtain ⟨hil, y, hy, hb1, -, -⟩ := hadd _ hr1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, s2⟩, hp, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hi2v := DnsResponderStore.add_val hi2
    have hnv := DnsResponderStore.sub_val hn
    have h1v : (1#usize : Usize).val = 1 := rfl
    have hbN : Built MI s1 rp1 { L with ns := L.ns ++ [{ y with «name» := y.name }] } := by
      have := hb1; simp only [Secs.add] at this; exact this
    have hb2 := built_ttl MI hlaw hbN hg0 he0 n (by omega) ttl hr2 hp
    have hty : y.type.val = Dns.RRType.soa := by
      obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hy
      have : (recordRows MI s)[((DnsResponderRun.zoneRows MI s)[z.val]'hzl).soa.val]'hil = rs :=
        Option.some.inj ((List.getElem?_eq_getElem hil).symm.trans hrs)
      rw [hty, DnsResponderStore.fin16_val, this]; exact hrk
    intro L' hL'
    rw [← DnsResponderLookupNegative.built_unique hb2 hL']
    refine ⟨Or.inr (Or.inl ⟨hg0, he0, fun x hx => ?_⟩), fun _ => hAL, fun x hx => by simp [hg0, he0] at hx,
      Or.inl (by simp [hn0])⟩
    simp only [hn0, List.nil_append, List.mem_singleton] at hx
    subst hx
    exact hty
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    cases hr

/-! ## The address passes -/

/-- The rows of `rp` stand only for RRs with answer section `A`, authority
section `N`, no address of an answer RR's RRSet (`AnSep`), and, for a pass
adding to the other addresses, glue `G`. -/
def QK (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (part : responder.resolve.Part) (A N G H : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → AnSep L ∧ L.an = A ∧ L.ns = N ∧ (part = .Extra → L.gl = G) ∧ ∀ x ∈ L.gl ++ L.ex, x ∈ H

theorem qk_add {L : Secs} {part : responder.resolve.Part} (hpart : 2 ≤ rank part) {y : Dns.RR}
    {A N G H : List Dns.RR}
    (hq : AnSep L ∧ L.an = A ∧ L.ns = N ∧ (part = .Extra → L.gl = G) ∧ ∀ x ∈ L.gl ++ L.ex, x ∈ H)
    (hy : ∀ x ∈ L.an, ¬ Dns.SameRRSet x y) (hyH : y ∈ H) :
    AnSep (L.add part y) ∧ (L.add part y).an = A ∧ (L.add part y).ns = N ∧
      (part = .Extra → (L.add part y).gl = G) ∧ ∀ x ∈ (L.add part y).gl ++ (L.add part y).ex, x ∈ H := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  refine ⟨anSep_add (by omega) h1 hy, ?_, ?_, ?_, ?_⟩
  · rw [DnsResponderLookupNegative.add_an L part (by omega) y]; exact h2
  · cases part
    all_goals first | exact h3 | (simp [rank] at hpart)
  · intro he; subst he; exact h4 rfl
  · intro x hx
    have hx' : x ∈ L.gl ++ L.ex ∨ x = y := by
      cases part <;> simp [rank, Secs.add] at hpart hx ⊢ <;> tauto
    rcases hx' with hx' | hx'
    · exact h5 x hx'
    · rw [hx']; exact hyH

theorem addresses_of_loop_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : 2 ≤ rank part) (A N G : List Dns.RR) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank part →
      QK MI s rp part A N G held →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      r = .Ok () → QK MI s' rp' part A N G held := by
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
            obtain ⟨hm1, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI part hph i .Own [] hi (fun a l h => by cases h)
              (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              -- the reply after the add
              obtain ⟨L, hb, -, ho⟩ := hI.rows
              have hS1 : QK MI s1 rp1 part A N G held := by
                intro L' hb'
                obtain ⟨-, -, -, hadd'⟩ := add_built MI hlaw hI.good rp L part i .Own [] hi hb (open_mono ho hph)
                  (fun a l h => by cases h) h1
                obtain ⟨hil, y, hy, hbL, -, -⟩ := hadd' _ (branch_cont hcf)
                rw [← DnsResponderLookupNegative.built_unique hbL hb']
                obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hI.good.sizes.records i hi
                rw [hrec, ok.injEq] at hrow
                subst hrow
                obtain ⟨y', hy'⟩ := hI.good.rows _ (List.getElem_mem hil')
                have hyy : y' = y := Option.some.inj (hy'.rr.symm.trans hy)
                subst hyy
                exact qk_add hpart (hS L hb) (rrset_in_reply_false MI hlaw hI.good hb _ hy' hb1')
                  (by rw [← hI.data]; exact held_of_row MI s i.val hil hy)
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


theorem addresses_of_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue))
    (A N G : List Dns.RR) (hq : QK MI s rp (addrPart glue) A N G held) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    r = .Ok () → QK MI s' rp' (addrPart glue) A N G held := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, hpart, h⟩ := bind_eq_ok h
  have hp : part = addrPart glue := by
    unfold addrPart; split at hpart <;> rename_i hg <;> simp only [ok.injEq] at hpart <;> subst hpart <;> simp [hg]
  subst hp
  exact addresses_of_loop_q MI hlaw t six cls _ (by unfold addrPart; split <;> simp [rank]) A N G _ ph s rp
    0#usize r s' rp' le_rfl hI hph hq h

theorem addresses_loop_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (upto : Usize) (pick : responder.resolve.Pick)
    (A N G : List Dns.RR) :
    ∀ m ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      upto.val - n.val ≤ m → Inv MI config held ph s rp → rank ph ≤ rank (pickPart pick) →
      QK MI s rp (pickPart pick) A N G held →
      responder.resolve.Server.addresses_loop MI s rp upto pick n = ok (r, s', rp') →
      r = .Ok () → QK MI s' rp' (pickPart pick) A N G held := by
  intro m
  induction m with
  | zero =>
    intro ph s rp n r s' rp' hn hI hph hq h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    simp only [lt_false (by omega : upto.val ≤ n.val), ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun _ => hq
  | succ m ih =>
    intro ph s rp n r s' rp' hn hI hph hq h
    rw [responder.resolve.Server.addresses_loop.eq_def] at h
    split at h
    · obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨st, -, h⟩ := bind_eq_ok h
      obtain ⟨o, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih ph s rp n1 r s' rp' (by omega) hI hph hq h
      · obtain ⟨b, -, h⟩ := bind_eq_ok h
        obtain ⟨taken, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨glue, hglue, h⟩ := bind_eq_ok h
          have hgp : addrPart glue = pickPart pick := by
            cases pick <;> simp only [ok.injEq] at hglue <;> subst hglue <;> rfl
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hs1, hI1⟩ := addresses_of_inv MI hlaw hI _ _ _ glue (by rw [hgp]; exact hph) h1
          have hq1 := addresses_of_q MI hlaw hI _ _ _ glue (by rw [hgp]; exact hph) A N G
            (by rw [hgp]; exact hq) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
            have := add_one_val hn1
            have I1 := hI1 (branch_cont hcf)
            have Q1 := hq1 (branch_cont hcf)
            rw [hgp] at I1 Q1
            exact ih _ s1 rp1 n1 r s' rp' (by omega) I1 le_rfl Q1 h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fun h => by cases h
        · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
          have := add_one_val hn1
          exact ih ph s rp n1 r s' rp' (by omega) hI hph hq h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun _ => hq

/-- `additional` from a reply with nothing past the answer section: other
addresses only, none of an answer RR's RRSet, and only when there is an
answer (the pass reads the answer's rows). -/
theorem additional_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    True ∧ (r = .Ok () → Fin MI s' rp' A held) := by
  refine ⟨trivial, fun hr => ?_⟩
  have hI0 := hI
  obtain ⟨hg, hd, L, hb, hf, ho⟩ := hI
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hlen : L.an.length = rp.answers.val := by obtain ⟨-, -, -, -, -, hA, -⟩ := hb; exact hA
  unfold responder.resolve.Server.additional at h
  by_cases h0 : rp.answers.val = 0
  · rw [responder.resolve.Server.addresses, responder.resolve.Server.addresses_loop.eq_def] at h
    simp only [lt_false (by scalar_tac : rp.answers.val ≤ (0#usize : Usize).val), ↓reduceIte, ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    exact fin_answer hI0
  · have hq0 : QK MI s rp (pickPart .All) L.an [] [] held := by
      intro L' hb'
      rw [← DnsResponderLookupNegative.built_unique hb hb']
      exact ⟨fun x hx => by simp [hg0, he0] at hx, rfl, hn0, fun _ => hg0, fun x hx => by simp [hg0, he0] at hx⟩
    have hq := addresses_loop_q MI hlaw _ .All L.an [] [] _ .Answer s rp _ r s' rp' le_rfl hI0
      (by simp [rank, pickPart]) hq0 h hr
    intro L' hb'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hq L' hb'
    exact ⟨Or.inl ⟨h3, h4 rfl, h1, fun _ hne => h0 (by rw [← hlen, ← h2, hne]; rfl)⟩, fun hne => absurd h3 hne,
      h5, Or.inl (by simp [h3])⟩

/-! ## `referral` -/

/-- The end of `referral` (the glue, then the other addresses) from a reply
with nothing past the authority section: no address of an answer RR's
RRSet. -/
theorem referral_tail_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (hph : rank ph ≤ rank .Authority) (fr upto : Usize) {r1 s1 rp1}
    (h1 : responder.resolve.Server.addresses MI s rp fr upto .Glue = ok (r1, s1, rp1)) {res}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        responder.resolve.Server.addresses MI s1 rp1 fr upto responder.resolve.Pick.NotGlue
      | core.ops.control_flow.ControlFlow.Break residual =>
        do
        let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame responder.resolve.Full) residual
        ok (r2, s1, rp1)) = ok res) :
    res.1 = .Ok () → ∀ L, Built MI res.2.1 res.2.2 L → AnSep L ∧ ∀ x ∈ L.gl ++ L.ex, x ∈ held := by
  obtain ⟨rr, ss, pp⟩ := res
  obtain ⟨L0, hb0, -, ho0⟩ := hI.rows
  have ho1 : L0.gl = [] ∧ L0.ex = [] := open_mono ho0 hph
  have hq0 : QK MI s rp (pickPart .Glue) L0.an L0.ns [] held := fun L' hb' => by
    rw [← DnsResponderLookupNegative.built_unique hb0 hb']
    exact ⟨fun x hx => by simp [ho1.1, ho1.2] at hx, rfl, rfl, (fun h => by cases h), fun x hx => by simp [ho1.1, ho1.2] at hx⟩
  have hph' : rank ph ≤ rank (pickPart .Glue) := by cases ph <;> simp_all [rank, pickPart]
  obtain ⟨hs1, hI1⟩ := addresses_inv MI hlaw hI fr upto .Glue hph' h1
  have hq1 := addresses_loop_q MI hlaw upto .Glue L0.an L0.ns [] _ ph s rp fr r1 s1 rp1 le_rfl hI hph' hq0 h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have I1 := hI1 (branch_cont hcf)
    have Q1 := hq1 (branch_cont hcf)
    obtain ⟨L1, hb1, -, -⟩ := I1.rows
    have hq1' : QK MI s1 rp1 (pickPart .NotGlue) L0.an L0.ns L1.gl held := fun L' hb' => by
      rw [← DnsResponderLookupNegative.built_unique hb1 hb']
      obtain ⟨a, b, c, -, e⟩ := Q1 L1 hb1
      exact ⟨a, b, c, fun _ => rfl, e⟩
    intro hr L' hb'
    have hq2 := addresses_loop_q MI hlaw upto .NotGlue L0.an L0.ns L1.gl _ .Glue s1 rp1 fr rr ss pp le_rfl I1
      (by simp [rank, pickPart]) hq1' h hr L' hb'
    exact ⟨hq2.1, hq2.2.2.2.2⟩
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun h => by cases h

theorem referral_loop_q (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z owner : Usize) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank .Authority →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      r = .Ok () → ∀ L, Built MI s' rp' L → AnSep L ∧ ∀ x ∈ L.gl ++ L.ex, x ∈ held := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    obtain ⟨upto, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact referral_tail_q MI hlaw hI hph _ _ h1 h
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI .Authority hph i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
            exact ih .Authority s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fun h => by cases h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih ph s rp i1 r s' rp' (by omega) hI hph h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih ph s rp i1 r s' rp' (by omega) hI hph h
    · obtain ⟨upto, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact referral_tail_q MI hlaw hI hph _ _ h1 h

/-- `referral` from a reply with nothing past the answer section: the cut's
NS RRs, the addresses of their targets (`referral_ref`), none of an answer
RR's RRSet. -/
theorem referral_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z cut : Usize) (hcut : cut.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    r = .Ok () → Fin MI s' rp' A held := by
  intro hr
  have hsep : ∀ L, Built MI s' rp' L → AnSep L ∧ ∀ x ∈ L.gl ++ L.ex, x ∈ held := by
    have h' := h
    unfold responder.resolve.Server.referral at h'
    obtain ⟨rr, -, h'⟩ := bind_eq_ok h'
    exact referral_loop_q MI hlaw z rr.owner _ .Answer s _ 0#usize r s' rp' le_rfl
      (hI.head responder.write.NOERROR rp.aa rp.blocked) (by simp [rank]) h' hr
  obtain ⟨hg, hd, L, hb, hf, ho⟩ := hI
  have hAL := hA L hb
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hL : L = ⟨L.an, [], [], []⟩ := by
    rcases L with ⟨a, b, c, d⟩
    simp only at hn0 hg0 he0
    subst hn0 hg0 he0
    rfl
  rw [hL] at hb hf
  have hS : DnsResponderLookupReferral.RState MI config held (recordRows MI s) (octetsOf MI s) s rp
      ⟨L.an, [], [], []⟩ := ⟨hg, hd, rfl, rfl, hb, hf⟩
  obtain ⟨-, -, -, hres⟩ := DnsResponderLookupReferral.referral_ref MI hlaw hS z cut hcut h
  obtain ⟨hc, yc, hyc, N, G, E, hS', hN, hG, hE⟩ := hres hr
  intro L' hb'
  rw [← DnsResponderLookupNegative.built_unique hS'.built hb']
  refine ⟨Or.inr (Or.inr ⟨yc.name, fun x hx => ⟨DnsResponderLookupReferral.nsRow_type (hN x hx), ?_⟩, hG, hE,
    (hsep _ hS'.built).1⟩), fun _ => hAL, (hsep _ hS'.built).2, Or.inr fun x hx => ?_⟩
  · obtain ⟨j, hj, -, -, -, he⟩ := hN x hx
    exact he
  · obtain ⟨j, hj, -, -, hr, -⟩ := hN x hx
    rw [← hd]; exact held_of_row MI s j hj hr

/-- `cut_of` returns a record row. -/
theorem cut_of_loop_lt (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize)
    (x : Slice U8) (a origin : Usize) :
    ∀ k (best : Option Usize) (bl i : Usize) r, s.records_len.val - i.val ≤ k →
      (∀ b, best = some b → b.val < s.records_len.val) →
      responder.store.Server.cut_of_loop MI s z x a origin best bl i = ok r →
      ∀ b, r = some b → b.val < s.records_len.val := by
  intro k
  induction k with
  | zero =>
    intro best bl i r hn hb h
    rw [responder.store.Server.cut_of_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte, ok.injEq] at h
    subst h; exact hb
  | succ k ih =>
    intro best bl i r hn hb h
    rw [responder.store.Server.cut_of_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨b1, l1⟩, hb1, h⟩ := bind_eq_ok h
      try simp only [uncurry_apply_pair] at h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      refine ih b1 l1 i1 r (by omega) ?_ h
      intro b hbe
      split at hb1
      · obtain ⟨o, -, hb1⟩ := bind_eq_ok hb1
        obtain ⟨c1, -, hb1⟩ := bind_eq_ok hb1
        obtain ⟨c2, -, hb1⟩ := bind_eq_ok hb1
        split at hb1
        · obtain ⟨lab, -, hb1⟩ := bind_eq_ok hb1
          obtain ⟨bt, -, hb1⟩ := bind_eq_ok hb1
          split at hb1
          · simp only [ok.injEq, Prod.mk.injEq] at hb1
            obtain ⟨rfl, rfl⟩ := hb1
            simp only [Option.some.injEq] at hbe; subst hbe; exact hi
          · simp only [ok.injEq, Prod.mk.injEq] at hb1
            obtain ⟨rfl, rfl⟩ := hb1; exact hb b hbe
        · simp only [ok.injEq, Prod.mk.injEq] at hb1
          obtain ⟨rfl, rfl⟩ := hb1; exact hb b hbe
      · simp only [ok.injEq, Prod.mk.injEq] at hb1
        obtain ⟨rfl, rfl⟩ := hb1; exact hb b hbe
    · simp only [ok.injEq] at h; subst h; exact hb

theorem cut_lt (MI : responder.Memory M Z R B O S X) {s : responder.Server M Z R B O S X} {z : Usize}
    {x : Slice U8} {a cut : Usize} (h : responder.store.Server.cut_of MI s z x a = ok (some cut)) :
    cut.val < s.records_len.val := by
  unfold responder.store.Server.cut_of at h
  obtain ⟨zr, -, h⟩ := bind_eq_ok h
  exact cut_of_loop_lt MI s z x a zr.origin _ none 0#usize 0#usize _ le_rfl (fun b hb => by cases hb) h cut rfl

/-! ## The walk's branches

The lemmas below follow `DnsResponderLookupBuilt`'s (`node_loop0_inv` to
`absent_inv`) step by step; a completed answer ends with a `Fin` reply. -/

theorem added_succ {added a1 : I32} (hpos : 0 ≤ added.val) (h : added + 1#i32 = ok a1) :
    (a1 = 0#i32 → False) ∧ 0 ≤ a1.val := by
  have hv := DnsResponderLookupNegative.iadd_val h
  have h1 : (1#i32 : I32).val = 1 := rfl
  rw [h1] at hv
  refine ⟨fun h0 => ?_, by omega⟩
  subst h0
  have h00 : (0#i32 : I32).val = 0 := rfl
  omega

theorem node_loop0_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) (A : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → (added = 0#i32 → AnIs MI s rp A) →
      0 ≤ added.val → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → Fin MI s' rp' A held) := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hA0 hpos hz h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · rename_i h0
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := negative_fin MI hlaw hI (hA0 h0) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_done (hn1 (branch_cont hcf)).1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_res hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := additional_fin MI hlaw hI (A := A) h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_done (hn1 (branch_cont hcf))
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_res hr2
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hA0 hpos hz h
    rw [responder.resolve.Server.node_loop0] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
              (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
            obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hI.good
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨ha1z, ha1p⟩ := added_succ hpos ha1
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)).1 (fun h0 => (ha1z h0).elim) ha1p (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact fin_res hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨ha1z, ha1p⟩ := added_succ hpos ha1
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hmv.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (fun h0 => (ha1z h0).elim) ha1p (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact fin_res hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hA0 hpos hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hA0 hpos hz h
    · split at h
      · rename_i h0
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_fin MI hlaw hI (hA0 h0) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_done (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_res hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_fin MI hlaw hI (A := A) h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_done (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_res hr2

theorem node_loop1_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) (A : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → (added = 0#i32 → AnIs MI s rp A) →
      0 ≤ added.val → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → Fin MI s' rp' A held) := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hA0 hpos hz h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · rename_i h0
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := negative_fin MI hlaw hI (hA0 h0) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_done (hn1 (branch_cont hcf)).1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_res hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := additional_fin MI hlaw hI (A := A) h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_done (hn1 (branch_cont hcf))
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_res hr2
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hA0 hpos hz h
    rw [responder.resolve.Server.node_loop1] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · split at h
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
              (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
            obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hI.good
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨ha1z, ha1p⟩ := added_succ hpos ha1
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)).1 (fun h0 => (ha1z h0).elim) ha1p (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact fin_res hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨ha1z, ha1p⟩ := added_succ hpos ha1
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hmv.keeps; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (fun h0 => (ha1z h0).elim) ha1p (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact fin_res hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hA0 hpos hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hA0 hpos hz h
    · split at h
      · rename_i h0
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_fin MI hlaw hI (hA0 h0) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_done (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_res hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_fin MI hlaw hI (A := A) h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_done (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_res hr2


theorem node_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → Fin MI s' rp' A held) := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · exact node_loop0_fin MI hlaw z at_ _ _ A _ s rp 0#i32 0#usize r s' rp' le_rfl hI (fun _ => hA)
        (by decide) hz h
    · rename_i c
      obtain ⟨m, hmv, -, hmat⟩ := hn
      obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
      obtain ⟨hil, y, hc, hy, -, hk, -⟩ := first_at_some MI hlaw hI.good z st at_ _ m rest hmv hrest c ho
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl c .Own [] hc (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        obtain ⟨I1, hil', y', hy', hdl, hat⟩ := hadd val hr1
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [hm1.keeps.record] at hrow
        obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) c hc
        rw [hrec, ok.injEq] at hrow; subst hrow
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hy, Option.some.injEq] at hy'; subst hy'
        exact fun h => (by cases h)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fin_res hr2
  · exact node_loop1_fin MI hlaw z at_ _ _ A _ s rp 0#i32 0#usize r s' rp' le_rfl hI (fun _ => hA)
      (by decide) hz h


theorem wildcard_loop_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool)
    (A : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → (added = 0#i32 → AnIs MI s rp A) →
      0 ≤ added.val → z.val < s.zones_len.val →
      NameIn MI s rp at_ len → (∀ a l, next = some (a, l) → NameIn MI s rp a l) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      (r = .Ok .Done → Fin MI s' rp' A held) := by
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' hn hI hA0 hpos hz hat hnext h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · split at h
      · rename_i h0
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_fin MI hlaw hI (hA0 h0) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_done (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_res hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_fin MI hlaw hI (A := A) h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_done (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact fin_res hr2
    · rename_i pp
      obtain ⟨pa, pl⟩ := pp
      have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
        simpa using h
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact fun h => (by cases h)
  | succ n ih =>
    intro s rp next added i r s' rp' hn hI hA0 hpos hz hat hnext h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) i hi
      rw [hrec, ok.injEq] at hrow; subst hrow
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨st, -, h⟩ := bind_eq_ok h
        obtain ⟨b1, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨m, hown⟩ := nameIn_owner hat
          obtain ⟨hm1, -, -, -, hadd⟩ := add_inv MI hlaw hI .Answer le_rfl i _ m hi hown (addrRow_low _ (by simp [rank])) h1
          have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, -, -⟩ := hm1.keeps; rfl
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨I1, hil, y, hy, hdl, hat1⟩ := hadd val (branch_cont hcf)
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨ha1z, ha1p⟩ := added_succ hpos ha1
            obtain ⟨nx, hnx, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            refine ih s1 rp1 nx a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1
              (fun h0 => (ha1z h0).elim) ha1p (by rw [hzl]; exact hz) (hat.moves hm1 hlaw) ?_ h
            intro a l hal
            split at hnx
            · rename_i hc
              simp only [ok.injEq] at hnx; subst hnx
              simp only [Option.some.injEq, Prod.mk.injEq] at hal
              obtain ⟨rfl, rfl⟩ := hal
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact cname_next MI hlaw hI.good i val hil hi y hy hc.1.1 hdl hat1
            · simp only [ok.injEq] at hnx; subst hnx
              exact (hnext a l hal).moves hm1 hlaw
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fin_res hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp next added i1 r s' rp' (by omega) hI hA0 hpos hz hat hnext h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp next added i1 r s' rp' (by omega) hI hA0 hpos hz hat hnext h
    · split at h
      · split at h
        · rename_i h0
          obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hn1⟩ := negative_fin MI hlaw hI (hA0 h0) z hz _ h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fin_done (hn1 (branch_cont hcf)).1
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fin_res hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hn1⟩ := additional_fin MI hlaw hI (A := A) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fin_done (hn1 (branch_cont hcf))
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fin_res hr2
      · rename_i pp
        obtain ⟨pa, pl⟩ := pp
        have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
          simpa using h
        obtain ⟨rfl, rfl, rfl⟩ := h'
        exact fun h => (by cases h)



theorem nxdomain_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → Fin MI s' rp' A held) := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  have tail : ∀ (rp0 : responder.write.Reply), Inv MI config held .Answer s rp0 → AnIs MI s rp0 A → ∀ {r1 s1 rp1},
      responder.resolve.Server.negative MI s rp0 z responder.write.NXDOMAIN = ok (r1, s1, rp1) →
      ∀ {res}, (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok responder.resolve.Step.Done, s1, rp1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            responder.resolve.Step (core.convert.FromSame responder.resolve.Full) residual
          ok (r1, s1, rp1)) = ok res → (res.1 = .Ok .Done → Fin MI res.2.1 res.2.2 A held) := by
    intro rp0 hI0 hA0 r1 s1 rp1 h1 res h
    obtain ⟨-, hn1⟩ := negative_fin MI hlaw hI0 hA0 z hz _ h1
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq] at h; subst h
      exact fin_done (hn1 (branch_cont hcf)).1
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq] at h; subst h
      exact fin_res hr2
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact tail _ (hI.head rp.rcode rp.aa true) (hA.head rp.rcode rp.aa true) h1 h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun h => (by cases h)
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact tail _ hI hA h1 h


/-- Staging octets keeps the answer section. -/
theorem anIs_staged {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {A : List Dns.RR} (hI : Inv MI config held ph s rp) (hA : AnIs MI s rp A) {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ a, o = some a → ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    AnIs MI s' rp' A := by
  obtain ⟨-, -, L, hb, -, -⟩ := hI
  have hle' : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length := by
    intro st hst
    obtain ⟨t, -, hc⟩ := hshape
    rcases hc with ⟨-, hrp⟩ | ⟨i, ho, -⟩
    · rw [hrp]
      obtain ⟨st0, rows, hst', -, hstg, -⟩ := hb
      rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
    · exact hle _ ho st hst
  have hb' := DnsResponderLookupAbsent.built_staged hb hshape hm hle'
  intro L' hb''
  rw [← DnsResponderLookupNegative.built_unique hb' hb'']
  exact hA L hb

/-- `closest`: the wildcard below the closest encloser, or NXDOMAIN. -/
theorem closest_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z : Usize) (hz : z.val < s.zones_len.val) (nm : Usize × Usize) (hn : NameIn MI s rp nm.1 nm.2)
    (ancestor : Usize) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    (r = .Ok .Done → Fin MI s' rp' A held) := by
  obtain ⟨at_, len⟩ := nm
  unfold responder.resolve.Server.closest at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨rest, -, h⟩ := bind_eq_ok h
  obtain ⟨x, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  obtain ⟨hm1, ho1, -⟩ := stage_len_moves MI hlaw s rp x _ _ rp.staged.val le_rfl Ls hLs h1
  have hsh1 := stage_shape MI hlaw s rp x _ _ h1
  have I1 := inv_staged hlaw hI hsh1 hm1 (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
  have hA1 := anIs_staged hI hA hsh1 hm1 (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
  have hL1 := hm1.keeps.stageLen hLs hlaw
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun h => (by cases h)
  · obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls hL1 h2
    have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
    have I2 := inv_staged hlaw I1 hsh2 hm2 (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
    have hA2 := anIs_staged I1 hA1 hsh2 hm2 (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
    have hn2 := (hn.moves hm1 hlaw).moves hm2 hlaw
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun h => (by cases h)
    · obtain ⟨st2, -, h⟩ := bind_eq_ok h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      have hz2 : z.val < s2.zones_len.val := by
        obtain ⟨t, t2, rfl, -, -⟩ := (hm1.trans (moves_mono hm2 hm1.staged)).keeps; exact hz
      split at h
      · unfold responder.resolve.Server.wildcard at h
        obtain ⟨bb, -, h⟩ := bind_eq_ok h
        exact wildcard_loop_fin MI hlaw z at_ len rp.staged rp2.qtype _ A _ s2 rp2 none 0#i32 0#usize r s' rp'
          le_rfl I2 (fun _ => hA2) (by decide) hz2 hn2 (fun _ _ h => by cases h) h
      · have hm12 := hm1.trans (moves_mono hm2 hm1.staged)
        obtain ⟨t1, hs1, hc1⟩ := hsh1
        obtain ⟨t2, hs2, hc2⟩ := hsh2
        have e : ({ rp2 with staged := rp.staged } : responder.write.Reply) = rp := by
          rcases hc1 with ⟨-, e1⟩ | ⟨i1, -, e1⟩ <;> rcases hc2 with ⟨-, e2⟩ | ⟨i2, -, e2⟩ <;>
            rw [e2, e1]
        have es : s2 = { s with arenas := { s.arenas with stage := t2 } } := by rw [hs2, hs1]
        rw [e] at h
        have hm2' : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t2 } }
            { rp with staged := rp.staged } := by
          rw [← es]; exact ⟨hm12.keeps, le_rfl, rfl, rfl, rfl, rfl, rfl, hm12.keeps.room (le_refl _)⟩
        have I3 := inv_restage hlaw hI t2 rp.staged hm2' (fun st hst => by
          obtain ⟨-, -, L, ⟨st0, rows, hst', -, hstg, -⟩, -⟩ := hI
          rw [hst, ok.injEq] at hst'; subst hst'; exact hstg)
        have hA3 : AnIs MI { s with arenas := { s.arenas with stage := t2 } } rp A :=
          anIs_staged hI hA ⟨t2, rfl, Or.inl ⟨rfl, rfl⟩⟩ hm2' (fun a ha => by cases ha)
        rw [← es] at I3 hA3
        exact nxdomain_fin MI hlaw I3 hA3 z at_ len hz2 ask h

theorem absent_loop_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (stage : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) (A : List Dns.RR) :
    ∀ m (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ m →
      Inv MI config held .Answer s rp → AnIs MI s rp A → NameIn MI s rp at_ len →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask stage labels j = ok (r, s', rp') →
      (r = .Ok .Done → Fin MI s' rp' A held) := by
  intro m
  induction m with
  | zero =>
    intro rp j r s' rp' hn hI hA hat h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact nxdomain_fin MI hlaw hI hA z at_ len hz ask h
  | succ m ih =>
    intro rp j r s' rp' hn hI hA hat h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · obtain ⟨anc, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · exact closest_fin MI hlaw hI hA z hz (at_, len) hat anc ask h
      · obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        exact ih rp j1 r s' rp' (by omega) hI hA hat h
    · exact nxdomain_fin MI hlaw hI hA z at_ len hz ask h

/-- `absent`: the closest encloser's wildcard, or NXDOMAIN. -/
theorem absent_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → Fin MI s' rp' A held) := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨labels, -, h⟩ := bind_eq_ok h
  exact absent_loop_fin MI hlaw s z at_ len ask st labels hz A _ rp 1#usize r s' rp' le_rfl hI hA hat h




/-- A `one_name` call that completes the answer, from a reply with nothing
past the answer section, ends in a `Fin` reply. -/
theorem one_name_fin (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {A : List Dns.RR} (hA : AnIs MI s rp A)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (first : Bool) (ask : responder.Ask)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    Fin MI s' rp' A held := by
  have hc := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  have hb1 : ∀ b1 : Bool, Inv MI config held .Answer s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  have hn1 : ∀ b1 : Bool, NameIn MI s { rp with aa := b1 } at_ len := fun b1 =>
    hn.head rp.rcode b1 rp.blocked
  have ha1 : ∀ b1 : Bool, AnIs MI s { rp with aa := b1 } A := fun b1 => hA.head rp.rcode b1 rp.blocked
  cases hc with
  | loop hf hfo => exact fin_answer (hI.head responder.write.SERVFAIL rp.aa rp.blocked)
  | outsideFirst hf hst hbz hout =>
    unfold responder.resolve.Server.outside at hout
    obtain ⟨st1, -, hout⟩ := bind_eq_ok hout
    obtain ⟨b1, -, hout⟩ := bind_eq_ok hout
    split at hout
    · simp only [ok.injEq, Prod.mk.injEq] at hout
      obtain ⟨rfl, rfl⟩ := hout
      exact fin_answer (hI.head _ rp.aa true)
    · simp only [ok.injEq, Prod.mk.injEq] at hout
      obtain ⟨rfl, rfl⟩ := hout
      exact fin_answer (hI.head _ rp.aa rp.blocked)
  | outsideLater hf hfo hst hbz => exact fin_answer hI
  | referral hfr hst hbz hz hcut hat hnds href =>
    exact referral_fin MI hlaw hI hA _ _ (cut_lt MI hcut) href rfl
  | dsNode hfr hst hbz hz hcut hat hds hnode =>
    rename_i st best z cut
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact node_fin MI hlaw (hb1 _) (ha1 _) z at_ len hzl (hn1 _) hnode rfl
  | node hfr hst hbz hz hcut hex hnode =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact node_fin MI hlaw (hb1 _) (ha1 _) z at_ len hzl (hn1 _) hnode rfl
  | ent hfr hst hbz hz hcut hex hne hneg =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact ((negative_fin MI hlaw (hb1 _) (ha1 _) z hzl _ hneg).2 rfl).1
  | dname hfr hst hbz hz hcut hex hne hdab hdn =>
    rename_i st best z d
    obtain ⟨m, hmv, hml, hmat⟩ := hn
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
    obtain ⟨hj, y, hdl, -, -, hk, -⟩ := dname_above_some MI hlaw hI.good z st at_ m rest hmv hrest d hdab
    exact fin_answer ((dname_answer_inv MI hlaw (hb1 _) d at_ len hdl
      (fun _ => hk) (hn1 _) hdn).1 rfl)
  | absent hfr hst hbz hz hcut hex hne hdab hab =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact absent_fin MI hlaw (hb1 _) (ha1 _) z at_ len hzl (hn1 _) ask hab rfl

end DnsResponderLookupTail

#print axioms DnsResponderLookupTail.one_name_fin
