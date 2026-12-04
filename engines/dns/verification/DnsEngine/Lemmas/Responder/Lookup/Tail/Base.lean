import DnsEngine.Lemmas.Responder.Lookup.RRSets
import DnsEngine.Lemmas.Responder.Lookup.Referral.Rows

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
    AnIs MI s { rp with rcode := c, aa := a, blocked := b } A := fun L hb => h L (hb.withHead rfl rfl rfl rfl rfl rfl)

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
  have _hs11 := hI; obtain ⟨L, hb, -, ho⟩ := _hs11.rows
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
  have _hs10 := hI; have hg := _hs10.good; have hd := _hs10.data; obtain ⟨L, hb, hf, ho⟩ := _hs10.rows
  have hAL := hA L hb
  obtain ⟨hn0, hg0, he0⟩ := ho
  obtain ⟨hzl, hzr⟩ := DnsResponderStore.zone_view MI hlaw (hg.toW MI none) z hz
  obtain ⟨rs, _hs⟩ := (hg.zoneRowsOk z.val hzl).soa
  have hrs := _hs.row_eq; have hrz := _hs.zone_eq; have hrk := _hs.kind_soa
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
  have hb' : Built MI s { rp with rcode := rcode } L := hb.withHead rfl rfl rfl rfl rfl rfl
  obtain ⟨e1, e2, e3, hadd⟩ := add_built MI hlaw hg { rp with rcode := rcode } L .Authority _ .Own [] hsoa hb'
    ⟨hg0, he0⟩ (fun a l h => by cases h) h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have hr1 := branch_cont hcf
    obtain ⟨hil, y, hy, _hr9⟩ := hadd _ hr1; obtain ⟨hb1, -, -⟩ := _hr9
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
structure QKAt (part : responder.resolve.Part) (A N G H : List Dns.RR) (L : Secs) : Prop where
  an_sep : AnSep L
  an_eq : L.an = A
  ns_eq : L.ns = N
  gl_eq : part = .Extra → L.gl = G
  extra_mem : ∀ x ∈ L.gl ++ L.ex, x ∈ H

def QK (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (part : responder.resolve.Part) (A N G H : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → QKAt part A N G H L

theorem qk_add {L : Secs} {part : responder.resolve.Part} (hpart : 2 ≤ rank part) {y : Dns.RR}
    {A N G H : List Dns.RR}
    (hq : QKAt part A N G H L)
    (hy : ∀ x ∈ L.an, ¬ Dns.SameRRSet x y) (hyH : y ∈ H) :
    QKAt part A N G H (L.add part y) := by
  have h1 := hq.an_sep; have h2 := hq.an_eq; have h3 := hq.ns_eq; have h4 := hq.gl_eq; have h5 := hq.extra_mem
  refine {
    an_sep := anSep_add (by omega) h1 hy, an_eq := ?_, ns_eq := ?_, gl_eq := ?_, extra_mem := ?_ }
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
              have hS1 : QK MI s1 rp1 part A N G held := by
                intro L' hb'
                obtain ⟨-, -, -, hadd'⟩ := add_built MI hlaw hI.good rp L part i .Own [] hi hb (open_mono ho hph)
                  (fun a l h => by cases h) h1
                obtain ⟨hil, y, hy, _hr8⟩ := hadd' _ (branch_cont hcf); obtain ⟨hbL, -, -⟩ := _hr8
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
  have _hs7 := hI; have hg := _hs7.good; have hd := _hs7.data; obtain ⟨L, hb, hf, ho⟩ := _hs7.rows
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hlen : L.an.length = rp.answers.val := by
    obtain ⟨_, _, _hba⟩ := hb; exact _hba.answers_len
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
      exact {
        an_sep := fun x hx => by simp [hg0, he0] at hx,
        an_eq := rfl, ns_eq := hn0, gl_eq := fun _ => hg0,
        extra_mem := fun x hx => by simp [hg0, he0] at hx }
    have hq := addresses_loop_q MI hlaw _ .All L.an [] [] _ .Answer s rp _ r s' rp' le_rfl hI0
      (by simp [rank, pickPart]) hq0 h hr
    intro L' hb'
    have _hqk := hq L' hb'
    have h1 := _hqk.an_sep; have h2 := _hqk.an_eq; have h3 := _hqk.ns_eq; have h4 := _hqk.gl_eq; have h5 := _hqk.extra_mem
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
    exact {
      an_sep := fun x hx => by simp [ho1.1, ho1.2] at hx,
      an_eq := rfl, ns_eq := rfl, gl_eq := (fun h => by cases h),
      extra_mem := fun x hx => by simp [ho1.1, ho1.2] at hx }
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
      have _hqk := Q1 L1 hb1
      exact {
        an_sep := _hqk.an_sep, an_eq := _hqk.an_eq, ns_eq := _hqk.ns_eq,
        gl_eq := fun _ => rfl, extra_mem := _hqk.extra_mem }
    intro hr L' hb'
    have hq2 := addresses_loop_q MI hlaw upto .NotGlue L0.an L0.ns L1.gl _ .Glue s1 rp1 fr rr ss pp le_rfl I1
      (by simp [rank, pickPart]) hq1' h hr L' hb'
    exact ⟨hq2.an_sep, hq2.extra_mem⟩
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
          have _hadd := add_inv MI hlaw hI .Authority hph i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          have hm1 := _hadd.moves; have e1 := _hadd.rcode; have e2 := _hadd.aa; have e3 := _hadd.blocked
          have hadd := _hadd.on_ok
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
  have _hs5 := hI; have hg := _hs5.good; have hd := _hs5.data; obtain ⟨L, hb, hf, ho⟩ := _hs5.rows
  have hAL := hA L hb
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hL : L = ⟨L.an, [], [], []⟩ := by
    rcases L with ⟨a, b, c, d⟩
    simp only at hn0 hg0 he0
    subst hn0 hg0 he0
    rfl
  rw [hL] at hb hf
  have hS : DnsResponderLookupReferral.RState MI config held (recordRows MI s) (octetsOf MI s) s rp
      ⟨L.an, [], [], []⟩ := { good := hg, data := hd, rows := rfl, oct := rfl, built := hb, allFrom := hf }
  obtain ⟨-, -, -, hres⟩ := DnsResponderLookupReferral.referral_ref MI hlaw hS z cut hcut h
  obtain ⟨hc, yc, hyc, _hr3⟩ := hres hr; obtain ⟨N, G, E, _hr4⟩ := _hr3; obtain ⟨hS', hN, hG, hE⟩ := _hr4
  intro L' hb'
  rw [← DnsResponderLookupNegative.built_unique hS'.built hb']
  refine ⟨Or.inr (Or.inr ⟨yc.name, fun x hx => ⟨DnsResponderLookupReferral.nsRow_type (hN x hx), ?_⟩, hG, ⟨hE, (hsep _ hS'.built).1⟩⟩), fun _ => hAL, (hsep _ hS'.built).2, Or.inr fun x hx => ?_⟩
  · obtain ⟨j, hj, _, _hr2⟩ := hN x hx; obtain ⟨-, -, he⟩ := _hr2
    exact he
  · obtain ⟨j, hj, _, _hr1⟩ := hN x hx; obtain ⟨-, hr, -⟩ := _hr1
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


end DnsResponderLookupTail
