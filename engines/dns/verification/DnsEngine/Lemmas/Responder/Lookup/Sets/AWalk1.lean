import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes
import DnsEngine.Lemmas.Responder.Lookup.Exact.Dname
import DnsEngine.Lemmas.Responder.Lookup.Absent.Base
import DnsEngine.Lemmas.Responder.Lookup.Tail.Base

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupSets
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## The walk: every answer and authority RR's target has its addresses (RFC 1035 3.3, RFC 3596 3) -/

section AWalk

/-- A TYPE whose RDATA names no host for additional section processing: not
NS, MD, MF, MB, MX or SRV (`Dns.additionalTarget`). -/
structure NoTarget (x : Dns.RR) : Prop where
  ne_ns : x.type.val ≠ 2
  ne_md : x.type.val ≠ 3
  ne_mf : x.type.val ≠ 4
  ne_mb : x.type.val ≠ 7
  ne_mx : x.type.val ≠ 15
  ne_srv : x.type.val ≠ 33

/-- Every RR of `A` has a `NoTarget` TYPE. -/
def NT (A : List Dns.RR) : Prop := ∀ x ∈ A, NoTarget x

theorem target_none {x : Dns.RR}
    (hfits : Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata) (hn : NoTarget x) :
    Dns.additionalTarget x = none := by
  have h2 := hn.ne_ns; have h3 := hn.ne_md; have h4 := hn.ne_mf
  have h7 := hn.ne_mb; have h15 := hn.ne_mx; have h33 := hn.ne_srv
  unfold Dns.additionalTarget
  split
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).ns hfm) h2
  · rename_i p n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).mx hfm) h15
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).mb hfm) h7
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).md hfm) h3
  · rename_i n hrd
    rw [hrd] at hfits
    generalize hfm : Dns.rdataFormat x.type.val x.rclass.val = fmt at hfits
    cases fmt <;> simp only [Dns.Wire.RData.Fits] at hfits
    exact absurd ((fmt_kind _ _).mf hfm) h4
  · split
    · rename_i hc
      exact absurd hc.1 h33
    · rfl
  · rfl

/-- Every answer and authority RR a reply's rows stand for has RDATA of its
TYPE's format. -/
theorem secs_fits {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) :
    ∀ x ∈ L.an ++ L.ns, Dns.Wire.RData.Fits (Dns.rdataFormat x.type.val x.rclass.val) x.rdata := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨st, rows, _hba⟩ := id hb; have hst := _hba.stage_ref; have hrows := _hba.sections_ref
  obtain ⟨hnr, hx', hr⟩ := row_of_secs hst hrows hb n (by simpa using hn)
  exact hr.rdata_fits

theorem built_target {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L) {x : Dns.RR} (hx : x ∈ L.an ++ L.ns)
    (hn : NoTarget x) : Dns.additionalTarget x = none :=
  target_none (secs_fits hb x hx) hn

theorem ainv_eq {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph ph' : responder.resolve.Part} {A A' : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h1 : DnsResponderLookupNegative.AInv MI config held ph A s rp)
    (h2 : DnsResponderLookupNegative.AInv MI config held ph' A' s rp) : A = A' := by
  have _hs15 := h1; obtain ⟨L, hb, _, _hr16⟩ := _hs15.rows; obtain ⟨-, ha⟩ := _hr16
  have _hs13 := h2; obtain ⟨L', hb', _, _hr14⟩ := _hs13.rows; obtain ⟨-, ha'⟩ := _hr14
  rw [← ha, ← ha', DnsResponderLookupNegative.built_unique hb hb']

theorem i32_succ {added a1 : I32} (hp : 0 ≤ added.val) (h : added + 1#i32 = ok a1) :
    0 ≤ a1.val ∧ a1 ≠ 0#i32 := by
  have := DnsResponderLookupExact.i32_add_val h
  have h1v : (1#i32 : I32).val = 1 := rfl
  rw [h1v] at this
  refine ⟨by omega, fun he => ?_⟩
  rw [he] at this
  have h00 : (0#i32 : I32).val = 0 := rfl
  rw [h00] at this
  omega

theorem i32_zero_pos : (0 : Int) ≤ (0#i32 : I32).val := le_of_eq rfl

/-- The answer section as it was, one SOA RR in the authority section and
nothing after it: the end of `negative`. -/
def NegEnd (MI : responder.Memory M Z R B O S X) (A : List Dns.RR) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop :=
  ∀ L', Built MI s' rp' L' → L'.an = A ∧ (∀ x ∈ L'.ns, x.type.val = Dns.RRType.soa) ∧ L'.ns.length = 1 ∧
    L'.gl = [] ∧ L'.ex = []

theorem neg_end (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (rc : U16) {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rc = ok (.Ok (), s', rp')) : NegEnd MI A s' rp' := by
  obtain ⟨_hns⟩ := DnsResponderLookupAbsent.negative_soa MI hlaw hI (by simp [rank]) z hz rc h
  have hzl := _hns.hzl; have hsl := _hns.hsl; let y := _hns.rr; let L := _hns.before; let L' := _hns.after; let sent := _hns.sent
  have hty := _hns.type_soa; have hb := _hns.built_before; have hb' := _hns.built_after
  have han := _hns.an_after; have hns := _hns.ns_after; have hsent := _hns.sent_eq
  have hfin := (((DnsResponderLookupTail.negative_fin MI hlaw hI.toInv (A := A)
    (fun L2 hb2 => by have _hs11 := hI; obtain ⟨L3, hb3, _, _hr12⟩ := _hs11.rows
                      obtain ⟨-, ha3⟩ := _hr12; rw [← DnsResponderLookupNegative.built_unique hb3 hb2]; exact ha3)
    z hz rc h).2 rfl).1 L' hb').1
  have _hs9 := hI; obtain ⟨L0, hb0, _, _hr10⟩ := _hs9.rows; obtain ⟨ho0, -⟩ := _hr10
  obtain ⟨hn0, -, -⟩ := ho0
  have e := DnsResponderLookupNegative.built_unique hb0 hb
  have hns1 : L'.ns = [sent] := by rw [hns, ← e, hn0, List.nil_append]
  have hsoa : sent.type.val = Dns.RRType.soa := by dsimp only [sent]; rw [hsent]; exact hty
  intro L2 hb2
  rw [← DnsResponderLookupNegative.built_unique hb' hb2]
  have hge : L'.gl = [] ∧ L'.ex = [] := by
    rcases hfin with ⟨h0, -⟩ | ⟨hg, he, -⟩ | ⟨on, hn, -⟩
    · rw [hns1] at h0; cases h0
    · exact ⟨hg, he⟩
    · have := (hn sent (by rw [hns1]; exact List.mem_singleton_self _)).1
      rw [hsoa] at this; exact absurd this (by decide)
  refine ⟨han, fun x hx => ?_, by rw [hns1]; rfl, hge⟩
  rw [hns1, List.mem_singleton] at hx
  rw [hx]
  exact hsoa

/-- How a name's scan ends when it completes the answer: `additional` from a
reply with nothing past the answer section, or `negative` (`NegEnd`). -/
def ADone (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (A : List Dns.RR) (s' : responder.Server M Z R B O S X) (rp' : responder.write.Reply) : Prop :=
  (∃ s1 rp1, Inv MI config held .Answer s1 rp1 ∧
    responder.resolve.Server.additional MI s1 rp1 = ok (.Ok (), s', rp')) ∨ NegEnd MI A s' rp'

/-- `additional` keeps the answer and authority sections. -/
theorem additional_keeps (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) (hr : r = .Ok ()) :
    ∀ L0, Built MI s rp L0 → ∀ L, Built MI s' rp' L → L.an = L0.an ∧ L.ns = L0.ns := by
  have hI0 := hI
  have _hs8 := hI; have hg := _hs8.good; have hd := _hs8.data; obtain ⟨L, hb, hf, ho⟩ := _hs8.rows
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hq0 : DnsResponderLookupTail.QK MI s rp (pickPart .All) L.an [] [] held := by
    intro L' hb'
    rw [← DnsResponderLookupNegative.built_unique hb hb']
    exact {
      an_sep := fun x hx => by simp [hg0, he0] at hx,
      an_eq := rfl, ns_eq := hn0, gl_eq := fun _ => hg0,
      extra_mem := fun x hx => by simp [hg0, he0] at hx }
  unfold responder.resolve.Server.additional at h
  have hq := DnsResponderLookupTail.addresses_loop_q MI hlaw _ .All L.an [] [] _ .Answer s rp _ r s' rp' le_rfl hI0
    (by simp [rank, pickPart]) hq0 h hr
  intro L0 hb0 L' hb'
  rw [← DnsResponderLookupNegative.built_unique hb hb0]
  have _hqk := hq L' hb'
  have h2 := _hqk.an_eq; have h3 := _hqk.ns_eq
  exact ⟨h2, by rw [h3, hn0]⟩

theorem node_loop0_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool)
    (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      0 ≤ added.val → (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      ¬ i < s.records_len → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
    intro s rp added i r s' rp' hi hI hz h0A h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hi, ↓reduceIte] at h
    split at h
    · rename_i h0
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hr1 := branch_cont hcf
        subst hr1
        exact fun _ => Or.inr (neg_end MI hlaw (h0A h0) z hz _ h1)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hr1 := branch_cont hcf
        subst hr1
        exact fun _ => Or.inl ⟨s, rp, hI, h1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz hp h0A h
    exact hend s rp added i r s' rp' (lt_false (by omega)) hI hz h0A h
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz hp h0A h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' hlt hI hz h0A h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte] at h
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
          have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          have hm1 := _hadd.moves; have hadd := _hadd.on_ok
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
            have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr7⟩ := hm1.keeps
                                                        obtain ⟨-, -⟩ := _hr7; rfl
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
              (hadd _ (branch_cont hcf)).1 (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
          have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
            have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr6⟩ := hmv.keeps
                                                        obtain ⟨-, -⟩ := _hr6; rfl
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
              (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz hp h0A h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) hI hz hp h0A h

theorem node_loop1_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool)
    (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      0 ≤ added.val → (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      ¬ i < s.records_len → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
    intro s rp added i r s' rp' hi hI hz h0A h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hi, ↓reduceIte] at h
    split at h
    · rename_i h0
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hr1 := branch_cont hcf
        subst hr1
        exact fun _ => Or.inr (neg_end MI hlaw (h0A h0) z hz _ h1)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hr1 := branch_cont hcf
        subst hr1
        exact fun _ => Or.inl ⟨s, rp, hI, h1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz hp h0A h
    exact hend s rp added i r s' rp' (lt_false (by omega)) hI hz h0A h
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz hp h0A h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' hlt hI hz h0A h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hlt, ↓reduceIte] at h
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
          have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          have hm1 := _hadd.moves; have hadd := _hadd.on_ok
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
            have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr5⟩ := hm1.keeps
                                                        obtain ⟨-, -⟩ := _hr5; rfl
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
              (hadd _ (branch_cont hcf)).1 (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
          have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
            have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr4⟩ := hmv.keeps
                                                        obtain ⟨-, -⟩ := _hr4; rfl
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
              (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) hp1 (fun he => absurd he hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz hp h0A h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) hI hz hp h0A h


theorem wildcard_loop_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool)
    (A0 : List Dns.RR) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      NameIn MI s rp at_ len → 0 ≤ added.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      ¬ i < s.records_len → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      (added = 0#i32 → DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
    intro s rp next added i r s' rp' hi hI hz h0A h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [hi, ↓reduceIte] at h
    split at h
    · split at h
      · rename_i h0
        obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hr1 := branch_cont hcf
          subst hr1
          exact fun _ => Or.inr (neg_end MI hlaw (h0A h0) z hz _ h1)
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact DnsResponderLookupTail.fin_res hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hr1 := branch_cont hcf
          subst hr1
          exact fun _ => Or.inl ⟨s, rp, hI, h1⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact DnsResponderLookupTail.fin_res hr2
    · rename_i pp
      obtain ⟨pa, pl⟩ := pp
      have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
        simpa using h
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact fun h => (by cases h)
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' hn hI hz hat hp h0A h
    exact hend s rp next added i r s' rp' (lt_false (by omega)) hI hz h0A h
  | succ n ih =>
    intro s rp next added i r s' rp' hn hI hz hat hp h0A h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp next added i r s' rp' hlt hI hz h0A h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [hlt, ↓reduceIte] at h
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
        have _hadd := add_inv MI hlaw hI .Answer le_rfl i _ m hi hown
          (addrRow_low _ (by simp [rank])) h1
        have hm1 := _hadd.moves; have hadd := _hadd.on_ok
        have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr3⟩ := hm1.keeps
                                                    obtain ⟨-, -⟩ := _hr3; rfl
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rename_i val
          obtain ⟨I1, -⟩ := hadd val (branch_cont hcf)
          obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
          obtain ⟨nx, -, h⟩ := bind_eq_ok h
          obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          obtain ⟨hp1, hne1⟩ := i32_succ hp ha1
          exact ih s1 rp1 nx a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1
            (by rw [hzl]; exact hz) (hat.moves hm1 hlaw) hp1 (fun he => absurd he hne1) h
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact DnsResponderLookupTail.fin_res hr2
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp next added i1 r s' rp' (by omega) hI hz hat hp h0A h
    · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp next added i1 r s' rp' (by omega) hI hz hat hp h0A h

/-- `AInv` through a step that rewrites only the stage. -/
theorem ainv_staged' {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ a, o = some a → ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    DnsResponderLookupNegative.AInv MI config held ph A s' rp' := by
  refine DnsResponderLookupAbsent.ainv_staged hI hshape hm (fun st hst => ?_)
  obtain ⟨t, -, hc⟩ := hshape
  rcases hc with ⟨-, rfl⟩ | ⟨i, ho, -⟩
  · obtain ⟨L, ⟨st0, rows, _hba⟩, -⟩ := hI.rows
    have hst' := _hba.stage_ref; have hstg := _hba.staged_le
    rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
  · exact hle _ ho st hst

theorem nxdomain_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  have tail : ∀ (rp0 : responder.write.Reply), DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp0 →
      ∀ {r1 s1 rp1},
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
          ok (r1, s1, rp1)) = ok res → (res.1 = .Ok .Done → ADone MI config held A0 res.2.1 res.2.2) := by
    intro rp0 hI0 r1 s1 rp1 h1 res h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq] at h; subst h
      have hr1 := branch_cont hcf
      subst hr1
      exact fun _ => Or.inr (neg_end MI hlaw hI0 z hz _ h1)
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq] at h; subst h
      exact DnsResponderLookupTail.fin_res hr2
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact tail _ (hI.head rp.rcode rp.aa true) h1 h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun h => (by cases h)
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact tail _ hI h1 h

/-- `closest`: the wildcard below the closest encloser, or NXDOMAIN. -/
theorem closest_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (nm : Usize × Usize) (hn : NameIn MI s rp nm.1 nm.2)
    (ancestor : Usize) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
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
  have I1 := ainv_staged' hI hsh1 hm1
    (fun a ha => stage_le hLs (by rw [(ho1 a ha).2.1]; exact (ho1 a ha).2.2))
  have hL1 := hm1.keeps.stageLen hLs hlaw
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact fun h => (by cases h)
  · obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls hL1 h2
    have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
    have I2 := ainv_staged' I1 hsh2 hm2
      (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
    have hn2 := (hn.moves hm1 hlaw).moves hm2 hlaw
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact fun h => (by cases h)
    · obtain ⟨st2, -, h⟩ := bind_eq_ok h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      have hz2 : z.val < s2.zones_len.val := by
        obtain ⟨t, t2, rfl, _hr1⟩ := (hm1.trans (moves_mono hm2 hm1.staged)).keeps; obtain ⟨-, -⟩ := _hr1; exact hz
      split at h
      · unfold responder.resolve.Server.wildcard at h
        obtain ⟨bb, -, h⟩ := bind_eq_ok h
        exact wildcard_loop_adone MI hlaw z at_ len rp.staged rp2.qtype _ A0 _ s2 rp2 none 0#i32 0#usize r s' rp'
          le_rfl I2.toInv hz2 hn2 i32_zero_pos (fun _ => I2) h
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
          rw [← es]; exact {
            keeps := hm12.keeps,
            staged := le_rfl,
            qname_len := rfl,
            echo := rfl,
            qtype := rfl,
            qclass := rfl,
            opt := rfl,
            room := hm12.keeps.room (le_refl _) }
        have I3 := DnsResponderLookupExact.ainv_restage MI hlaw hI t2 rp.staged hm2' (fun st hst => by
          obtain ⟨L, ⟨st0, rows, _hba⟩, -⟩ := hI.rows
          have hst' := _hba.stage_ref; have hstg := _hba.staged_le
          rw [hst, ok.injEq] at hst'; subst hst'; exact hstg)
        rw [← es] at I3
        exact nxdomain_adone MI hlaw I3 z at_ len hz2 ask h

theorem absent_loop_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (stage : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) :
    ∀ m (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ m →
      DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp → NameIn MI s rp at_ len →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask stage labels j = ok (r, s', rp') →
      (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  intro m
  induction m with
  | zero =>
    intro rp j r s' rp' hn hI hat h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact nxdomain_adone MI hlaw hI z at_ len hz ask h
  | succ m ih =>
    intro rp j r s' rp' hn hI hat h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · obtain ⟨anc, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · exact closest_adone MI hlaw hI z hz (at_, len) hat anc ask h
      · obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        exact ih rp j1 r s' rp' (by omega) hI hat h
    · exact nxdomain_adone MI hlaw hI z at_ len hz ask h

theorem absent_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨labels, -, h⟩ := bind_eq_ok h
  exact absent_loop_adone MI hlaw s z at_ len ask st labels hz _ rp 1#usize r s' rp' le_rfl hI hat h

theorem node_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → ADone MI config held A0 s' rp') := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · exact node_loop0_adone MI hlaw z at_ _ _ A0 _ s rp 0#i32 0#usize r s' rp' le_rfl hI.toInv hz i32_zero_pos
        (fun _ => hI) h
    · rename_i c
      obtain ⟨m, hmv, -, hmat⟩ := hn
      obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
      obtain ⟨hil, y, _hfas⟩ := first_at_some MI hlaw hI.good z st at_ _ m rest hmv hrest c ho
      have hc := _hfas.in_records; have hy := _hfas.rr_eq; have hk := _hfas.kind_eq
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have _hadd := add_inv MI hlaw hI.toInv .Answer le_rfl c .Own [] hc (fun a l h => by cases h)
        (addrRow_low _ (by simp [rank])) h1
      have hm1 := _hadd.moves; have hadd := _hadd.on_ok
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact fun h => (by cases h)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact DnsResponderLookupTail.fin_res hr2
  · exact node_loop1_adone MI hlaw z at_ _ _ A0 _ s rp 0#i32 0#usize r s' rp' le_rfl hI.toInv hz i32_zero_pos
      (fun _ => hI) h

theorem referral_loop_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} (hRC : RC held sig A)
    (z owner : Usize) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → DnsResponderLookupNegative.AInv MI config held ph A s rp →
      rank ph ≤ rank .Authority →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      r = .Ok () → ∀ L, Built MI s' rp' L → ∀ x ∈ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
        AddrAt held L x nm six := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    obtain ⟨upto, hup, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact referral_tail_addrs MI hlaw hI hRC (by cases ph <;> simp_all [rank]) _ _ rfl
      (DnsResponderStore.add_val hup) h1 h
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
          have _hadd := DnsResponderLookupNegative.add_ainv MI hlaw hI .Authority hph
            (by simp [rank]) i .Own [] hi (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          have hm1 := _hadd.moves; have hadd := _hadd.on_ok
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
    · obtain ⟨upto, hup, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact referral_tail_addrs MI hlaw hI hRC (by cases ph <;> simp_all [rank]) _ _ rfl
        (DnsResponderStore.add_val hup) h1 h

/-- `referral`: every NS RR of the authority section has its target's
addresses in the reply after it. -/
theorem referral_addrs (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A : List Dns.RR} {sig : Prop} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (hI : DnsResponderLookupNegative.AInv MI config held ph A s rp) (hRC : RC held sig A)
    (hph : rank ph ≤ rank .Authority) (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    r = .Ok () → ∀ L, Built MI s' rp' L → ∀ x ∈ L.ns, ∀ nm six, Dns.additionalTarget x = some (nm, six) →
      AddrAt held L x nm six := by
  unfold responder.resolve.Server.referral at h
  obtain ⟨rr, -, h⟩ := bind_eq_ok h
  have hI' := hI.head responder.write.NOERROR rp.aa rp.blocked
  exact referral_loop_addrs MI hlaw hRC z rr.owner _ ph s _ 0#usize r s' rp' le_rfl hI' hph h



end AWalk

end DnsResponderLookupSets
