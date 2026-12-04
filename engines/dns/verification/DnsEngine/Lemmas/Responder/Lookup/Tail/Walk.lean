import DnsEngine.Lemmas.Responder.Lookup.Tail.Base
import DnsEngine.Lemmas.Responder.Lookup.Absent.Base

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupRRSets (AnSep anSep_add rrset_in_reply_false)
open DnsResponderLookupReferral (RefAddr)

namespace DnsResponderLookupTail
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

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
            have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
              (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
            have hm1 := _hadd.moves; have hadd := _hadd.on_ok
            obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hI.good
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨ha1z, ha1p⟩ := added_succ hpos ha1
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr9⟩ := hm1.keeps
                                                          obtain ⟨-, -⟩ := _hr9; rfl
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
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr8⟩ := hmv.keeps
                                                          obtain ⟨-, -⟩ := _hr8; rfl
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
            have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
              (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
            have hm1 := _hadd.moves; have hadd := _hadd.on_ok
            obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hI.good
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨ha1z, ha1p⟩ := added_succ hpos ha1
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr7⟩ := hm1.keeps
                                                          obtain ⟨-, -⟩ := _hr7; rfl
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
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr6⟩ := hmv.keeps
                                                          obtain ⟨-, -⟩ := _hr6; rfl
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
      obtain ⟨hil, y, _hfas⟩ := first_at_some MI hlaw hI.good z st at_ _ m rest hmv hrest c ho
      have hc := _hfas.in_records; have hy := _hfas.rr_eq; have hk := _hfas.kind_eq
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have _hadd := add_inv MI hlaw hI .Answer le_rfl c .Own [] hc (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
      have hm1 := _hadd.moves; have hadd := _hadd.on_ok
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        have hr1 := branch_cont hcf
        obtain ⟨I1, hil', y', _hr5⟩ := hadd val hr1; obtain ⟨hy', hdl, hat⟩ := _hr5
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
          have _hadd := add_inv MI hlaw hI .Answer le_rfl i _ m hi hown (addrRow_low _ (by simp [rank])) h1
          have hm1 := _hadd.moves; have hadd := _hadd.on_ok
          have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr4⟩ := hm1.keeps
                                                      obtain ⟨-, -⟩ := _hr4; rfl
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨I1, hil, y, _hr3⟩ := hadd val (branch_cont hcf); obtain ⟨hy, hdl, hat1⟩ := _hr3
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
  have _hs2 := hI; obtain ⟨L, hb, -, -⟩ := _hs2.rows
  have hle' : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length := by
    intro st hst
    obtain ⟨t, -, hc⟩ := hshape
    rcases hc with ⟨-, hrp⟩ | ⟨i, ho, -⟩
    · rw [hrp]
      obtain ⟨st0, rows, _hba⟩ := hb
      have hst' := _hba.stage_ref; have hstg := _hba.staged_le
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
        obtain ⟨t, t2, rfl, _hr1⟩ := (hm1.trans (moves_mono hm2 hm1.staged)).keeps; obtain ⟨-, -⟩ := _hr1; exact hz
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
          rw [← es]; exact {
            keeps := hm12.keeps,
            staged := le_rfl,
            qname_len := rfl,
            echo := rfl,
            qtype := rfl,
            qclass := rfl,
            opt := rfl,
            room := hm12.keeps.room (le_refl _) }
        have I3 := inv_restage hlaw hI t2 rp.staged hm2' (fun st hst => by
          obtain ⟨L, ⟨st0, rows, _hba⟩, -⟩ := hI.rows
          have hst' := _hba.stage_ref; have hstg := _hba.staged_le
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
    obtain ⟨hj, y, _hdas⟩ := dname_above_some MI hlaw hI.good z st at_ m rest hmv hrest d hdab
    have hdl := _hdas.in_records; have hk := _hdas.kind_dname
    exact fin_answer ((dname_answer_inv MI hlaw (hb1 _) d at_ len hdl
      (fun _ => hk) (hn1 _) hdn).1 rfl)
  | absent hfr hst hbz hz hcut hex hne hdab hab =>
    rename_i st best z
    have hzl := ds_zone_lt MI best (best_zone_lt MI hlaw hI.good st at_ _ best hbz) _ _ z hz
    exact absent_fin MI hlaw (hb1 _) (ha1 _) z at_ len hzl (hn1 _) ask hab rfl

end DnsResponderLookupTail

#print axioms DnsResponderLookupTail.one_name_fin
