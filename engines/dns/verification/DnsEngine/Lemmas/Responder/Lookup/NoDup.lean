import DnsEngine.Lemmas.Responder.Lookup.Sets

/-! # No two copies of one RR in a section (RFC 2181 5)

RFC 2181 5: "the same RR ... should not appear more than once" in a
response. `DnsResponderLookupSets.done_noDup_of` gives `DoneGroups.noDup`
from no two copies within each section; this file proves those.

* `nodup_rows`: two rows of one zone hold different RRs
  (`DnsResponderStore.StoreGood.nodup`).
* `addresses_loop_x`, `additional_x`, `referral_x`: the address passes add
  no copy of an RR already in the glue or other addresses (`record_in_reply`
  saying no); `referral` adds the cut's NS RRs in row order, each once.
* `twalk`: a completed walk ends with no two copies in the authority, glue
  and other address sections. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupSets

namespace DnsResponderLookupNoDup

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- No two copies of one RR in `l`. -/
abbrev ND (l : List Dns.RR) : Prop := l.Pairwise (fun a b => ¬ Dns.SameRR a b)

theorem nd_snoc {l : List Dns.RR} {y : Dns.RR} (h : ND l) (hy : ∀ x ∈ l, ¬ Dns.SameRR x y) : ND (l ++ [y]) :=
  List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, fun a ha b hb => by
    rw [List.mem_singleton] at hb; subst hb; exact hy a ha⟩

theorem nd_mid {l r : List Dns.RR} {y : Dns.RR} (h : ND (l ++ r)) (hy : ∀ x ∈ l ++ r, ¬ Dns.SameRR x y) :
    ND (l ++ [y] ++ r) := by
  have p : List.Perm (l ++ [y] ++ r) ((l ++ r) ++ [y]) := by
    rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left l List.perm_append_comm
  exact (p.pairwise_iff (fun h h' => h (sameRR_symm h'))).mpr (nd_snoc h hy)

theorem nd_single (y : Dns.RR) : ND [y] := List.pairwise_singleton _ _

/-- Two rows of one zone hold different RRs (`StoreGood.nodup`). -/
theorem nodup_rows (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {j k : Nat} (hjk : j < k)
    (hk : k < (recordRows MI s).length) {x y : Dns.RR}
    (hz : ((recordRows MI s)[j]'(by omega)).zone = ((recordRows MI s)[k]'hk).zone)
    (hx : rrOf (octetsOf MI s) ((recordRows MI s)[j]'(by omega)) = some x)
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[k]'hk) = some y) : ¬ Dns.SameRR x y := by
  obtain ⟨y', hy'⟩ := hg.rows _ (List.getElem_mem hk)
  have hzl : ((recordRows MI s)[k]'hk).zone.val < (zoneRows MI s).length := by
    have h1 := hy'.zone
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h1
    simp at h1
  have H := hg.nodup _ hzl
  unfold zoneRRs at H
  rw [List.pairwise_filterMap, List.pairwise_filter, List.pairwise_iff_getElem] at H
  exact H j k (by omega) hk hjk (by simp [hz]) (by simp) x hx y hy

/-! ## The address passes -/

/-- The rows of `rp` stand only for RRs with authority section `N` and no
two copies of one RR among the glue and other addresses. -/
def XK (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (N : List Dns.RR) : Prop :=
  ∀ L, Built MI s rp L → ND (L.gl ++ L.ex) ∧ L.ns = N

theorem xk_add {L : Secs} {part : responder.resolve.Part} (hpart : 2 ≤ rank part) {y : Dns.RR}
    {N : List Dns.RR} (h : ND (L.gl ++ L.ex) ∧ L.ns = N) (hy : ∀ x ∈ L.gl ++ L.ex, ¬ Dns.SameRR x y) :
    ND ((L.add part y).gl ++ (L.add part y).ex) ∧ (L.add part y).ns = N := by
  cases part with
  | Answer => simp [rank] at hpart
  | Authority => simp [rank] at hpart
  | Glue => exact ⟨nd_mid h.1 hy, h.2⟩
  | Extra =>
    refine ⟨?_, h.2⟩
    show ND (L.gl ++ (L.ex ++ [y]))
    rw [← List.append_assoc]
    exact nd_snoc h.1 hy

theorem addresses_of_loop_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (t : Usize) (six : Bool) (cls : U16)
    (part : responder.resolve.Part) (hpart : 2 ≤ rank part) (N : List Dns.RR) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank part →
      XK MI s rp N →
      responder.resolve.Server.addresses_of_loop MI s rp t six cls part i = ok (r, s', rp') →
      r = .Ok () → XK MI s' rp' N := by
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
        · obtain ⟨b1, -, h⟩ := bind_eq_ok h
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
          split at h
          · rename_i hnb
            have hb2f : b2 = false := by revert hnb; cases b1 <;> cases b2 <;> simp
            have hb2' : responder.resolve.Server.record_in_reply MI s rp row = ok false := by
              rw [← hb2f]; exact hb2
            obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨hm1, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI part hph i .Own [] hi (fun a l h => by cases h)
              (addrRow_of_test MI hlaw hI.good part i hi hrow hcond) h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
              obtain ⟨L, hb, -, ho⟩ := hI.rows
              have hS1 : XK MI s1 rp1 N := by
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
                exact xk_add hpart (hS L hb) (record_in_reply_false MI hlaw hI.good hb _ hy' hb2')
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

theorem addresses_of_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : Usize) (six : Bool) (cls : U16) (glue : Bool) (hph : rank ph ≤ rank (addrPart glue))
    (N : List Dns.RR) (hq : XK MI s rp N) {r s' rp'}
    (h : responder.resolve.Server.addresses_of MI s rp t six cls glue = ok (r, s', rp')) :
    r = .Ok () → XK MI s' rp' N := by
  unfold responder.resolve.Server.addresses_of at h
  obtain ⟨part, hpart, h⟩ := bind_eq_ok h
  have hp : part = addrPart glue := by
    unfold addrPart; split at hpart <;> rename_i hg <;> simp only [ok.injEq] at hpart <;> subst hpart <;> simp [hg]
  subst hp
  exact addresses_of_loop_x MI hlaw t six cls _ (by unfold addrPart; split <;> simp [rank]) N _ ph s rp
    0#usize r s' rp' le_rfl hI hph hq h

theorem addresses_loop_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (upto : Usize) (pick : responder.resolve.Pick)
    (N : List Dns.RR) :
    ∀ m ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (n : Usize) r s' rp',
      upto.val - n.val ≤ m → Inv MI config held ph s rp → rank ph ≤ rank (pickPart pick) →
      XK MI s rp N →
      responder.resolve.Server.addresses_loop MI s rp upto pick n = ok (r, s', rp') →
      r = .Ok () → XK MI s' rp' N := by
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
          have hq1 := addresses_of_x MI hlaw hI _ _ _ glue (by rw [hgp]; exact hph) N hq h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
            have := add_one_val hn1
            have I1 := hI1 (branch_cont hcf)
            have Q1 := hq1 (branch_cont hcf)
            rw [hgp] at I1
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

/-- `additional` from a reply with nothing past the answer section: nothing
in the authority section, no two copies among the other addresses. -/
theorem additional_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) (hr : r = .Ok ()) :
    XK MI s' rp' [] := by
  have hI0 := hI
  obtain ⟨hg, hd, L, hb, hf, ho⟩ := hI
  obtain ⟨hn0, hg0, he0⟩ := ho
  have hq0 : XK MI s rp [] := by
    intro L' hb'
    rw [← DnsResponderLookupNegative.built_unique hb hb']
    exact ⟨by rw [hg0, he0]; exact List.Pairwise.nil, hn0⟩
  unfold responder.resolve.Server.additional at h
  exact addresses_loop_x MI hlaw _ .All [] _ .Answer s rp _ r s' rp' le_rfl hI0
    (by simp [rank, pickPart]) hq0 h hr

/-! ## `referral` -/

/-- The end of `referral` (the glue, then the other addresses) from a reply
with nothing past the authority section: the authority section kept, no two
copies among the glue and other addresses. -/
theorem referral_tail_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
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
    res.1 = .Ok () → ∀ L0, Built MI s rp L0 → XK MI res.2.1 res.2.2 L0.ns := by
  obtain ⟨rr, ss, pp⟩ := res
  intro hr L0' hb0'
  obtain ⟨L0, hb0, -, ho0⟩ := hI.rows
  rw [← DnsResponderLookupNegative.built_unique hb0 hb0']
  have ho1 : L0.gl = [] ∧ L0.ex = [] := open_mono ho0 hph
  have hq0 : XK MI s rp L0.ns := fun L' hb' => by
    rw [← DnsResponderLookupNegative.built_unique hb0 hb']
    exact ⟨by rw [ho1.1, ho1.2]; exact List.Pairwise.nil, rfl⟩
  have hph' : rank ph ≤ rank (pickPart .Glue) := by cases ph <;> simp_all [rank, pickPart]
  obtain ⟨hs1, hI1⟩ := addresses_inv MI hlaw hI fr upto .Glue hph' h1
  have hq1 := addresses_loop_x MI hlaw upto .Glue L0.ns _ ph s rp fr r1 s1 rp1 le_rfl hI hph' hq0 h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  · have I1 := hI1 (branch_cont hcf)
    have Q1 := hq1 (branch_cont hcf)
    exact addresses_loop_x MI hlaw upto .NotGlue L0.ns _ .Glue s1 rp1 fr rr ss pp le_rfl I1
      (by simp [rank, pickPart]) Q1 h hr
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    obtain ⟨e, rfl⟩ := from_residual_err hr2
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    cases hr

/-- The authority section so far: no two copies, each RR a row before `i`
of zone `z`. -/
def NK (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (z : Usize) (i : Nat) : Prop :=
  ∀ L, Built MI s rp L → ND L.ns ∧ ∀ x ∈ L.ns, ∃ j < i, ∃ hj : j < (recordRows MI s).length,
    ((recordRows MI s)[j]'hj).zone = z ∧ rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some x

/-- What a completed `referral_loop` leaves: no two copies in the authority
section, nor among the glue and other addresses. -/
def TOut (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop :=
  ∀ L, Built MI s rp L → ND L.ns ∧ ND (L.gl ++ L.ex)

theorem tout_of_xk {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    {MI : responder.Memory M Z R B O S X} {N : List Dns.RR} (hN : ND N) (h : XK MI s rp N) : TOut MI s rp :=
  fun L hb => by obtain ⟨h1, h2⟩ := h L hb; exact ⟨by rw [h2]; exact hN, h1⟩

theorem referral_loop_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z owner : Usize) :
    ∀ n ph (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held ph s rp → rank ph ≤ rank .Authority →
      NK MI s rp z i.val →
      responder.resolve.Server.referral_loop MI s rp z owner i = ok (r, s', rp') →
      r = .Ok () → TOut MI s' rp' := by
  intro n
  induction n with
  | zero =>
    intro ph s rp i r s' rp' hn hI hph hK h
    rw [responder.resolve.Server.referral_loop] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    obtain ⟨upto, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    intro hr
    obtain ⟨L0, hb0, -, -⟩ := hI.rows
    exact tout_of_xk (hK L0 hb0).1 (referral_tail_x MI hlaw hI hph _ _ h1 h hr L0 hb0)
  | succ n ih =>
    intro ph s rp i r s' rp' hn hI hph hK h
    rw [responder.resolve.Server.referral_loop] at h
    split at h
    · rename_i hlt
      have hi : i.val < s.records_len.val := by simpa using hlt
      obtain ⟨row, hrow, h⟩ := bind_eq_ok h
      split at h
      · rename_i hcond
        obtain ⟨oc, -, h⟩ := bind_eq_ok h
        obtain ⟨b, -, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨hm1, e1, e2, e3, hadd⟩ := add_inv MI hlaw hI .Authority hph i .Own [] hi
            (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have hi1v := add_one_val hi1
            obtain ⟨I1, -⟩ := hadd _ (branch_cont hcf)
            obtain ⟨erows, eoct, -, -⟩ := DnsResponderLookupExact.keeps_rows MI hm1.keeps
            have hK1 : NK MI s1 rp1 z i1.val := by
              obtain ⟨L, hb, -, ho⟩ := hI.rows
              obtain ⟨-, -, -, hadd'⟩ := add_built MI hlaw hI.good rp L .Authority i .Own [] hi hb
                (open_mono ho hph) (fun a l h => by cases h) h1
              obtain ⟨hil, y, hy, hbL, -, -⟩ := hadd' _ (branch_cont hcf)
              obtain ⟨hil', hrec⟩ := DnsResponderStore.record_ok_row MI hlaw s hI.good.sizes.records i hi
              rw [hrec, ok.injEq] at hrow
              subst hrow
              have hzi : ((recordRows MI s)[i.val]'hil).zone = z := by
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
              intro L' hb'
              rw [← DnsResponderLookupNegative.built_unique hbL hb']
              obtain ⟨hnd, hfrom⟩ := hK L hb
              rw [erows, eoct]
              refine ⟨nd_snoc hnd fun x hx => ?_, fun x hx => ?_⟩
              · obtain ⟨j, hj, hjl, hjz, hjx⟩ := hfrom x hx
                exact nodup_rows MI hI.good hj hil (by rw [hjz, hzi]) hjx hy
              · rcases List.mem_append.mp hx with hx | hx
                · obtain ⟨j, hj, hjl, hjz, hjx⟩ := hfrom x hx
                  exact ⟨j, by omega, hjl, hjz, hjx⟩
                · rw [List.mem_singleton] at hx; subst hx
                  exact ⟨i.val, by omega, hil, hzi, hy⟩
            exact ih .Authority s1 rp1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1 le_rfl hK1 h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            obtain ⟨e, rfl⟩ := from_residual_err hr2
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact fun h => by cases h
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          refine ih ph s rp i1 r s' rp' (by omega) hI hph (fun L hb => ?_) h
          obtain ⟨h1, h2⟩ := hK L hb
          exact ⟨h1, fun x hx => by obtain ⟨j, hj, r⟩ := h2 x hx; exact ⟨j, by omega, r⟩⟩
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        refine ih ph s rp i1 r s' rp' (by omega) hI hph (fun L hb => ?_) h
        obtain ⟨h1, h2⟩ := hK L hb
        exact ⟨h1, fun x hx => by obtain ⟨j, hj, r⟩ := h2 x hx; exact ⟨j, by omega, r⟩⟩
    · obtain ⟨upto, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      intro hr
      obtain ⟨L0, hb0, -, -⟩ := hI.rows
      exact tout_of_xk (hK L0 hb0).1 (referral_tail_x MI hlaw hI hph _ _ h1 h hr L0 hb0)

/-- `referral` from a reply with nothing past the answer section. -/
theorem referral_x (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z cut : Usize) {r s' rp'}
    (h : responder.resolve.Server.referral MI s rp z cut = ok (r, s', rp')) :
    r = .Ok () → TOut MI s' rp' := by
  unfold responder.resolve.Server.referral at h
  obtain ⟨rr, -, h⟩ := bind_eq_ok h
  have hI' := hI.head responder.write.NOERROR rp.aa rp.blocked
  refine referral_loop_x MI hlaw z rr.owner _ .Answer s _ 0#usize r s' rp' le_rfl hI' (by simp [rank])
    (fun L hb => ?_) h
  obtain ⟨-, -, L0, hb0, -, ho0⟩ := hI'
  rw [← DnsResponderLookupNegative.built_unique hb0 hb, ho0.1]
  exact ⟨List.Pairwise.nil, fun x hx => by cases hx⟩

/-! ## The walk's last name -/

theorem tout_inv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp) :
    TOut MI s rp := by
  obtain ⟨-, -, L0, hb0, -, ho0⟩ := hI
  intro L hb
  rw [← DnsResponderLookupNegative.built_unique hb0 hb, ho0.1, ho0.2.1, ho0.2.2]
  exact ⟨List.Pairwise.nil, List.Pairwise.nil⟩

theorem tout_of_adone (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hD : ADone MI config held A0 s' rp') : TOut MI s' rp' := by
  rcases hD with ⟨s1, rp1, hI1, hadd⟩ | hneg
  · exact tout_of_xk List.Pairwise.nil (additional_x MI hlaw hI1 hadd rfl)
  · intro L hb
    obtain ⟨-, -, h1, hg, he⟩ := hneg L hb
    refine ⟨?_, by rw [hg, he]; exact List.Pairwise.nil⟩
    match hl : L.ns, h1 with
    | [y], _ => exact nd_single y

section TWalk

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
  {qn : Dns.Question}

theorem twalk_done (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {A : List Dns.RR} {m : Dns.Name} {first : Bool}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    (hR : RInv MI config held qn A m s rp at_ len) {s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    TOut MI s' rp' := by
  have hg := hR.ainv.good
  have hnI : NameIn MI s { rp with aa := first || rp.aa } at_ len :=
    hR.named.nameIn.head rp.rcode (first || rp.aa) rp.blocked
  have hon := DnsResponderLookupNegative.one_name_cases MI s rp at_ len first ask h .Done rfl
  cases hon with
  | loop hf hfol => exact tout_inv (hR.ainv.head responder.write.SERVFAIL rp.aa rp.blocked).toInv
  | outsideFirst hf hst hzone hout =>
    obtain ⟨hs1, st', bl, -, -, hrp⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ hout
    rw [hs1, hrp]
    cases bl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact tout_inv (hR.ainv.head responder.write.REFUSED rp.aa rp.blocked).toInv
    · simp only [↓reduceIte]
      exact tout_inv (hR.ainv.head responder.write.NXDOMAIN rp.aa true).toInv
  | outsideLater hf _ hst hzone => exact tout_inv hR.ainv.toInv
  | referral _ hst hzone hz ho hb hnds href => exact referral_x MI hlaw hR.ainv.toInv _ _ href rfl
  | dsNode hfr hst hzone hz ho hb hqd hn =>
    rename_i st best z cut
    obtain ⟨rest, hx⟩ := drop_of_at (hR.named.2.2 _ hst)
    obtain ⟨hzl, -, -⟩ := DnsResponderLookupChain.dsnode_exempt MI hlaw hg q qn hq hst at_ rp.qclass rp.qtype
      hR.qclass hR.qtype m rest hR.named.1 hx hzone hz ho hb hqd
    have hzlen : z.val < s.zones_len.val := by
      rw [← DnsResponderStore.zoneRows_length MI (hg.toW MI none)]; exact hzl
    exact tout_of_adone MI hlaw (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl)
  | node _ hst hzone hz ho hb2 hn =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    exact tout_of_adone MI hlaw (node_adone MI hlaw (hR.head first) _ at_ len hzlen hnI hn rfl)
  | ent _ hst hzone hz ho hb2 hb3 hneg =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    exact tout_of_adone MI hlaw (config := config) (held := held)
      (Or.inr (neg_end MI hlaw (hR.head first) _ hzlen _ hneg))
  | dname _ hst hzone hz ho _ hb3 hda hdn =>
    obtain ⟨rest, hx, hzl, hzlen, hcont⟩ := rzone MI hlaw hR hst hzone hz ho
    obtain ⟨hj0, y0, hd_lt, hrr0, hzz, hkk, -, -⟩ := DnsResponderLookupBuilt.dname_above_some MI hlaw hg _ _
      at_ m rest hR.named.1 hx _ hda
    obtain ⟨hil, y, t, hyr, -, -, hy39, hdone, hnext⟩ := DnsResponderLookupExact.dname_ainv MI hlaw (hR.head first)
      _ at_ len hd_lt (fun hj => hkk) m hR.named.1 hR.named.2.1 hR.named.2.2 hdn
    obtain ⟨A1, hA1, hc⟩ := hdone rfl
    rcases hc with ⟨hI1, -⟩ | ⟨-, -, -, -, hI1⟩
    · exact tout_inv hI1.toInv
    · exact tout_inv hI1.toInv
  | absent _ hst hzone hz ho _ hb3 hda hn =>
    obtain ⟨-, -, hzl, hzlen, -⟩ := rzone MI hlaw hR hst hzone hz ho
    exact tout_of_adone MI hlaw (absent_adone MI hlaw (hR.head first) _ at_ len hzlen hnI ask hn rfl)

/-- The walk of `Server::follow`, name by name (`Follows`), ends with no two
copies of one RR in the authority section, nor among the glue and other
addresses. -/
theorem twalk (hlaw : DnsResponderArena.MemoryLawful MI) (q : Dns.Message) (hq : q.question = [qn])
    (ask : responder.Ask) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : DnsResponderLookupNegative.Follows MI ask s rp at_ len first s' rp') :
    ∀ A m, RInv MI config held qn A m s rp at_ len → TOut MI s' rp' := by
  induction hf with
  | done h => intro A m hR; exact twalk_done MI hlaw q hq ask hR h
  | next h1 _ ih =>
    intro A m hR
    obtain ⟨A1, t, hR1⟩ := rwalk_next MI hlaw q hq ask hR h1
    exact ih A1 t hR1

end TWalk

/-- No two copies of one RR in the authority section, nor among the glue
and other addresses, of a complete answer (RFC 2181 5). -/
theorem done_tail (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s : responder.Server M Z R B O S X} {query : Slice U8} {ask : responder.Ask}
    {m : Dns.Message} {q : Dns.Question} {Q : responder.read.Query} {asked : responder.read.Asked} {t : S}
    {len1 : Usize} {s1 : Slice U8} {self1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    {L : Secs} (hc : DnsResponderLookupContent.DoneGiven MI config s query ask m q Q asked t len1 s1 self1 rp1 L) :
    L.ns.Pairwise (fun a b => ¬ Dns.SameRR a b) ∧ L.gl.Pairwise (fun a b => ¬ Dns.SameRR a b) ∧
      L.ex.Pairwise (fun a b => ¬ Dns.SameRR a b) := by
  obtain ⟨I0, hrc0, hn0, hF⟩ := DnsResponderLookupMisc.done_start MI hc
  obtain ⟨-, -, -, -, hq1, -, -, -, -, -, -, hkind, hclass, -, -, -, -, -, -, -, hB, -⟩ := hc
  have hR : RInv MI config (dataOf MI (DnsResponderLookup.staged0 s t)).held q [] q.qname
      (DnsResponderLookup.staged0 s t)
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked) 0#usize
      (DnsResponderEchoed.echoReply Q.opt.isSome responder.write.NOERROR len1 asked).qname_len :=
    ⟨I0, hn0, hrc0, hkind, hclass, rc_nil _ _⟩
  obtain ⟨hns, hx⟩ := twalk MI hlaw m hq1 ask hF [] q.qname hR L hB
  exact ⟨hns, (List.pairwise_append.mp hx).1, (List.pairwise_append.mp hx).2.1⟩

end DnsResponderLookupNoDup

#print axioms DnsResponderLookupNoDup.nodup_rows
#print axioms DnsResponderLookupNoDup.additional_x
#print axioms DnsResponderLookupNoDup.referral_x
#print axioms DnsResponderLookupNoDup.twalk
#print axioms DnsResponderLookupNoDup.done_tail
