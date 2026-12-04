import DnsEngine.Lemmas.Responder.Lookup.Sets.AWalk2
import DnsEngine.Lemmas.Responder.Lookup.Misc.Ttl
import DnsEngine.Lemmas.Responder.Lookup.Chain.Next

/-! # The authority section of a complete answer (RFC 2308 3, RFC 1034 4.3.2 step 3b)

* `node_sel`: `node` completing the answer at a name that owns a row of the
  zone the QTYPE selects ends with `additional`: the authority section stays
  empty (RFC 1034 4.3.2 step 3a), so the negative SOA only comes with no
  such row (RFC 2308 2.2). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderFinish

namespace DnsResponderLookupAuth

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

section Node

variable (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}

/-- A row of zone `z`, at or after row `i`, owned by `m`, of a TYPE the QTYPE
selects. -/
def SelFrom (s : responder.Server M Z R B O S X) (z : Usize) (qtype : U16) (m : Dns.Name) (i : Nat) : Prop :=
  ∃ (j : Nat) (hj : j < (recordRows MI s).length), i ≤ j ∧ ∃ y,
    rrOf (octetsOf MI s) ((recordRows MI s)[j]'hj) = some y ∧ ((recordRows MI s)[j]'hj).zone = z ∧
    Dns.QuestionSelectsType qtype.val ((recordRows MI s)[j]'hj).kind.val ∧ Dns.Name.Equiv y.name m

/-- A selected row past row `i` that is not row `i` is past row `i + 1`. -/
theorem selFrom_next {s : responder.Server M Z R B O S X} {z : Usize} {qtype : U16} {m : Dns.Name}
    {i : Nat} (hil : i < (recordRows MI s).length) {y : Dns.RR}
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[i]'hil) = some y)
    (hno : ¬ (((recordRows MI s)[i]'hil).zone = z ∧
      Dns.QuestionSelectsType qtype.val ((recordRows MI s)[i]'hil).kind.val ∧ Dns.Name.Equiv y.name m))
    {added : I32} (h : added ≠ 0#i32 ∨ SelFrom MI s z qtype m i) : added ≠ 0#i32 ∨ SelFrom MI s z qtype m (i + 1) := by
  rcases h with h0 | ⟨j, hj, hij, ⟨y', hy', hjz, ⟨hjs, hjm⟩⟩⟩
  · exact Or.inl h0
  · right
    refine ⟨j, hj, ?_, ⟨y', hy', hjz, ⟨hjs, hjm⟩⟩⟩
    rcases Nat.lt_or_ge i j with hlt | hge
    · omega
    · exfalso
      have e : j = i := by omega
      subst e
      have : y' = y := by rw [hy, Option.some.injEq] at hy'; exact hy'.symm
      subst this
      exact hno ⟨hjz, hjs, hjm⟩

theorem node_loop0_sel (hlaw : DnsResponderArena.MemoryLawful MI) (z at_ : Usize) (qtype : U16) (m : Dns.Name)
    (hmv : m.Valid) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp →
      DnsResponderLookupExact.StagedName MI s rp at_ m → 0 ≤ added.val →
      (added ≠ 0#i32 ∨ SelFrom MI s z qtype m i.val) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      r = .Ok .Done → ∀ L, Built MI s' rp' L → L.ns = [] := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val → Inv MI config held .Answer s rp →
      (added ≠ 0#i32 ∨ SelFrom MI s z qtype m i.val) →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      r = .Ok .Done → ∀ L, Built MI s' rp' L → L.ns = [] := by
    intro s rp added i r s' rp' hi hI hsel h
    have hne : added ≠ 0#i32 := by
      rcases hsel with h0 | ⟨j, hj, hij, -⟩
      · exact h0
      · exfalso
        rw [recordRows_length MI (hI.good.toW MI none)] at hj
        omega
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false hi, ↓reduceIte, hne] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      intro _ L hb
      obtain ⟨L0, hb0, -, ho0⟩ := hI.rows
      rw [(DnsResponderLookupSets.additional_keeps MI hlaw hI h1 (branch_cont hcf) L0 hb0 L hb).2]
      exact ho0.1
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact DnsResponderLookupTail.fin_res hr2
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hm hp hsel h
    exact hend s rp added i r s' rp' (by omega) hI hsel h
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hm hp hsel h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hI hsel h
    have hi : i.val < s.records_len.val := by simpa using hlt
    have hg := hI.good
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop0] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel' := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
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
            obtain ⟨hp1, hne1⟩ := DnsResponderLookupSets.i32_succ hp ha1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
              (hadd _ (branch_cont hcf)).1 (DnsResponderLookupExact.StagedName.moves MI hlaw hm hm1) hp1
              (Or.inl hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
          have hmv1 := add_once_moves MI hlaw rp.staged.val _ s rp i le_rfl (stageLen_of MI hlaw s).choose_spec h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := DnsResponderLookupSets.i32_succ hp ha1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv1.keeps.records_len]; omega)
              (hadd (branch_cont hcf)) (DnsResponderLookupExact.StagedName.moves MI hlaw hm hmv1) hp1
              (Or.inl hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
      · rename_i hb1
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hm hp
          (by rw [this]; exact selFrom_next MI hil hrow.rr (fun ⟨_, _, he⟩ => hb1 (hcv.mpr he)) hsel) h
    · rename_i hc
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) hI hm hp
        (by
          rw [this]
          exact selFrom_next MI hil hrow.rr (fun ⟨hz', hs', _⟩ => hc (by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hz', hsbv.mpr hs'⟩)) hsel) h

theorem node_loop1_sel (hlaw : DnsResponderArena.MemoryLawful MI) (z at_ : Usize) (qtype : U16) (m : Dns.Name)
    (hmv : m.Valid) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp →
      DnsResponderLookupExact.StagedName MI s rp at_ m → 0 ≤ added.val →
      (added ≠ 0#i32 ∨ SelFrom MI s z qtype m i.val) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      r = .Ok .Done → ∀ L, Built MI s' rp' L → L.ns = [] := by
  have hend : ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val ≤ i.val → Inv MI config held .Answer s rp →
      (added ≠ 0#i32 ∨ SelFrom MI s z qtype m i.val) →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      r = .Ok .Done → ∀ L, Built MI s' rp' L → L.ns = [] := by
    intro s rp added i r s' rp' hi hI hsel h
    have hne : added ≠ 0#i32 := by
      rcases hsel with h0 | ⟨j, hj, hij, -⟩
      · exact h0
      · exfalso
        rw [recordRows_length MI (hI.good.toW MI none)] at hj
        omega
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false hi, ↓reduceIte, hne] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      intro _ L hb
      obtain ⟨L0, hb0, -, ho0⟩ := hI.rows
      rw [(DnsResponderLookupSets.additional_keeps MI hlaw hI h1 (branch_cont hcf) L0 hb0 L hb).2]
      exact ho0.1
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact DnsResponderLookupTail.fin_res hr2
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hm hp hsel h
    exact hend s rp added i r s' rp' (by omega) hI hsel h
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hm hp hsel h
    by_cases hlt : i < s.records_len
    swap
    · exact hend s rp added i r s' rp' (by simp only [UScalar.lt_equiv, not_lt] at hlt; omega) hI hsel h
    have hi : i.val < s.records_len.val := by simpa using hlt
    have hg := hI.good
    obtain ⟨hil, y, hrec, hrow⟩ := row_view MI hlaw (hg.toW MI none) i hi
    obtain ⟨sb, hsb, hsbv⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]'hil).kind
    rw [responder.resolve.Server.node_loop1] at h
    simp only [hlt, ↓reduceIte, hrec, bind_ok, hsb] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hcz, hcb⟩ := hc
      have hsel' := hsbv.mp hcb
      obtain ⟨oc, hoc, hov⟩ := octets_ok MI hlaw s
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
      rw [hoc, ok.injEq] at ho1; subst ho1
      obtain ⟨st, hst, h⟩ := bind_eq_ok h
      obtain ⟨rest, hrest⟩ := drop_of_at (hm st hst)
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨c, hcb1, hcv⟩ := DnsEngineNames.zones_same_name_rfc oc st _ at_ y.name m _ _ hrow.owner.1 hmv
        (drop_of_nameAt oc hov hrow.owner) hrest
      rw [hcb1, ok.injEq] at hb1; subst hb1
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
            obtain ⟨hp1, hne1⟩ := DnsResponderLookupSets.i32_succ hp ha1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
              (hadd _ (branch_cont hcf)).1 (DnsResponderLookupExact.StagedName.moves MI hlaw hm hm1) hp1
              (Or.inl hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
          have hmv1 := add_once_moves MI hlaw rp.staged.val _ s rp i le_rfl (stageLen_of MI hlaw s).choose_spec h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            obtain ⟨hp1, hne1⟩ := DnsResponderLookupSets.i32_succ hp ha1
            exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv1.keeps.records_len]; omega)
              (hadd (branch_cont hcf)) (DnsResponderLookupExact.StagedName.moves MI hlaw hm hmv1) hp1
              (Or.inl hne1) h
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact DnsResponderLookupTail.fin_res hr2
      · rename_i hb1
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hm hp
          (by rw [this]; exact selFrom_next MI hil hrow.rr (fun ⟨_, _, he⟩ => hb1 (hcv.mpr he)) hsel) h
    · rename_i hc
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have := add_one_val hi1
      exact ih s rp added i1 r s' rp' (by omega) hI hm hp
        (by
          rw [this]
          exact selFrom_next MI hil hrow.rr (fun ⟨hz', hs', _⟩ => hc (by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hz', hsbv.mpr hs'⟩)) hsel) h

/-- `node` completing the answer at a name `m` that owns a row of zone `z` of
a TYPE the QTYPE selects: the authority section stays empty. -/
theorem node_sel (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp) (z at_ len : Usize) (m : Dns.Name)
    (hmv : m.Valid) (hm : DnsResponderLookupExact.StagedName MI s rp at_ m) (hsel : SelFrom MI s z rp.qtype m 0)
    {s' rp'} (h : responder.resolve.Server.node MI s rp z at_ len = ok (.Ok .Done, s', rp')) :
    ∀ L, Built MI s' rp' L → L.ns = [] := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases o with
    | none =>
      exact node_loop0_sel MI hlaw z at_ rp.qtype m hmv _ _ s rp 0#i32 0#usize _ s' rp' le_rfl hI hm
        DnsResponderLookupSets.i32_zero_pos (Or.inr hsel) h rfl
    | some c =>
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨row, -, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        cases h.1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨e, he⟩ := from_residual_err hr2
        rw [he] at h
        cases h.1
  · exact node_loop1_sel MI hlaw z at_ rp.qtype m hmv _ _ s rp 0#i32 0#usize _ s' rp' le_rfl hI hm
      DnsResponderLookupSets.i32_zero_pos (Or.inr hsel) h rfl

end Node

end DnsResponderLookupAuth

#print axioms DnsResponderLookupAuth.node_sel
