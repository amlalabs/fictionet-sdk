import DnsEngine.Lemmas.Responder.Lookup.Absent.Base

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupNegative

namespace DnsResponderLookupAbsent
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## The answer section only grows

Every step of the lookup keeps the RRs already in the answer section at its
front: `AG A0` is `AInv` for some answer section that starts with `A0`. -/

/-- `AInv` with an answer section that starts with `A0`. -/
def AG (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (ph : responder.resolve.Part) (A0 : List Dns.RR) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop :=
  ∃ A, AInv MI config held ph A s rp ∧ A0 <+: A

theorem AG.mono {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {p q : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held p A0 s rp) (hpq : rank p ≤ rank q) :
    AG MI config held q A0 s rp := by
  obtain ⟨A, hA, hp⟩ := h; exact ⟨A, hA.mono hpq, hp⟩

theorem AG.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held ph A0 s rp) (c : U16) (a b : Bool) :
    AG MI config held ph A0 s { rp with rcode := c, aa := a, blocked := b } := by
  obtain ⟨A, hA, hp⟩ := h; exact ⟨A, hA.head c a b, hp⟩

theorem AG.of_ainv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) : AG MI config held ph A s rp :=
  ⟨A, h, List.prefix_refl _⟩

theorem AG.trans {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held ph A s rp) (hp : A0 <+: A) :
    AG MI config held ph A0 s rp := by
  obtain ⟨A', hA, hp'⟩ := h; exact ⟨A', hA, hp.trans hp'⟩

theorem res_out {Q : Prop} {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
      (core.convert.FromSame responder.resolve.Full) r = ok r1) :
    (r1 = .Ok .Done → Q) ∧ (∀ a l, r1 ≠ .Ok (.Next a l)) := by
  obtain ⟨e, rfl⟩ := from_residual_err h
  exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

theorem ag_negative (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    (hph : rank ph ≤ rank .Authority) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    r = .Ok () → AG MI config held .Authority A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  intro hr
  exact ⟨A, ((negative_ainv MI hlaw hA hph z hz rcode h).2 hr).1, hp⟩

theorem ag_additional (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    r = .Ok () → AG MI config held .Extra A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  intro hr
  exact ⟨A, (additional_ainv MI hlaw hA h).2 hr, hp⟩

theorem ag_add (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (i : Usize) (hi : i.val < s.records_len.val)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp .Answer i .Own = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧ SameHead rp rp' ∧ ∀ d, r = .Ok d → AG MI config held .Answer A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  obtain ⟨hm, hs, hd⟩ := DnsResponderLookupExact.add_answer_ainv MI hlaw hA i hi h
  refine ⟨hm, hs, fun d hdd => ?_⟩
  obtain ⟨_, y, _, _hr11⟩ := hd d hdd; obtain ⟨hA', -⟩ := _hr11
  exact ⟨A ++ [y], hA', hp.trans (List.prefix_append _ _)⟩

/-- `add_once` keeps the answer section at the front. -/
theorem ag_add_once (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AG MI config held .Answer A0 s' rp') := by
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  suffices H : ∀ m (n : Usize) r s' rp', rp.answers.val - n.val ≤ m →
      responder.resolve.Server.add_once_loop MI s rp d row n = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → AG MI config held .Answer A0 s' rp') from H _ 0#usize r s' rp' le_rfl h
  have tail : ∀ {r1 s1 rp1}, responder.resolve.Server.add MI s rp .Answer d .Own = ok (r1, s1, rp1) →
      ∀ {res}, (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), s1, rp1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          do
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame responder.resolve.Full) residual
          ok (r1, s1, rp1)) = ok res →
      SameHead rp res.2.2 ∧ (res.1 = .Ok () → AG MI config held .Answer A0 res.2.1 res.2.2) := by
    intro r1 s1 rp1 h1 res h
    obtain ⟨-, hs, hadd⟩ := ag_add MI hlaw hI d hd h1
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq] at h; subst h
      exact ⟨hs, fun _ => hadd _ (branch_cont hcf)⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      rw [ok.injEq] at h; subst h
      exact ⟨hs, fun h => by cases h⟩
  intro m
  induction m with
  | zero =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact tail h1 h
  | succ m ih =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    split at h
    · obtain ⟨r1, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨SameHead.refl rp, fun _ => hI⟩
      · obtain ⟨n1, hn1, h⟩ := bind_eq_ok h
        have := add_one_val hn1
        exact ih n1 r s' rp' (by omega) h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact tail h1 h

theorem node_loop0_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (A0 : List Dns.RR) (z at_ : Usize) (qtype : U16)
    (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → AG MI config held .Answer A0 s rp → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧ (∀ a l, r ≠ .Ok (.Next a l)) := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hn1 := ag_negative MI hlaw hI (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]), fun _ _ h => by cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact res_out hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hn1 := ag_additional MI hlaw hI h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => hn1 (branch_cont hcf), fun _ _ h => by cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact res_out hr2
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz h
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
            obtain ⟨hm1, -, hadd⟩ := ag_add MI hlaw hI i hi h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr10⟩ := hm1.keeps
                                                          obtain ⟨-, -⟩ := _hr10; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact res_out hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := ag_add_once MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr9⟩ := hmv.keeps
                                                          obtain ⟨-, -⟩ := _hr9; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact res_out hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_negative MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]), fun _ _ h => by cases h⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact res_out hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_additional MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun _ => hn1 (branch_cont hcf), fun _ _ h => by cases h⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact res_out hr2


theorem node_loop1_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (A0 : List Dns.RR) (z at_ : Usize) (qtype : U16)
    (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → AG MI config held .Answer A0 s rp → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧ (∀ a l, r ≠ .Ok (.Next a l)) := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hn1 := ag_negative MI hlaw hI (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]), fun _ _ h => by cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact res_out hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      have hn1 := ag_additional MI hlaw hI h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨fun _ => hn1 (branch_cont hcf), fun _ _ h => by cases h⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact res_out hr2
  | succ n ih =>
    intro s rp added i r s' rp' hn hI hz h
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
            obtain ⟨hm1, -, hadd⟩ := ag_add MI hlaw hI i hi h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr8⟩ := hm1.keeps
                                                          obtain ⟨-, -⟩ := _hr8; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact res_out hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := ag_add_once MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr7⟩ := hmv.keeps
                                                          obtain ⟨-, -⟩ := _hr7; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact res_out hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_negative MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]), fun _ _ h => by cases h⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact res_out hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_additional MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨fun _ => hn1 (branch_cont hcf), fun _ _ h => by cases h⟩
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact res_out hr2


/-- `node` keeps the answer section at the front: NODATA, the RRs the QTYPE
selects, or the CNAME and its target. -/
theorem node_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → SameHead rp rp' ∧ AG MI config held .Answer A0 s' rp') := by
  have hg : DnsResponderStore.StoreGood MI config s := by obtain ⟨A, hA, -⟩ := hI; exact hA.good
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨h1, h2⟩ := node_loop0_ag MI hlaw A0 z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hI hz h
      exact ⟨h1, fun a l hal => absurd hal (h2 a l)⟩
    · rename_i c
      obtain ⟨m, hmv, -, hmat⟩ := hn
      obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
      obtain ⟨hil, y, _hfas⟩ := first_at_some MI hlaw hg z st at_ _ m rest hmv hrest c ho
      have hc := _hfas.in_records; have hy := _hfas.rr_eq; have hk := _hfas.kind_eq
      obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨hm1, hs1, hadd⟩ := ag_add MI hlaw hI c hc h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rename_i val
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨fun h => (by cases h), fun a l hal => ⟨hs1, hadd val (branch_cont hcf)⟩⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨(res_out hr2).1, fun a l hal => absurd hal ((res_out (Q := True) hr2).2 a l)⟩
  · obtain ⟨h1, h2⟩ := node_loop1_ag MI hlaw A0 z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hI hz h
    exact ⟨h1, fun a l hal => absurd hal (h2 a l)⟩

theorem ag_staged {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    AG MI config held ph A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI; exact ⟨A, ainv_staged hA hshape hm hle, hp⟩

theorem stage_octets_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hstg : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp.staged.val ≤ st.length)
    (h : responder.write.Server.stage_octets MI s rp fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  obtain ⟨st, _, _, _hr6⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr6
  obtain ⟨oc, hoc, -⟩ := DnsResponderStore.octets_ok MI hlaw s
  obtain ⟨t, st', hs, _hr5⟩ := stage_octets_prefix MI hlaw s rp fr len st hst (hstg st hst) oc hoc h
  obtain ⟨-, -, hc⟩ := _hr5
  refine ⟨t, hs, ?_⟩
  rcases hc with ⟨ho, hrp, -⟩ | ⟨ho, -, -, ⟨i, -, hrp, -⟩⟩
  · exact Or.inl ⟨ho, hrp⟩
  · exact Or.inr ⟨i, ho, hrp⟩

theorem ag_staged_le {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp) :
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → rp.staged.val ≤ st.length := by
  intro st hst
  obtain ⟨A, hIA, -⟩ := hI
  obtain ⟨L, ⟨st0, rows, _hba⟩, -⟩ := hIA.rows
  have hst' := _hba.stage_ref; have hstg := _hba.staged_le
  rw [hst, ok.injEq] at hst'; subst hst'; exact hstg

/-- `push` writes its row after the answer section's rows: the RRs of the
answer section stay at the front. -/
theorem push_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L)
    (part : responder.resolve.Part) (rec : fictionet_proto_dns.dns_message.Record)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (.Ok (), s', rp')) {L' : Secs}
    (hb' : Built MI s' rp' L') : L.an <+: L'.an ∧ SameHead rp rp' := by
  obtain ⟨st, rows, _hba⟩ := hb
  have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
  have hcnt := _hba.sections_fit; have fA := _hba.answers_flat
  obtain ⟨t2, rfl, hcase⟩ := push_spec MI hlaw s rp part rec rows hrows h
  rcases hcase with ⟨⟨e, he⟩, -⟩ | ⟨-, i, hi, ⟨rfl, hpos, hcnt', ⟨n, hn, hrows'⟩⟩⟩
  · cases he
  obtain ⟨st', rows'', _hba⟩ := hb'
  have hst' := _hba.stage_ref; have hrows'' := _hba.sections_ref; have hA' := _hba.answers_len; have fA' := _hba.answers_flat
  have e1 : st' = st := by
    have : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st' := hst'
    rw [hst, ok.injEq] at this; exact this.symm
  subst e1
  rw [hrows', ok.injEq] at hrows''; subst hrows''
  have hbs : (bump part rp i).staged = rp.staged ∧ rp.answers.val ≤ (bump part rp i).answers.val ∧
      SameHead rp (bump part rp i) ∧ rp.answers.val ≤ posOf part rp := by
    cases part <;> refine ⟨rfl, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩ <;> simp only [bump, posOf, countOf] at hi ⊢ <;> omega
  obtain ⟨hst_eq, hans, hsh, hposle⟩ := hbs
  rw [hst_eq] at fA'
  have hsv : (rows.set n rec).val = rows.val.set n.val rec := Slice.set_val_eq rows n rec
  have ht : List.take rp.answers.val ((rows.set n rec).val.slice 0 (bump part rp i).answers.val) =
      rows.val.slice 0 rp.answers.val := by
    simp only [List.slice_zero_j, List.take_take, Nat.min_eq_left hans]
    rw [hsv, List.take_set_of_le (by omega)]
  have f1 := List.forall₂_take rp.answers.val fA'
  rw [ht] at f1
  have hu : ∀ a b b', RowFlat (st'.val.take rp.staged.val) a b → RowFlat (st'.val.take rp.staged.val) a b' →
      b = b' := fun _ _ _ => rowFlat_unique
  have e2 := forall₂_unique hu fA f1
  refine ⟨?_, hsh⟩
  rw [e2]; exact List.take_prefix _ _

/-- `dname` keeps the answer section at the front: the DNAME, then the
CNAME made from it (RFC 6672 3.1), or YXDOMAIN. -/
theorem dname_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → SameHead rp rp' ∧ AG MI config held .Answer A0 s' rp') := by
  have hInv : Inv MI config held .Answer s rp := by obtain ⟨A, hA, -⟩ := hI; exact hA.toInv
  have hstep := dname_inv MI hlaw hInv d at_ len hd hdk hn h
  unfold responder.resolve.Server.dname at h
  obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hs1, hadd1⟩ := ag_add_once MI hlaw hI d hd h1
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hm1 := add_once_moves MI hlaw rp.staged.val Ls s rp d le_rfl hLs h1
  obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(res_out hr2).1, fun a l hal => absurd hal ((res_out (Q := True) hr2).2 a l)⟩
  have I1 := hadd1 (branch_cont hcf)
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  obtain ⟨st1, -, h⟩ := bind_eq_ok h
  obtain ⟨oc, -, h⟩ := bind_eq_ok h
  obtain ⟨above, -, h⟩ := bind_eq_ok h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨i2, -, h⟩ := bind_eq_ok h
  obtain ⟨pre, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ => (I1.head _ _ _).mono (by simp [rank]), fun _ _ h => by cases h⟩
  obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
  obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  rename_i nm
  obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls1 hLs1 h2
  have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
  have I2 := ag_staged I1 hsh2 hm2 (fun st hst => by
    obtain ⟨-, h2v, h2l⟩ := ho2 nm rfl; rw [hLs1 st hst]; omega)
  have hh2 : SameHead rp1 rp2 := by
    obtain ⟨t, -, hc⟩ := hsh2; rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨Ls2, hLs2⟩ := stageLen_of MI hlaw s2
  obtain ⟨⟨o3, s3, rp3⟩, h3, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hm3, ho3, -⟩ := stage_octets_moves MI hlaw s2 rp2 _ _ rp2.staged.val le_rfl Ls2 hLs2 h3
  have hsh3 := stage_octets_shape MI hlaw s2 rp2 _ _ (ag_staged_le I2) h3
  rcases o3 with _ | a3
  · simp [core.option.Option.is_none] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  try simp only [core.option.Option.is_none, Bool.false_eq_true, ↓reduceIte] at h
  have I3 := ag_staged I2 hsh3 hm3 (fun st hst => by
    obtain ⟨-, h3v, h3l⟩ := ho3 a3 rfl; rw [hLs2 st hst]; omega)
  have hh3 : SameHead rp2 rp3 := by
    obtain ⟨t, -, hc⟩ := hsh3; rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨e4, -, h⟩ := bind_eq_ok h
  obtain ⟨e5, -, h⟩ := bind_eq_ok h
  obtain ⟨e6, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r4, s4, rp4⟩, h4, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  obtain ⟨cf1, hcf1, h⟩ := bind_eq_ok h
  split at h
  swap
  · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(res_out hr2).1, fun a l hal => absurd hal ((res_out (Q := True) hr2).2 a l)⟩
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun _ => ?_, fun _ _ impossible => by cases impossible⟩
    have _hs4 := hstep.1 rfl; have g4 := _hs4.good; have d4 := _hs4.data
    obtain ⟨L4, hb4, hf4, ho4⟩ := _hs4.rows
    obtain ⟨A3, ⟨-, -, L3, ⟨hb3, -, -, ha3⟩⟩, hp3⟩ := I3
    rw [branch_cont hcf1] at h4
    obtain ⟨hpre, _⟩ := push_prefix MI hlaw hb3 _ _ h4 hb4
    rw [← ha3] at hp3
    exact ⟨L4.an, {
      good := g4,
      data := d4,
      rows := ⟨L4, hb4, hf4, ⟨ho4, rfl⟩⟩ }, hp3.trans hpre⟩
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
    obtain ⟨⟨g4, d4, L4, ⟨hb4, hf4, ho4⟩⟩, -⟩ := hstep.2 a l hal
    obtain ⟨A3, ⟨-, -, L3, ⟨hb3, -, -, ha3⟩⟩, hp3⟩ := I3
    rw [branch_cont hcf1] at h4
    obtain ⟨hpre, hh4⟩ := push_prefix MI hlaw hb3 _ _ h4 hb4
    refine ⟨hs1.trans (hh2.trans (hh3.trans hh4)), L4.an, {
      good := g4,
      data := d4,
      rows := ⟨L4, hb4, hf4, ⟨ho4, rfl⟩⟩ }, ?_⟩
    rw [← ha3] at hp3
    exact hp3.trans hpre

theorem wildOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {z : Usize} {qtype : U16} {cname : Bool} {src m : Dns.Name} {A0 A : List Dns.RR} {aa0 : Bool}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : WildOut MI config held z qtype cname src m A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) := by
  obtain ⟨hd, hn⟩ := h
  refine ⟨fun hr => ?_, fun a l hr => ?_⟩
  · obtain ⟨L', hb', ⟨g, dd, L, ⟨hb, hf, ho⟩⟩, _hr3⟩ := hd hr; obtain ⟨-, -, ⟨N, hN, -⟩, -⟩ := _hr3
    have e := built_unique hb hb'
    subst e
    exact ⟨L.an, {
      good := g,
      data := dd,
      rows := ⟨L, hb, hf, ⟨ho, rfl⟩⟩ }, by rw [hN]; exact hp.trans (List.prefix_append _ _)⟩
  · obtain ⟨t, L', _, _hr1⟩ := hn a l hr; obtain ⟨⟨g, dd, L, ⟨hb, hf, ho⟩⟩, hb', hrc, _hr2⟩ := _hr1
    obtain ⟨haa, ⟨N, hN, -⟩, -⟩ := _hr2
    have e := built_unique hb hb'
    subst e
    exact ⟨⟨L.an, {
      good := g,
      data := dd,
      rows := ⟨L, hb, hf, ⟨ho, rfl⟩⟩ }, by rw [hN]; exact hp.trans (List.prefix_append _ _)⟩, hrc, haa⟩

theorem nxOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {A0 A : List Dns.RR} {aa0 : Bool} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : NxOut MI config held A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) :=
  ⟨fun hr => ((AG.of_ainv (h.1 hr).1).trans hp).mono (by simp [rank]), fun a l hr => absurd hr (h.2 a l)⟩

theorem absentOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {z : Usize} {qtype : U16} {m : Dns.Name} {A0 A : List Dns.RR}
    {aa0 : Bool} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : AbsentOut MI config held s z qtype m A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) := by
  rcases h with ⟨k, -, -, ⟨-, -, hw, hn⟩⟩ | ⟨-, hn⟩
  · by_cases ho : Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · exact (hw ho).elim fun _ h => wildOut_ag h.2 hp
    · exact nxOut_ag (hn ho) hp
  · exact nxOut_ag hn hp

/-- One `one_name` call keeps the answer section at the front; going on to
another name, it keeps NOERROR, sets AA for the question's name, and stages
the next name. -/
theorem one_name_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (hrc : rp.rcode = responder.write.NOERROR) (first : Bool)
    (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa) ∧ NameIn MI s' rp' a l) := by
  have hInv : Inv MI config held .Answer s rp := by obtain ⟨A, hA, -⟩ := hI; exact hA.toInv
  have hstep := one_name_inv MI hlaw hInv at_ len hn first ask h
  have hg := hInv.good
  suffices H : (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
      (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) from
    ⟨H.1, fun a l hr => ⟨(H.2 a l hr).1, (H.2 a l hr).2.1, (H.2 a l hr).2.2, (hstep.2 a l hr).2⟩⟩
  have hdone : ∀ {X : Prop}, (∀ a l, r ≠ .Ok (.Next a l)) → (r = .Ok .Done → X) →
      (r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) :=
    fun hno hx => ⟨hx, fun a l hr => absurd hr (hno a l)⟩
  unfold responder.resolve.Server.one_name at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact hdone (fun _ _ h => by cases h)
      (fun _ => (hI.head responder.write.SERVFAIL rp.aa rp.blocked).mono (by simp [rank]))
  obtain ⟨st, hst, h⟩ := bind_eq_ok h
  obtain ⟨zone, hzone, h⟩ := bind_eq_ok h
  obtain ⟨m, hmv, hml, hmat⟩ := hn
  obtain ⟨rest, hrest⟩ := drop_of_at (hmat st hst)
  split at h
  · split at h
    · obtain ⟨⟨s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold responder.resolve.Server.outside at h1
      obtain ⟨st1, -, h1⟩ := bind_eq_ok h1
      obtain ⟨b1, -, h1⟩ := bind_eq_ok h1
      split at h1
      · simp only [ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact hdone (fun _ _ h => by cases h) (fun _ => (hI.head _ rp.aa true).mono (by simp [rank]))
      · simp only [ok.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact hdone (fun _ _ h => by cases h) (fun _ => (hI.head _ rp.aa rp.blocked).mono (by simp [rank]))
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hdone (fun _ _ h => by cases h) (fun _ => hI.mono (by simp [rank]))
  rename_i best
  have hbz := best_zone_lt MI hlaw hg st at_ _ best hzone
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  have hzl := ds_zone_lt MI best hbz _ _ z hz
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  have hn : NameIn MI s rp at_ len := ⟨m, hmv, hml, hmat⟩
  have hb1 : ∀ (b1 : Bool), AG MI config held .Answer A0 s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  have hnext : ∀ {b1 : Bool}, b1 = (first || rp.aa) → ∀ {X : Prop},
      ((r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → SameHead { rp with aa := b1 } rp' ∧
        AG MI config held .Answer A0 s' rp')) →
      (r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) := by
    intro b1 hb X ⟨h1, h2⟩
    refine ⟨h1, fun a l hr => ?_⟩
    obtain ⟨⟨e1, e2, -⟩, hag⟩ := h2 a l hr
    exact ⟨hag, by rw [e1]; exact hrc, by rw [e2, hb]⟩
  split at h
  · obtain ⟨b1, hb1e, h⟩ := bind_eq_ok h
    have e1 := aa_ite first rp.aa hb1e
    obtain ⟨b2, -, h⟩ := bind_eq_ok h
    split at h
    · exact hnext e1 (node_ag MI hlaw (hb1 b1) z at_ len hzl (hn.head rp.rcode b1 rp.blocked) h)
    · obtain ⟨b3, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        have hn1 := ag_negative MI hlaw (hb1 b1) (by simp [rank]) z hzl _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hdone (fun _ _ h => by cases h) (fun _ => (hn1 (branch_cont hcf)).mono (by simp [rank]))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact hdone (res_out (Q := True) hr2).2 (res_out hr2).1
      · obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
        split at h
        · obtain ⟨A, hA, hp⟩ := hb1 b1
          have hrc' : ({ rp with aa := b1 } : responder.write.Reply).rcode = responder.write.NOERROR := hrc
          have hout := absent_spec MI hlaw hA hrc' z hzl at_ len m ⟨hmv, hml, hmat⟩ ask h
          obtain ⟨h1, h2⟩ := absentOut_ag hout hp
          refine ⟨h1, fun a l hr => ?_⟩
          obtain ⟨g, rc, ha⟩ := h2 a l hr
          exact ⟨g, rc, by rw [ha, e1]⟩
        · rename_i d
          obtain ⟨hj, y, _hdas⟩ := dname_above_some MI hlaw hg z st at_ m rest hmv hrest d ho1
          have hdl := _hdas.in_records; have hk := _hdas.kind_dname
          exact hnext e1 (dname_ag MI hlaw (hb1 b1) d at_ len hdl (fun hj' => hk)
            (hn.head rp.rcode b1 rp.blocked) h)
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨b2, hb2e, h⟩ := bind_eq_ok h
      have e2 := aa_ite first rp.aa hb2e
      exact hnext e2 (node_ag MI hlaw (hb1 b2) z at_ len hzl (hn.head rp.rcode b2 rp.blocked) h)
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨A, hA, hp⟩ := hI
      obtain ⟨-, -, -, hn1⟩ := referral_ainv MI hlaw hA (by simp [rank]) z _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hdone (fun _ _ h => by cases h) (fun _ => ⟨A, hn1 (branch_cont hcf), hp⟩)
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hdone (res_out (Q := True) hr2).2 (res_out hr2).1

/-- Across a completed walk the answer section only grows. -/
theorem follows_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : Follows MI ask s rp at_ len first s' rp') :
    AG MI config held .Answer A0 s rp → NameIn MI s rp at_ len → rp.rcode = responder.write.NOERROR →
      AG MI config held .Extra A0 s' rp' := by
  induction hf with
  | done h => exact fun hI hn hrc => (one_name_ag MI hlaw hI _ _ hn hrc _ ask h).1 rfl
  | next h _ ih =>
    intro hI hn hrc
    obtain ⟨g, rc, -, hn'⟩ := (one_name_ag MI hlaw hI _ _ hn hrc _ ask h).2 _ _ rfl
    exact ih g hn' rc


end DnsResponderLookupAbsent
