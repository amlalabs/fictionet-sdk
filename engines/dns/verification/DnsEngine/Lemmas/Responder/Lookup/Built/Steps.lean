import DnsEngine.Lemmas.Responder.Lookup.Built.Inv

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish

namespace DnsResponderLookupBuilt
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
variable {M Z R B O S X : Type}

/-! ## Names in the stage and the lookup's steps -/

/-- The stage holds a valid name at `a`, of `l` octets, inside the staged
octets. -/
def NameIn (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) (a l : Usize) : Prop :=
  ∃ m : Dns.Name, m.Valid ∧ l.val = m.flat.length ∧
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a.val m.flat

theorem at_take_mono {x : List Std.U8} {k k' p : Nat} {b : Dns.Bytes} (hk : k ≤ k')
    (h : Dns.Wire.At (wireOf (x.take k)) p b) : Dns.Wire.At (wireOf (x.take k')) p b := by
  apply at_prefix _ h
  have : x.take k = (x.take k').take k := by rw [List.take_take, Nat.min_eq_left hk]
  rw [this]; exact List.take_prefix _ _

theorem NameIn.moves {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l)
    (hm : Moves MI rp.staged.val s rp s' rp') (hlaw : DnsResponderArena.MemoryLawful MI) :
    NameIn MI s' rp' a l := by
  obtain ⟨m, hv, hl, hat⟩ := h
  refine ⟨m, hv, hl, fun st' h' => ?_⟩
  obtain ⟨st, _, _, _hr12⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr12
  obtain ⟨st'', h'', -, htk⟩ := hm.keeps.stage hst
  rw [h', ok.injEq] at h''; subst h''
  have h1 := hat st hst
  rw [← htk] at h1
  exact at_take_mono hm.staged h1

/-- A name in the staged octets, read as `zones_same_name_rfc` asks. -/
theorem drop_of_at {x : List Std.U8} {k a : Nat} {b : Dns.Bytes}
    (h : Dns.Wire.At (wireOf (x.take k)) a b) :
    ∃ rest, (x.drop a).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = b ++ rest := by
  obtain ⟨post, hp⟩ := h
  by_cases ha : a ≤ (x.take k).length
  · refine ⟨post ++ (wireOf (x.drop k)), ?_⟩
    have e : x = x.take k ++ x.drop k := (List.take_append_drop k x).symm
    conv_lhs => rw [e]
    rw [List.drop_append_of_le_length ha, List.map_append]
    have : (List.map (fun c : Std.U8 => UInt8.ofBitVec c.bv) ((x.take k).drop a)) = b ++ post := by
      simpa [wireOf, List.map_drop] using hp
    rw [this, List.append_assoc]; rfl
  · have h0 : (wireOf (x.take k)).drop a = [] := by
      simp only [wireOf, List.drop_eq_nil_iff, List.length_map]; omega
    rw [h0] at hp
    have hb : b = [] := (List.append_eq_nil_iff.mp hp.symm).1
    subst hb
    exact ⟨_, rfl⟩

/-- What one step of the lookup leaves: when the answer is complete, the
invariant; when it goes on to the name at `a`, the invariant with nothing
past the answer section, and the name in the stage. -/
def StepOk (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (r : core.result.Result responder.resolve.Step responder.resolve.Full) : Prop :=
  (r = .Ok .Done → Inv MI config held .Extra s rp) ∧
  (∀ a l, r = .Ok (.Next a l) → Inv MI config held .Answer s rp ∧ NameIn MI s rp a l)

theorem stepOk_err (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (e : responder.resolve.Full) :
    StepOk MI config held s rp (.Err e) := ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

theorem stepOk_res (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    {r : core.result.Result Never responder.resolve.Full}
    {r1 : core.result.Result responder.resolve.Step responder.resolve.Full}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual _
      (core.convert.FromSame responder.resolve.Full) r = ok r1) : StepOk MI config held s rp r1 := by
  obtain ⟨e, rfl⟩ := from_residual_err h; exact stepOk_err MI config held s rp e

theorem stepOk_done (MI : responder.Memory M Z R B O S X) {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (h : Inv MI config held ph s rp) : StepOk MI config held s rp (.Ok .Done) :=
  ⟨fun _ => h.mono (by cases ph <;> simp [rank]), fun _ _ h => (by cases h)⟩

/-- `add_once` adds zone row `d` to the answer unless it is there. -/
theorem add_once_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Answer s' rp') := by
  unfold responder.resolve.Server.add_once at h
  obtain ⟨row, -, h⟩ := bind_eq_ok h
  suffices H : ∀ m (n : Usize) r s' rp', rp.answers.val - n.val ≤ m →
      responder.resolve.Server.add_once_loop MI s rp d row n = ok (r, s', rp') →
      SameHead rp rp' ∧ (r = .Ok () → Inv MI config held .Answer s' rp') from H _ 0#usize r s' rp' le_rfl h
  intro m
  induction m with
  | zero =>
    intro n r s' rp' hn h
    rw [responder.resolve.Server.add_once_loop] at h
    simp only [lt_false (by omega : rp.answers.val ≤ n.val), ↓reduceIte] at h
    obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    have _hadd := add_inv MI hlaw hI .Answer le_rfl d .Own [] hd (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
    have e1 := _hadd.rcode; have e2 := _hadd.aa; have e3 := _hadd.blocked; have hadd := _hadd.on_ok
    simp only [uncurry_apply_pair] at h
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨e1, e2, e3⟩, fun _ => (hadd _ (branch_cont hcf)).1⟩
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      obtain ⟨e, rfl⟩ := from_residual_err hr2
      rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩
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
      have _hadd := add_inv MI hlaw hI .Answer le_rfl d .Own [] hd (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
      have e1 := _hadd.rcode; have e2 := _hadd.aa; have e3 := _hadd.blocked; have hadd := _hadd.on_ok
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨⟨e1, e2, e3⟩, fun _ => (hadd _ (branch_cont hcf)).1⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        obtain ⟨e, rfl⟩ := from_residual_err hr2
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨⟨e1, e2, e3⟩, fun h => by cases h⟩

theorem node_loop0_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop0 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      StepOk MI config held s' rp' r := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop0] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf)).1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf))
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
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
            have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
              (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
            have hm1 := _hadd.moves; have hadd := _hadd.on_ok
            obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hI.good
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr11⟩ := hm1.keeps
                                                          obtain ⟨-, -⟩ := _hr11; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)).1 (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact stepOk_res MI config held _ _ hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr10⟩ := hmv.keeps
                                                          obtain ⟨-, -⟩ := _hr10; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact stepOk_res MI config held _ _ hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2

theorem node_loop1_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ : Usize) (qtype : U16) (fresh : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      responder.resolve.Server.node_loop1 MI s rp z at_ qtype fresh added i = ok (r, s', rp') →
      StepOk MI config held s' rp' r := by
  intro n
  induction n with
  | zero =>
    intro s rp added i r s' rp' hn hI hz h
    rw [responder.resolve.Server.node_loop1] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf)).1
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
      simp only [uncurry_apply_pair] at h
      obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
      split at h
      · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_done MI (hn1 (branch_cont hcf))
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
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
            have _hadd := add_inv MI hlaw hI .Answer le_rfl i .Own [] hi
              (fun a l h => by cases h) (addrRow_low _ (by simp [rank])) h1
            have hm1 := _hadd.moves; have hadd := _hadd.on_ok
            obtain ⟨hg1, hd1⟩ := keeps_good MI hm1.keeps hI.good
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr9⟩ := hm1.keeps
                                                          obtain ⟨-, -⟩ := _hr9; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega)
                (hadd _ (branch_cont hcf)).1 (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact stepOk_res MI config held _ _ hr2
          · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
            obtain ⟨-, hadd⟩ := add_once_inv MI hlaw hI i hi h1
            have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec h1
            simp only [uncurry_apply_pair] at h
            obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨a1, -, h⟩ := bind_eq_ok h
              obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
              have := add_one_val hi1
              have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr8⟩ := hmv.keeps
                                                          obtain ⟨-, -⟩ := _hr8; rfl
              exact ih s1 rp1 a1 i1 r s' rp' (by rw [hmv.keeps.records_len]; omega)
                (hadd (branch_cont hcf)) (by rw [hzl]; exact hz) h
            · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
              rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact stepOk_res MI config held _ _ hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp added i1 r s' rp' (by omega) hI hz h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp added i1 r s' rp' (by omega) hI hz h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2

theorem rdataFormat_cname (c : Nat) : Dns.rdataFormat 5 c = .cname := by
  unfold Dns.rdataFormat; simp [Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf, Dns.RRType.cname]

/-- A held CNAME's RDATA is a valid name. -/
theorem cname_target {o : Dns.Bytes} {lim : Nat} {zs : List responder.ZoneRow} {row : responder.RecordRow}
    {y : Dns.RR} (hrow : DnsResponderStore.RowOk o lim zs row y) (hlim : lim ≤ o.length)
    (hk : row.kind = responder.store.CNAME) :
    ∃ t : Dns.Name, y.rdata = .cname t ∧ t.Valid ∧ y.type.val = Dns.RRType.cname := by
  obtain ⟨hty, -, -⟩ := DnsResponderStore.rrOf_fields hrow.rr
  have h5 : y.type.val = 5 := by rw [hty, DnsResponderStore.fin16_val, hk]; exact DnsResponderStore.CNAME_val
  have hfits := (DnsResponderStore.rowOk_rrFits hrow hlim).1.2.2.1
  rw [h5, rdataFormat_cname] at hfits
  cases hr : y.rdata
  case cname t => rw [hr] at hfits; exact ⟨t, rfl, hfits, h5⟩
  case fields f ns tl =>
    rw [hr] at hfits
    obtain ⟨-, hl, -⟩ := hfits
    simp [Dns.Wire.ExtLayout] at hl
  all_goals (rw [hr] at hfits; simp only [Dns.Wire.RData.Fits] at hfits)

/-- The name a CNAME row staged by `add` leads to: its RDATA, in the stage. -/
theorem cname_next (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {s s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
    (hg : DnsResponderStore.StoreGood MI config s) (c d : Usize) (hil : c.val < (recordRows MI s).length)
    (hc : c.val < s.records_len.val) (y : Dns.RR)
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[c.val]'hil) = some y)
    (hk : ((recordRows MI s)[c.val]'hil).kind = responder.store.CNAME)
    (hdl : d.val + ((recordRows MI s)[c.val]'hil).data_len.val = rp1.staged.val)
    (hat : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st →
      Dns.Wire.At (wireOf (st.val.take rp1.staged.val)) d.val (Dns.flatRData y.rdata)) :
    NameIn MI s1 rp1 d ((recordRows MI s)[c.val]'hil).data_len := by
  obtain ⟨hil', y', hrec, hrow⟩ := DnsResponderStore.row_view MI hlaw (hg.toW MI none) c hc
  rw [hrow.rr, Option.some.injEq] at hy; subst hy
  obtain ⟨t, ht, htv, -⟩ := cname_target hrow hg.sizes.octets hk
  have hdlen : (Dns.flatRData y'.rdata).length = ((recordRows MI s)[c.val]'hil).data_len.val := by
    have := congrArg List.length hrow.flat
    have hd := hrow.data
    have := hg.sizes.octets
    simp only [Dns.slice, List.length_take, List.length_drop] at *
    omega
  refine ⟨t, htv, ?_, fun st h => ?_⟩
  · rw [← hdlen, ht]; rfl
  · have := hat st h; rw [ht] at this; exact this

/-- `node`: the name's CNAME, then the name it leads to; or the RRs the
QTYPE selects there and their addresses, or NODATA. -/
theorem node_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  unfold responder.resolve.Server.node at h
  obtain ⟨bb, -, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_eq_ok h
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    split at h
    · exact node_loop0_inv MI hlaw z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hI hz h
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
        obtain ⟨I1, hil', y', _hr7⟩ := hadd val hr1; obtain ⟨hy', hdl, hat⟩ := _hr7
        obtain ⟨row, hrow, h⟩ := bind_eq_ok h
        rw [hm1.keeps.record] at hrow
        obtain ⟨hil2, -, hrec, -⟩ := DnsResponderStore.row_view MI hlaw (hI.good.toW MI none) c hc
        rw [hrec, ok.injEq] at hrow; subst hrow
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [hy, Option.some.injEq] at hy'; subst hy'
        refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
        simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        exact ⟨I1, cname_next MI hlaw hI.good c val hil hc y hy (hk _ rfl) hdl hat⟩
      · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact stepOk_res MI config held _ _ hr2
  · exact node_loop1_inv MI hlaw z at_ _ _ _ s rp 0#i32 0#usize r s' rp' le_rfl hI hz h

theorem nameIn_owner {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {a l : Usize} (h : NameIn MI s rp a l) :
    ∃ m : Dns.Name, ∀ a' l', responder.resolve.Owner.Staged a l = .Staged a' l' → m.Valid ∧
      l'.val = m.flat.length ∧ ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        Dns.Wire.At (wireOf (st.val.take rp.staged.val)) a'.val m.flat := by
  obtain ⟨m, hv, hl, hat⟩ := h
  exact ⟨m, fun a' l' he => by
    simp only [responder.resolve.Owner.Staged.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hv, hl, hat⟩⟩

theorem wildcard_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (z at_ len star : Usize) (qtype : U16) (cname : Bool) :
    ∀ n (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (next : Option (Usize × Usize))
      (added : I32) (i : Usize) r s' rp',
      s.records_len.val - i.val ≤ n → Inv MI config held .Answer s rp → z.val < s.zones_len.val →
      NameIn MI s rp at_ len → (∀ a l, next = some (a, l) → NameIn MI s rp a l) →
      responder.resolve.Server.wildcard_loop MI s rp z at_ len star qtype cname next added i = ok (r, s', rp') →
      StepOk MI config held s' rp' r := by
  intro n
  induction n with
  | zero =>
    intro s rp next added i r s' rp' hn hI hz hat hnext h
    rw [responder.resolve.Server.wildcard_loop.eq_def] at h
    simp only [lt_false (by omega : s.records_len.val ≤ i.val), ↓reduceIte] at h
    split at h
    · split at h
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf)).1
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
      · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
        obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
        simp only [uncurry_apply_pair] at h
        obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
        split at h
        · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_done MI (hn1 (branch_cont hcf))
        · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
          rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact stepOk_res MI config held _ _ hr2
    · rename_i pp
      obtain ⟨pa, pl⟩ := pp
      have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
        simpa using h
      obtain ⟨rfl, rfl, rfl⟩ := h'
      refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
      simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
      obtain ⟨rfl, rfl⟩ := hal
      exact ⟨hI, hnext _ _ rfl⟩
  | succ n ih =>
    intro s rp next added i r s' rp' hn hI hz hat hnext h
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
          have hzl : s1.zones_len = s.zones_len := by obtain ⟨t, t2, rfl, _hr6⟩ := hm1.keeps
                                                      obtain ⟨-, -⟩ := _hr6; rfl
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rename_i val
            obtain ⟨I1, hil, y, _hr5⟩ := hadd val (branch_cont hcf); obtain ⟨hy, hdl, hat1⟩ := _hr5
            obtain ⟨a1, -, h⟩ := bind_eq_ok h
            obtain ⟨nx, hnx, h⟩ := bind_eq_ok h
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            have := add_one_val hi1
            refine ih s1 rp1 nx a1 i1 r s' rp' (by rw [hm1.keeps.records_len]; omega) I1
              (by rw [hzl]; exact hz) (hat.moves hm1 hlaw) ?_ h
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
            exact stepOk_res MI config held _ _ hr2
        · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
          have := add_one_val hi1
          exact ih s rp next added i1 r s' rp' (by omega) hI hz hat hnext h
      · obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        have := add_one_val hi1
        exact ih s rp next added i1 r s' rp' (by omega) hI hz hat hnext h
    · split at h
      · split at h
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI (by simp [rank]) z hz _ h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_done MI (hn1 (branch_cont hcf)).1
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_res MI config held _ _ hr2
        · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
          obtain ⟨-, hn1⟩ := additional_inv MI hlaw hI h1
          simp only [uncurry_apply_pair] at h
          obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
          split at h
          · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_done MI (hn1 (branch_cont hcf))
          · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
            rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact stepOk_res MI config held _ _ hr2
      · rename_i pp
        obtain ⟨pa, pl⟩ := pp
        have h' : core.result.Result.Ok (responder.resolve.Step.Next pa pl) = r ∧ s = s' ∧ rp = rp' := by
          simpa using h
        obtain ⟨rfl, rfl, rfl⟩ := h'
        refine ⟨fun h => (by cases h), fun a l hal => ?_⟩
        simp only [core.result.Result.Ok.injEq, responder.resolve.Step.Next.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        exact ⟨hI, hnext _ _ rfl⟩

/-! ## Staging names -/

theorem moves_mono {MI : responder.Memory M Z R B O S X} {k k' : Nat} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} (h : Moves MI k s rp s' rp') (hk : k' ≤ k) : Moves MI k' s rp s' rp' :=
  {
    keeps := h.keeps.mono hk,
    staged := le_trans hk h.staged,
    qname_len := h.qname_len,
    echo := h.echo,
    qtype := h.qtype,
    qclass := h.qclass,
    opt := h.opt,
    room := h.room }

/-- A step that rewrites only the stage, keeps its staged octets and stages
no fewer, and changes only how many octets are staged, keeps the
invariant. -/
theorem inv_restage {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held ph s rp)
    (t : S) (i : Usize) (hm : Moves MI rp.staged.val s rp { s with arenas := { s.arenas with stage := t } }
      { rp with staged := i })
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → i.val ≤ st.length) :
    Inv MI config held ph { s with arenas := { s.arenas with stage := t } } { rp with staged := i } := by
  have _hs4 := hI; have hg := _hs4.good; have hd := _hs4.data; obtain ⟨L, hb, hf, ho⟩ := _hs4.rows
  obtain ⟨hg', hd'⟩ := keeps_good MI hm.keeps hg
  have hb' : Built MI { s with arenas := { s.arenas with stage := t } } { rp with staged := i } L := by
    obtain ⟨st, rows, _hba⟩ := hb
    have hst := _hba.stage_ref; have hrows := _hba.sections_ref; have hstg := _hba.staged_le; have hA := _hba.answers_len
    have hN := _hba.authorities_len; have hG := _hba.glue_len; have hE := _hba.extra_len; have hcnt := _hba.sections_fit
    have fA := _hba.answers_flat; have fN := _hba.authorities_flat; have fG := _hba.glue_flat; have fE := _hba.extra_flat
    obtain ⟨st', hst', hl, htk⟩ := hm.keeps.stage hst
    have hi := hm.staged
    have hp : st.val.take rp.staged.val <+: st'.val.take i.val := by
      rw [← htk]
      have : st'.val.take rp.staged.val = (st'.val.take i.val).take rp.staged.val := by
        rw [List.take_take, Nat.min_eq_left (by simpa using hi)]
      rw [this]; exact List.take_prefix _ _
    exact ⟨st', rows, {
        stage_ref := hst',
        sections_ref := hrows,
        staged_le := (by rw [hl]; exact hle st hst),
        answers_len := hA,
        authorities_len := hN,
        glue_len := hG,
        extra_len := hE,
        sections_fit := hcnt,
        answers_flat := forall₂_prefix hp fA,
        authorities_flat := forall₂_prefix hp fN,
        glue_flat := forall₂_prefix hp fG,
        extra_flat := forall₂_prefix hp fE }⟩
  exact Inv.frame hI [.server .stage, .reply .staged] (by resp_inv_same) (by
    intro f htf; cases f <;> simp [RespInvFld.Touched, RespInvFld.reads] at htf
    · exact hg'
    · exact ⟨L, hb', hf, ho⟩)

/-- `stage_again` rewrites only the stage, and only how many octets are
staged. -/
theorem stage_again_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage_again MI s rp fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  obtain ⟨out, back, hm, _hr3⟩ := hlaw.stage s.arenas.stage; obtain ⟨hr, hback⟩ := _hr3
  unfold responder.write.Server.stage_again at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  rw [hm, ok.injEq, Prod.mk.injEq] at hm1
  obtain ⟨rfl, rfl⟩ := hm1
  simp only [uncurry_apply_pair] at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i3, -, h⟩ := bind_eq_ok h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨out1, -, h⟩ := bind_eq_ok h
    obtain ⟨i4, -, h⟩ := bind_eq_ok h
    rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, Or.inr ⟨i4, rfl, rfl⟩⟩

theorem stage_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (x : Slice U8) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.write.Server.stage MI s rp x fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  obtain ⟨st, _, _, _hr2⟩ := hlaw.stage s.arenas.stage; obtain ⟨hst, -⟩ := _hr2
  obtain ⟨Ls, hLs⟩ := stageLen_of MI hlaw s
  have hstg : rp.staged.val ≤ st.length ∨ st.length < rp.staged.val := le_or_gt _ _
  unfold responder.write.Server.stage at h
  obtain ⟨⟨a1, a2⟩, hm1, h⟩ := bind_eq_ok h
  obtain ⟨⟨b, out1⟩, hc1, h⟩ := bind_eq_ok h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨i, -, h⟩ := bind_eq_ok h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, Or.inr ⟨i, rfl, rfl⟩⟩
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem reply_staged_self (rp : responder.write.Reply) : ({ rp with staged := rp.staged } : responder.write.Reply) = rp := rfl

/-- `stage` or `stage_again` keeps the invariant. -/
theorem inv_staged {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} (hI : Inv MI config held ph s rp)
    {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ a, o = some a → ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    Inv MI config held ph s' rp' := by
  obtain ⟨t, rfl, hc⟩ := hshape
  rcases hc with ⟨ho, hrp⟩ | ⟨i, ho, hrp⟩
  · rw [hrp] at hm ⊢
    have hle' : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
        rp.staged.val ≤ st.length := by
      intro st hst
      obtain ⟨L, ⟨st0, rows, _hba⟩, -⟩ := hI.rows
      have hst' := _hba.stage_ref; have hstg := _hba.staged_le
      rw [hst, ok.injEq] at hst'; subst hst'; exact hstg
    exact inv_restage hlaw hI t rp.staged hm hle'
  · rw [hrp] at hm hle ⊢
    exact inv_restage hlaw hI t i hm (hle _ ho)

/-! ## Names that do not exist -/

/-- `nxdomain`: NXDOMAIN with the zone's SOA (Blocked for a blocked name), or
the name handed back. -/
theorem nxdomain_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  have tail : ∀ (rp0 : responder.write.Reply), Inv MI config held .Answer s rp0 → ∀ {r1 s1 rp1},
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
          ok (r1, s1, rp1)) = ok res → StepOk MI config held res.2.1 res.2.2 res.1 := by
    intro rp0 hI0 r1 s1 rp1 h1 res h
    obtain ⟨-, hn1⟩ := negative_inv MI hlaw hI0 (by simp [rank]) z hz _ h1
    obtain ⟨cf, hcf, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq] at h; subst h
      exact stepOk_done MI (hn1 (branch_cont hcf)).1
    · obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
      rw [ok.injEq] at h; subst h
      exact stepOk_res MI config held _ _ hr2
  split at h
  · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
    simp only [uncurry_apply_pair] at h
    exact tail _ (hI.head rp.rcode rp.aa true) h1 h
  · obtain ⟨b1, -, h⟩ := bind_eq_ok h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · obtain ⟨⟨r1, s1, rp1⟩, h1, h⟩ := bind_eq_ok h
      simp only [uncurry_apply_pair] at h
      exact tail _ hI h1 h

theorem stage_le {MI : responder.Memory M Z R B O S X} {s : responder.Server M Z R B O S X} {L : Nat}
    (hL : StageLen MI s L) {n : Nat} (h : n ≤ L) :
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → n ≤ st.length :=
  fun st hst => by rw [hL st hst]; exact h

/-- `closest`: the wildcard below the closest encloser, or NXDOMAIN. -/
theorem closest_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z : Usize) (hz : z.val < s.zones_len.val) (nm : Usize × Usize) (hn : NameIn MI s rp nm.1 nm.2)
    (ancestor : Usize) (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.closest MI s rp z nm ancestor ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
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
  have hL1 := hm1.keeps.stageLen hLs hlaw
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact stepOk_err MI config held _ _ _
  · obtain ⟨⟨o2, s2, rp2⟩, h2, h⟩ := bind_eq_ok h
    obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls hL1 h2
    have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
    have I2 := inv_staged hlaw I1 hsh2 hm2 (fun a ha => stage_le hL1 (by rw [(ho2 a ha).2.1]; exact (ho2 a ha).2.2))
    have hn2 := (hn.moves hm1 hlaw).moves hm2 hlaw
    simp only [uncurry_apply_pair] at h
    split at h
    · rw [ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact stepOk_err MI config held _ _ _
    · obtain ⟨st2, -, h⟩ := bind_eq_ok h
      obtain ⟨b2, -, h⟩ := bind_eq_ok h
      have hz2 : z.val < s2.zones_len.val := by
        obtain ⟨t, t2, rfl, _hr1⟩ := (hm1.trans (moves_mono hm2 hm1.staged)).keeps; obtain ⟨-, -⟩ := _hr1; exact hz
      split at h
      · unfold responder.resolve.Server.wildcard at h
        obtain ⟨bb, -, h⟩ := bind_eq_ok h
        exact wildcard_loop_inv MI hlaw z at_ len rp.staged rp2.qtype _ _ s2 rp2 none 0#i32 0#usize r s' rp'
          le_rfl I2 hz2 hn2 (fun _ _ h => by cases h) h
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
        rw [← es] at I3
        exact nxdomain_inv MI hlaw I3 z at_ len hz2 ask h

theorem absent_loop_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    (s : responder.Server M Z R B O S X) (z at_ len : Usize) (ask : responder.Ask)
    (stage : Slice U8) (labels : Usize) (hz : z.val < s.zones_len.val) :
    ∀ m (rp : responder.write.Reply) (j : Usize) r s' rp', labels.val + 1 - j.val ≤ m →
      Inv MI config held .Answer s rp → NameIn MI s rp at_ len →
      responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len s.config
        s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage s.arenas.sections
        s.scratch rp z at_ len ask stage labels j = ok (r, s', rp') →
      StepOk MI config held s' rp' r := by
  intro m
  induction m with
  | zero =>
    intro rp j r s' rp' hn hI hat h
    rw [responder.resolve.Server.absent_loop] at h
    have : ¬ j ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte] at h
    exact nxdomain_inv MI hlaw hI z at_ len hz ask h
  | succ m ih =>
    intro rp j r s' rp' hn hI hat h
    rw [responder.resolve.Server.absent_loop] at h
    split at h
    · obtain ⟨anc, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      split at h
      · exact closest_inv MI hlaw hI z hz (at_, len) hat anc ask h
      · obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
        have := add_one_val hj1
        exact ih rp j1 r s' rp' (by omega) hI hat h
    · exact nxdomain_inv MI hlaw hI z at_ len hz ask h

/-- `absent`: the closest encloser's wildcard, or NXDOMAIN. -/
theorem absent_inv (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : Inv MI config held .Answer s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hat : NameIn MI s rp at_ len) (ask : responder.Ask)
    {r s' rp'} (h : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) :
    StepOk MI config held s' rp' r := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, -, h⟩ := bind_eq_ok h
  obtain ⟨labels, -, h⟩ := bind_eq_ok h
  exact absent_loop_inv MI hlaw s z at_ len ask st labels hz _ rp 1#usize r s' rp' le_rfl hI hat h


end DnsResponderLookupBuilt
