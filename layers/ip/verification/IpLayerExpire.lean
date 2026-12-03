import IpLayerV4
import IpLayerV6

/-! # Reassembly expiration (`Ip.expire`) and progress measures

Proves:
* `activeSlots`: active reassembly slot count (strictly decreasing on each expired slot);
* `ip_expire_spec`: full refinement of `Ip.expire` against `Whole.Step.expireReasm4` and
  `Whole.Step.expireReasm6`, preserving `IpInv`, `ReasmV6Inv`, `s.reasm.holding = s.reasm.count`,
  `q1.reasm ⊆ q.reasm`, `Grows` (expiry only owes more), and tracking exact `activeSlots` / `icmp.len` progress;
* `wantWeight`, `ipRank`, `ipBurst`: the measures `MeetsRfc.progress` uses (`Ip.prepare` is in `IpLayerPrepare`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerExpire

/-- Number of active (`Gathering` or `Abandoned`) reassembly slots in `s`. -/
noncomputable def activeSlots {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Nat :=
  open Classical in
  if h : ∃ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss then
    ((Classical.choose h).val.take s.reasm.count.val).countP (fun sl => sl.phase.isActive)
  else 0

private theorem activeSlots_eq {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (ss : Slice reasm.Slot)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss) :
    activeSlots mem s = (ss.val.take s.reasm.count.val).countP (fun sl => sl.phase.isActive) := by
  have hex : ∃ ss', mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss' := ⟨ss, hss⟩
  simp only [activeSlots, hex, ↓reduceDIte]
  have h1 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok (Classical.choose hex) :=
    Classical.choose_spec hex
  have h2 : Classical.choose hex = ss := Result.ok.injEq.mp (h1.symm.trans hss)
  rw [h2]

/-! ## Pure list helpers for `countP` and `minWake` -/

private theorem countP_set_false {α : Type} (p : α → Bool) (x : α) (hx : p x = false) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), p (l[i]'hi) = true →
      (l.set i x).countP p + 1 = l.countP p
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: xs, 0, _, hp => by
    simp only [List.set_cons_zero, List.countP_cons, hx, Bool.false_eq_true, ↓reduceIte,
      List.getElem_cons_zero] at hp ⊢
    simp only [hp, ↓reduceIte]
  | a :: xs, i + 1, hi, hp => by
    simp only [List.set_cons_succ, List.countP_cons]
    have ih := countP_set_false p x hx xs i (Nat.lt_of_succ_lt_succ hi) hp
    cases p a <;> simp <;> omega

private theorem take_set_of_lt {α : Type} (l : List α) (n i : Nat) (x : α) (h : i < n) :
    (l.set i x).take n = (l.take n).set i x := by
  induction l generalizing n i with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.set_cons_succ, List.take_succ_cons, List.cons.injEq, true_and]
        exact ih n i (Nat.lt_of_succ_lt_succ h)

private theorem minWake_gt_of_all (slots : List reasm.Slot) (t : Nat)
    (ht : t < U64.max)
    (hall : ∀ sl ∈ slots, sl.phase.isActive = true → t < slotWake sl.deadline) :
    t < minWake slots U64.max := by
  have haux : ∀ (l : List reasm.Slot) (acc : Nat),
      t < acc → (∀ sl ∈ l, sl.phase.isActive = true → t < slotWake sl.deadline) →
      t < minWake l acc := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons sl rest ih =>
      intro acc hacc hmem
      unfold minWake; simp only [List.foldl_cons]
      apply ih
      · split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hmem sl List.mem_cons_self hc.1
        · exact hacc
      · intro s hs; exact hmem s (List.mem_cons_of_mem _ hs)
  exact haux slots U64.max ht hall

private theorem minWake_exists_le (slots : List reasm.Slot) (t : Nat)
    (ht : t < U64.max) (hle : minWake slots U64.max ≤ t) :
    ∃ sl ∈ slots, sl.phase.isActive = true ∧ slotWake sl.deadline ≤ t := by
  by_contra hnone
  have hall : ∀ sl ∈ slots, sl.phase.isActive = true → t < slotWake sl.deadline := by
    intro sl hsl hact
    by_contra hng
    exact hnone ⟨sl, hsl, hact, Nat.le_of_not_lt hng⟩
  have hlt := minWake_gt_of_all slots t ht hall
  omega

private theorem reasm_step_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : β}
    (hx : x = ok a) (hf : f a = ok y) : (x >>= f) = ok y := by
  rw [hx, bind_tc_ok, hf]

/-! ## Single step of `Ip.expire_loop` -/

/-- From `q` to `q'` the records only gained owed messages at the back, each
of at most 1280 octets, the paths unchanged (what reassembly expiry does to
them: its Time Exceeded messages keep within the IPv6 minimum MTU, RFC 4443
2.4 (c), and the IPv4 ones quote a header and 64 bits, RFC 792). -/
def Grows (q q' : Whole.State) : Prop :=
  (∃ x, q'.owed = q.owed ++ x ∧ ∀ f ∈ x, f.bytes.length ≤ 1280) ∧ q'.paths = q.paths

theorem grows_refl (q : Whole.State) : Grows q q :=
  ⟨⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩, rfl⟩

theorem grows_trans {q0 q1 q2 : Whole.State} (h1 : Grows q0 q1) (h2 : Grows q1 q2) : Grows q0 q2 := by
  obtain ⟨⟨x1, hx1, hs1⟩, hp1⟩ := h1
  obtain ⟨⟨x2, hx2, hs2⟩, hp2⟩ := h2
  refine ⟨⟨x1 ++ x2, by rw [hx2, hx1, List.append_assoc], fun f hf => ?_⟩, hp2.trans hp1⟩
  rcases List.mem_append.mp hf with h | h
  · exact hs1 f h
  · exact hs2 f h

/-- Every reassembly of the table is due no earlier than `reasm.earliest`, which is below `U64.max`. -/
theorem earliest_le_first_timeout {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∀ kr ∈ q.reasm, s.reasm.earliest.val ≤ kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 ∧
      s.reasm.earliest.val < U64.max := by
  intro kr hkr
  obtain ⟨ss, bs, hss, hbs, hcnt_le, _⟩ := hinv.reasm.wf.memSlices
  obtain ⟨hearl, _, hqr_act⟩ := hinv.reasm.matchSlices ss bs hss hbs
  obtain ⟨i, hi, hilen, hact, hm⟩ := hqr_act kr.1 kr.2 hkr
  have hmem_take : (ss.val[i]'hilen) ∈ ss.val.take s.reasm.count.val := by
    have htl : i < (ss.val.take s.reasm.count.val).length := by
      rw [List.length_take]; simp only [Slice.length] at hcnt_le; omega
    have heq : (ss.val.take s.reasm.count.val)[i]'htl = ss.val[i]'hilen := List.getElem_take
    rw [← heq]
    exact List.getElem_mem htl
  have hle := minWake_le_mem _ _ hmem_take hact
  have hdl := hm.deadlineEq
  have hwake : slotWake (ss.val[i]'hilen).deadline ≤ (ss.val[i]'hilen).deadline.val := by
    unfold slotWake; split_ifs <;> omega
  have hwake_lt : slotWake (ss.val[i]'hilen).deadline < U64.max := by
    unfold slotWake
    split_ifs with h1
    · have : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
      omega
    · have h2 : (ss.val[i]'hilen).deadline.val ≤ U64.max := by scalar_tac
      omega
  rw [hearl]
  refine ⟨?_, by omega⟩
  have hkey : kr.1 = keyOf (ss.val[i]'hilen).key := hm.keyEq
  have hfirst : (ss.val[i]'hilen).deadline.val ≤ kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 := by
    rw [hdl]; exact Nat.min_le_right _ _
  omega

/-- One step of `Ip::expire`'s loop: `Ip::end_slot` when the slot at `atIdx` is past its deadline. -/
private theorem ip_expire_step {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (eff : U64) (atIdx : Usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (heff_ge : s.host.now.val ≤ eff.val)
    (hat : atIdx.val < s.reasm.count.val)
    (hscan : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
      ∀ j < atIdx.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true →
        eff.val < (ss.val[j]'hj).first.val + (ss.val[j]'hj).timeout_ms.val) :
    ∃ s1 q1, ∃ es : List Whole.Ev,
      (do
        let b ← reasm.Reassembly.expired mem s.reasm atIdx eff
        if b then Ip.end_slot mem s atIdx eff else ok s) = ok s1 ∧
      IpInv mem c e4 e6 g4 g6 s1 q1 ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
      s1.reasm.count = s.reasm.count ∧
      s1.host.want_wake = s.host.want_wake ∧
      s1.host.icmp.count = s.host.icmp.count ∧
      s1.host.now.val ≤ eff.val ∧
      (es = [] → s1 = s) ∧
      (es ≠ [] → s1.host.now.val = eff.val) ∧
      activeSlots mem s1 + es.length = activeSlots mem s ∧
      s1.host.icmp.len.val ≤ s.host.icmp.len.val + es.length ∧
      (∀ kr ∈ q1.reasm, kr ∈ q.reasm) ∧
      (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
        ∀ j < atIdx.val + 1, ∀ (hj : j < ss1.val.length),
          (ss1.val[j]'hj).phase.isActive = true →
          eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val) ∧
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1 ∧
      (∀ e ∈ es,
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some eff.val) ∧
      Grows q q1 := by
  obtain ⟨ss, bs, hvl, b, hss, hbs, hexp_ok, hb_iff, hb_true⟩ :=
    reasm_expired_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx eff hinv.reasm hat
  cases b with
  | false =>
    have hnot_exp : ¬ ((ss.val[atIdx.val]'hvl).phase.isActive = true ∧
        (ss.val[atIdx.val]'hvl).first.val + (ss.val[atIdx.val]'hvl).timeout_ms.val ≤ eff.val) := by
      intro h; have := hb_iff.mpr h; cases this
    refine ⟨s, q, [], by rw [hexp_ok, bind_ok]; rfl, hinv, hinv6, rfl, rfl, rfl, heff_ge,
      fun _ => rfl, fun h => absurd rfl h, by simp, by simp, fun _ hm => hm,
      fun ss1 hss1 j hj hjlen hact => ?_, .nil rfl, (fun _ h => nomatch h), grows_refl q⟩
    rw [hss, Result.ok.injEq] at hss1; subst hss1
    by_cases hlt_j : j < atIdx.val
    · exact hscan ss hss j hlt_j hjlen hact
    · have hjeq : j = atIdx.val := by omega
      subst hjeq
      by_contra hng
      exact hnot_exp ⟨hact, Nat.le_of_not_lt hng⟩
  | true =>
    obtain ⟨hsl_act, hsl_le⟩ := hb_iff.mp rfl
    obtain ⟨r_ent, hmem, hmatch, hexp_rfc, _⟩ := hb_true rfl
    have hunf : ¬ ∃ n z, Finished r_ent n z := hunfq _ hmem
    have hbind : ∀ s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe, Ip.end_slot mem s atIdx eff = ok s1 →
        (do
          let b ← reasm.Reassembly.expired mem s.reasm atIdx eff
          if b then Ip.end_slot mem s atIdx eff else ok s) = ok s1 := by
      intro s1 h1
      rw [hexp_ok, bind_ok]; simp only [↓reduceIte]; exact h1
    -- the slots after the freed slot `atIdx` is `Free`
    have hscan_after : ∀ (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
        (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
          ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) →
        ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
          ∀ j < atIdx.val + 1, ∀ (hj : j < ss1.val.length),
            (ss1.val[j]'hj).phase.isActive = true →
            eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val := by
      intro s1 hslots ss1 hss1 j hj hjlen hact
      have hv := hslots ss1 hss1
      by_cases hjeq : j = atIdx.val
      · subst hjeq
        have hfr : (ss1.val[atIdx.val]'hjlen).phase = .Free := by
          simp only [hv, List.getElem_set_self]
        rw [hfr] at hact; cases hact
      · have hjlt : j < atIdx.val := by omega
        have hjlen0 : j < ss.val.length := by
          have := congrArg List.length hv; simp only [List.length_set] at this; omega
        have hsame : ss1.val[j]'hjlen = ss.val[j]'hjlen0 := by
          simp only [hv, List.getElem_set_ne (Ne.symm hjeq)]
        rw [hsame] at hact ⊢
        exact hscan ss hss j hjlt hjlen0 hact
    have hact_dec : ∀ (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe), s1.reasm.count = s.reasm.count →
        ReasmWf mem s1.reasm →
        (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
          ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) →
        activeSlots mem s1 + 1 = activeSlots mem s := by
      intro s1 hcnt1 hwf1 hslots
      obtain ⟨ss1, bs1, hss1, hbs1, _⟩ := hwf1.memSlices
      have hss1_val := hslots ss1 hss1
      obtain ⟨ss0, bs0, hss0, hbs0, hcnt_le, _⟩ := hinv.reasm.wf.memSlices
      rw [hss, Result.ok.injEq] at hss0; subst hss0
      rw [activeSlots_eq mem s1 ss1 hss1, activeSlots_eq mem s ss hss, hcnt1, hss1_val, take_set_of_lt _ _ _ _ hat]
      have hlen_t : atIdx.val < (ss.val.take s.reasm.count.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hcnt_le; omega
      have hget_t : (ss.val.take s.reasm.count.val)[atIdx.val]'hlen_t = ss.val[atIdx.val]'hvl := by
        rw [List.getElem_take]
      exact countP_set_false (fun x : reasm.Slot => x.phase.isActive)
        { ss.val[atIdx.val]'hvl with phase := .Free } rfl (ss.val.take s.reasm.count.val) atIdx.val hlen_t
        (by rw [hget_t]; exact hsl_act)
    cases hv : (ss.val[atIdx.val]'hvl).key.version with
    | V4 =>
      obtain ⟨h1, r1, owe, hend, hstep, hinv1, hcnt1, _, _, hnow1, _, hww1, hcnt_h1, hlen_h1, hsz_owe, hslots1⟩ :=
        end_slot4_spec mem c e4 e6 g4 g6 s q hinv atIdx eff heff_ge hat ss bs hss hbs hvl hsl_act hv r_ent hmem
          hmatch hunf hexp_rfc
      refine ⟨⟨h1, r1⟩, _, [.expireReasm4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe], hbind _ hend,
        hinv1, reasmV6Inv_filter hinv6 _, hcnt1, hww1, hcnt_h1, (by simp [hnow1]), (fun h => by cases h),
        (fun _ => by simp [hnow1]), hact_dec ⟨h1, r1⟩ hcnt1 hinv1.reasm.wf hslots1, hlen_h1,
        (fun kr hkr => (List.mem_filter.mp hkr).1), hscan_after ⟨h1, r1⟩ hslots1,
        Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil (init := (· = q)) rfl) hstep,
        (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
        ⟨⟨owe, rfl, hsz_owe⟩, rfl⟩⟩
    | V6 =>
      obtain ⟨h1, r1, owe, hend, hstep, hinv1, hcnt1, _, _, hcore1, hlen_h1, hsz_owe, hslots1⟩ :=
        end_slot6_spec mem c e4 e6 g4 g6 s q hinv hinv6 atIdx eff heff_ge hat ss bs hss hbs hvl hsl_act hv r_ent hmem
          hmatch hunf hexp_rfc
      rcases hcore1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnow1, _, hww1, _, _, hcnt_h1⟩
      refine ⟨⟨h1, r1⟩, _, [.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe], hbind _ hend,
        hinv1, reasmV6Inv_filter hinv6 _, hcnt1, hww1, hcnt_h1, (by simp [hnow1]), (fun h => by cases h),
        (fun _ => by simp [hnow1]), hact_dec ⟨h1, r1⟩ hcnt1 hinv1.reasm.wf hslots1, hlen_h1,
        (fun kr hkr => (List.mem_filter.mp hkr).1), hscan_after ⟨h1, r1⟩ hslots1,
        Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil (init := (· = q)) rfl) hstep,
        (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩),
        ⟨⟨owe.toList, rfl, fun f hf => hsz_owe f (by cases owe <;> simp_all)⟩, rfl⟩⟩

/-! ## `Ip.expire_loop`, `Ip.expire`, and `Ip.prepare` -/

/-- A run from `q0` to `q1` followed by a run from `q1` is a run from `q0`. -/
theorem runs_append {α β : Type} {S : α → β → α → Prop} {q0 q1 q2 : α} {es1 es2 : List β}
    (h1 : Machines.Rfc.Runs (· = q0) S es1 q1) (h2 : Machines.Rfc.Runs (· = q1) S es2 q2) :
    Machines.Rfc.Runs (· = q0) S (es1 ++ es2) q2 := by
  induction h2 with
  | nil h => subst h; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact .snoc ih hstep

/-- Exact 40-tuple representation returned by `Ip.expire_loop`. -/
private def ipTuple {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type} (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) :=
  (s.host, s.reasm.memory, s.reasm.slots, s.reasm.count, s.reasm.data_max, s.reasm.holding, s.reasm.earliest)

private theorem runs_nil_eq {α β : Type} {S : α → β → α → Prop} {q q1 : α} {es : List β}
    (h : Machines.Rfc.Runs (· = q) S es q1) (hnil : es = []) : q1 = q := by
  revert hnil
  induction h with
  | nil h0 => intro _; exact h0
  | snoc _ _ _ => intro hn; simp at hn

private theorem ip_expire_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (eff : U64) :
    ∀ (fuel : Nat) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (atIdx : Usize),
      s.reasm.count.val - atIdx.val ≤ fuel →
      atIdx.val ≤ s.reasm.count.val →
      IpInv mem c e4 e6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm →
      (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      s.host.now.val ≤ eff.val →
      (∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
        ∀ j < atIdx.val, ∀ (hj : j < ss.val.length),
          (ss.val[j]'hj).phase.isActive = true →
          eff.val < (ss.val[j]'hj).first.val + (ss.val[j]'hj).timeout_ms.val) →
      ∃ s1 q1, ∃ es : List Whole.Ev,
        Ip.expire_loop mem s eff atIdx = ok (ipTuple s1) ∧
        IpInv mem c e4 e6 g4 g6 s1 q1 ∧
        ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
        s1.host.want_wake = s.host.want_wake ∧
        s1.host.icmp.count = s.host.icmp.count ∧
        (es = [] → s1 = s) ∧
        (es ≠ [] → s1.host.now.val = eff.val) ∧
        activeSlots mem s1 + es.length = activeSlots mem s ∧
        s1.host.icmp.len.val ≤ s.host.icmp.len.val + es.length ∧
        (∀ kr ∈ q1.reasm, kr ∈ q.reasm) ∧
        (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
          ∀ j < s1.reasm.count.val, ∀ (hj : j < ss1.val.length),
            (ss1.val[j]'hj).phase.isActive = true →
            eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val) ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1 ∧
        (∀ e ∈ es,
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some eff.val) ∧
        Grows q q1
  | 0, s, q, atIdx, hfuel, hat_le, hinv, hinv6, hunfq, heff_ge, hscan => by
    have hat_eq : atIdx.val = s.reasm.count.val := by omega
    have hcond_f : ¬ (atIdx < s.reasm.count) := by scalar_tac
    refine ⟨s, q, [], by rw [Ip.expire_loop]; simp only [hcond_f, ↓reduceIte]; rfl,
      hinv, hinv6, rfl, rfl, fun _ => rfl, fun h => absurd rfl h, by simp, by simp,
      fun _ hm => hm, fun ss1 hss1 j hj hjlen hact => hscan ss1 hss1 j (by omega) hjlen hact, .nil rfl,
      (fun _ h => nomatch h), grows_refl q⟩
  | fuel + 1, s, q, atIdx, hfuel, hat_le, hinv, hinv6, hunfq, heff_ge, hscan => by
    by_cases hcond : atIdx < s.reasm.count
    · have hat_lt : atIdx.val < s.reasm.count.val := by scalar_tac
      obtain ⟨s1, q1, es1, hstep_ok, hinv1, hinv6_1, hcnt1, hww1, hcnt_h1, hnow1_le,
        hstep_nil, hnow1_cons, hact1, hlen1, hsub1, hscan1, hruns1, hio1, hgrow1⟩ :=
        ip_expire_step mem c e4 e6 g4 g6 s q eff atIdx hinv hinv6 hunfq heff_ge hat_lt hscan
      obtain ⟨at1, hat1_ok, hat1_val⟩ := ok_of_spec
        (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
      have hat1_v : at1.val = atIdx.val + 1 := by
        have h1v : (1#usize : Usize).val = 1 := rfl
        rw [hat1_val, h1v]
      obtain ⟨s2, q2, es2, hloop2, hinv2, hinv6_2, hww2, hcnt2, hnil2, hcons2, hact2, hlen2, hsub2, hscan2, hruns2, hio2, hgrow2⟩ :=
        ip_expire_loop_spec mem c e4 e6 g4 g6 eff fuel s1 q1 at1
          (by rw [hcnt1, hat1_v]; omega) (by rw [hcnt1, hat1_v]; omega)
          hinv1 hinv6_1 (fun e he => hunfq e (hsub1 e he)) hnow1_le (by rw [hat1_v]; exact hscan1)
      have hrun_full : Ip.expire_loop mem s eff atIdx = ok (ipTuple s2) := by
        obtain ⟨ssx, bsx, hvlx, bx, hssx, hbsx, hexp_okx, _⟩ :=
          reasm_expired_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx eff hinv.reasm hat_lt
        rw [Ip.expire_loop]
        simp only [hcond, ↓reduceIte, hexp_okx, bind_ok]
        rw [hexp_okx, bind_ok] at hstep_ok
        cases bx with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hstep_ok ⊢
          rw [Result.ok.injEq] at hstep_ok
          subst hstep_ok
          rw [hat1_ok, bind_ok]; exact hloop2
        | true =>
          simp only [↓reduceIte] at hstep_ok ⊢
          rw [hstep_ok, bind_ok, hat1_ok, bind_ok]; exact hloop2
      refine ⟨s2, q2, es1 ++ es2, hrun_full, hinv2, hinv6_2,
        hww2.trans hww1, hcnt2.trans hcnt_h1,
        fun hnil => ?_, fun hne => ?_,
        by simp only [List.length_append]; omega,
        by simp only [List.length_append]; omega,
        fun kr hkr => hsub1 kr (hsub2 kr hkr),
        hscan2, runs_append hruns1 hruns2,
        (fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · exact hio1 e h1
          · exact hio2 e h2), grows_trans hgrow1 hgrow2⟩
      · obtain ⟨hn1, hn2⟩ := List.append_eq_nil_iff.mp hnil
        exact (hnil2 hn2).trans (hstep_nil hn1)
      · by_cases hn2 : es2 = []
        · have hn1 : es1 ≠ [] := fun h => hne (by simp [h, hn2])
          rw [hnil2 hn2]; exact hnow1_cons hn1
        · exact hcons2 hn2
    · have hat_eq : atIdx.val = s.reasm.count.val := by scalar_tac
      refine ⟨s, q, [], by rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]; rfl,
        hinv, hinv6, rfl, rfl, fun _ => rfl, fun h => absurd rfl h, by simp, by simp,
        fun _ hm => hm, fun ss1 hss1 j hj hjlen hact => hscan ss1 hss1 j (by omega) hjlen hact, .nil rfl,
        (fun _ h => nomatch h), grows_refl q⟩

/-- Full specification of `Ip.expire`: the reassemblies past their deadline end, whatever the ICMP queue
holds, and every one that remains is not yet due. -/
theorem ip_expire_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) (eff : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (heff_ge : s.host.now.val ≤ eff.val) :
    ∃ s1 q1, ∃ es : List Whole.Ev,
      Ip.expire mem s eff = ok s1 ∧
      IpInv mem c e4 e6 g4 g6 s1 q1 ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
      s1.host.want_wake = s.host.want_wake ∧
      s1.host.icmp.count = s.host.icmp.count ∧
      (es = [] → s1 = s) ∧
      (es ≠ [] → s1.host.now.val = eff.val) ∧
      activeSlots mem s1 + es.length = activeSlots mem s ∧
      s1.host.icmp.len.val ≤ s.host.icmp.len.val + es.length ∧
      (∀ kr ∈ q1.reasm, kr ∈ q.reasm) ∧
      (eff.val < U64.max - 1 → eff.val < s1.reasm.earliest.val) ∧
      (s.reasm.earliest.val ≤ eff.val → eff.val < U64.max →
        (∀ kr ∈ q.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
        activeSlots mem s1 < activeSlots mem s) ∧
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1 ∧
      (∀ e ∈ es,
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some eff.val) ∧
      (∀ kr ∈ q1.reasm, eff.val < kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1) ∧
      Grows q q1 := by
  obtain ⟨s1, q1, es, hloop, hinv1, hinv6_1, hww1, hcnt1, hnil1, hcons1, hact1, hlen1, hsub1, hscan1, hruns1, hio1, hgrow1⟩ :=
    ip_expire_loop_spec mem c e4 e6 g4 g6 eff s.reasm.count.val s q 0#usize
      (by simp) (by simp) hinv hinv6 hunfq heff_ge (fun _ _ j hj => by simp at hj)
  have hexp_ok : Ip.expire mem s eff = ok s1 := by
    unfold Ip.expire
    rw [hloop, bind_ok]
    rfl
  -- every reassembly that remains is not yet due
  have hndue : ∀ kr ∈ q1.reasm, eff.val < kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 := by
    intro kr hkr
    obtain ⟨ss1, bs1, hss1, hbs1, _⟩ := hinv1.reasm.wf.memSlices
    obtain ⟨_, _, hqr_act⟩ := hinv1.reasm.matchSlices ss1 bs1 hss1 hbs1
    obtain ⟨i, hi, hilen, hact, hm⟩ := hqr_act kr.1 kr.2 hkr
    have := hscan1 ss1 hss1 i hi hilen hact
    rw [hm.firstEq, hm.timeoutEq] at this
    exact this
  refine ⟨s1, q1, es, hexp_ok, hinv1, hinv6_1, hww1, hcnt1, hnil1, hcons1, hact1, hlen1, hsub1,
    ?_, ?_, hruns1, hio1, hndue, hgrow1⟩
  · intro hlt_m1
    obtain ⟨ss1, bs1, hss1, hbs1, hcnt1_le, _, _, _, _⟩ := hinv1.reasm.wf.memSlices
    have hearl1 := (hinv1.reasm.matchSlices ss1 bs1 hss1 hbs1).1
    rw [hearl1]
    apply minWake_gt_of_all _ _ (by omega)
    intro sl hsl hact
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
    rw [List.length_take] at hj
    have hjc : j < s1.reasm.count.val := by omega
    have hjlen : j < ss1.val.length := by simp only [Slice.length] at hcnt1_le; omega
    rw [List.getElem_take] at hact ⊢
    obtain ⟨r_ent, hmem, hmatch⟩ := (hinv1.reasm.matchSlices ss1 bs1 hss1 hbs1).2.1 j hjc hjlen hact
    have hlt := hscan1 ss1 hss1 j hjc hjlen hact
    rw [hmatch.firstEq, hmatch.timeoutEq] at hlt
    have hdl := hmatch.deadlineEq
    unfold slotWake
    by_cases hdm : (ss1.val[j]'hjlen).deadline.val < U64.max
    · have hne : (ss1.val[j]'hjlen).deadline.val ≠ U64.max := by omega
      simp only [hne, ↓reduceIte]
      rw [hdl] at hdm ⊢
      have : (min U64.max (r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss1.val[j]'hjlen).key))) =
          r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss1.val[j]'hjlen).key) := by
        rw [Nat.min_def]; split_ifs with h <;> omega
      rw [this]; omega
    · have hle : (ss1.val[j]'hjlen).deadline.val ≤ U64.max := by scalar_tac
      have heq : (ss1.val[j]'hjlen).deadline.val = U64.max := by omega
      simp only [heq, ↓reduceIte]; omega
  · intro hearl_le heff_lt hdl_lt
    by_cases hne : es ≠ []
    · have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
      omega
    · exfalso
      have hnil : es = [] := Classical.not_not.mp hne
      have hs1_eq : s1 = s := hnil1 hnil
      have hq1 : q1 = q := runs_nil_eq hruns1 hnil
      subst hq1
      subst s1
      -- nothing ended, so the loop saw every slot in order: a slot due at `earliest` would have ended
      obtain ⟨ss, bs, hss, hbs, hcnt_le, _, _, _, _⟩ := hinv.reasm.wf.memSlices
      obtain ⟨hearl, hslotToSpec, _⟩ := hinv.reasm.matchSlices ss bs hss hbs
      rw [hearl] at hearl_le
      have hlt_max : eff.val < U64.max := heff_lt
      obtain ⟨sl, hsl, hact, hsw_le⟩ := minWake_exists_le _ eff.val hlt_max hearl_le
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
      rw [List.length_take] at hj
      have hjc : j < s.reasm.count.val := by omega
      have hjlen : j < ss.val.length := by simp only [Slice.length] at hcnt_le; omega
      rw [List.getElem_take] at hact hsw_le
      obtain ⟨r_ent, hmem, hmatch⟩ := hslotToSpec j hjc hjlen hact
      have hlt' : r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[j]'hjlen).key) < U64.max :=
        hdl_lt (keyOf (ss.val[j]'hjlen).key, r_ent) hmem
      have hdl_eq : (ss.val[j]'hjlen).deadline.val =
          r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[j]'hjlen).key) := by
        rw [hmatch.deadlineEq]; exact Nat.min_eq_right (Nat.le_of_lt hlt')
      have hne_max : (ss.val[j]'hjlen).deadline.val ≠ U64.max := by omega
      unfold slotWake at hsw_le
      simp only [hne_max, ↓reduceIte] at hsw_le
      have hgt : eff.val < r_ent.first + timeout (hostOf c e4 e6 g4 g6) (keyOf (ss.val[j]'hjlen).key) :=
        hndue (keyOf (ss.val[j]'hjlen).key, r_ent) hmem
      omega

/-- Progress weight of `host.want_wake`: `2` when freshly armed (`0`), `1` when
scheduled (`1..U64.max-1`), `0` when idle (`U64.max`). -/
def wantWeight (w : U64) : Nat :=
  if w = 0#u64 then 2 else if w = core.num.U64.MAX then 0 else 1

/-- Combined well-founded progress rank for `MeetsRfc.progress`. -/
noncomputable def ipRank {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Nat :=
  2 * activeSlots mem s + wantWeight s.host.want_wake

/-- Per-instant burst measure for `MeetsRfc.progress` (`emit`/`unsent`). -/
noncomputable def ipBurst {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Nat :=
  2 * activeSlots mem s + s.host.icmp.len.val

end IpLayerExpire
