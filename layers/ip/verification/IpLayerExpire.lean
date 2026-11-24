import IpLayerV4
import IpLayerV6

/-! # Reassembly expiration (`Ip.expire`) and progress measures

Proves:
* `activeSlots`: active reassembly slot count (strictly decreasing on each expired slot);
* `ip_expire_spec`: full refinement of `Ip.expire` against `Whole.Step.expireReasm4` and
  `Whole.Step.expireReasm6`, preserving `IpInv`, `ReasmV6Inv`, `s.reasm.holding = s.reasm.count`,
  `q1.reasm ⊆ q.reasm`, `Grows` (expiry only owes more), and tracking exact
  `activeSlots` / `icmp.len` progress;
* `wantWeight`, `ipRank`, `ipBurst`: the measures `MeetsRfc.progress` uses. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerExpire

/-- Number of active (`Gathering` or `Abandoned`) reassembly slots in `s`. -/
noncomputable def activeSlots {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Nat :=
  open Classical in
  if h : ∃ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss then
    ((Classical.choose h).val.take s.reasm.count.val).countP (fun sl => sl.phase.isActive)
  else 0

private theorem activeSlots_eq {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (ss : Slice reasm.Slot)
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

/-! ## Single step of `Ip.expire_loop` -/

private theorem ip_expire_step {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (eff : U64) (atIdx : Usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (heff_ge : s.host.now.val ≤ eff.val)
    (hat : atIdx.val < s.reasm.count.val)
    (hroom : s.host.icmp.len.val < s.host.icmp.count.val)
    (hscan : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
      ∀ j < atIdx.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).deadline.val < U64.max →
        eff.val < (ss.val[j]'hj).deadline.val) :
    ∃ h1 r1 q1, ∃ es : List Whole.Ev,
      (do
        let b ← reasm.Reassembly.expired mem s.reasm atIdx eff
        if b then do
          let slot ← reasm.Reassembly.slot mem s.reasm atIdx
          let b1 ← match slot.phase with
            | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false
          let h1 ← if b1 && (slot.head > 0#usize) then
              match slot.key.version with
              | .V4 => v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff
              | .V6 => v6.timed_out mem { s.host with now := eff } s.reasm atIdx eff
            else ok { s.host with now := eff }
          let r1 ← reasm.Reassembly.free mem s.reasm atIdx
          ok (h1, r1)
        else ok (s.host, s.reasm)) = ok (h1, r1) ∧
      IpInv mem c e4 e6 g4 g6 { host := h1, reasm := r1 } q1 ∧
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm ∧
      r1.count = s.reasm.count ∧
      h1.want_wake = s.host.want_wake ∧
      h1.icmp.count = s.host.icmp.count ∧
      h1.now.val ≤ eff.val ∧
      (es = [] → h1 = s.host ∧ r1 = s.reasm) ∧
      (es ≠ [] → h1.now.val = eff.val) ∧
      activeSlots mem { host := h1, reasm := r1 } + es.length = activeSlots mem s ∧
      h1.icmp.len.val ≤ s.host.icmp.len.val + es.length ∧
      (∀ kr ∈ q1.reasm, kr ∈ q.reasm) ∧
      (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
        ∀ j < atIdx.val + 1, ∀ (hj : j < ss1.val.length),
          (ss1.val[j]'hj).phase.isActive = true → (ss1.val[j]'hj).deadline.val < U64.max →
          eff.val < (ss1.val[j]'hj).deadline.val) ∧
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
        (ss.val[atIdx.val]'hvl).deadline.val < U64.max ∧
        (ss.val[atIdx.val]'hvl).deadline.val ≤ eff.val) := by
      intro h; have := hb_iff.mpr h; cases this
    refine ⟨s.host, s.reasm, q, [], by rw [hexp_ok, bind_ok]; rfl,
      hinv, hinv6, rfl, rfl, rfl, heff_ge,
      fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h, by simp, by simp, fun _ hm => hm,
      fun ss1 hss1 j hj hjlen hact hlt => ?_, .nil rfl, (fun _ h => nomatch h), grows_refl q⟩
    rw [hss, Result.ok.injEq] at hss1; subst hss1
    by_cases hlt_j : j < atIdx.val
    · exact hscan ss hss j hlt_j hjlen hact hlt
    · have hjeq : j = atIdx.val := by omega
      subst hjeq
      by_contra hng
      exact hnot_exp ⟨hact, hlt, Nat.le_of_not_lt hng⟩
  | true =>
    obtain ⟨hsl_act, hsl_lt_max, hsl_le_eff⟩ := hb_iff.mp rfl
    obtain ⟨r_ent, hmem, hmatch, hexp_rfc, _⟩ := hb_true rfl
    let sl := ss.val[atIdx.val]'hvl
    let k := keyOf sl.key
    let qr' := q.reasm.filter (fun p => decide (p.1 ≠ k))
    obtain ⟨hvl_slot, hslot_ok⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
    have hsl_slot_eq : ss.val[atIdx.val]'hvl_slot = sl := rfl
    rw [hsl_slot_eq] at hslot_ok
    have hinv_eff : IpInv mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q :=
      ipInv_with_now hinv eff heff_ge
    obtain ⟨ss0, bs0, hss0, hbs0, hcnt_le, hblen, hswfs, hheld_m, huniq⟩ := hinv.reasm.wf.memSlices
    rw [hss, Result.ok.injEq] at hss0; subst hss0
    rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
    have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
      intro heq
      have hh : sl.phase = .Held := (hheld_m atIdx.val hat).mpr heq.symm
      change sl.phase.isActive = true at hsl_act
      rw [hh] at hsl_act; cases hsl_act
    obtain ⟨hvl_f, r1, hfree_ok, hrinv1, hcnt1, hdm1, hhold1⟩ :=
      reasm_free_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx hinv.reasm hat hhold_ne ss hss
    have hqr'_eq : (if (ss.val[atIdx.val]'hvl_f).phase.isActive then
        q.reasm.filter (fun e => decide (e.1 ≠ keyOf (ss.val[atIdx.val]'hvl_f).key)) else q.reasm) = qr' := by
      have : ss.val[atIdx.val]'hvl_f = sl := rfl
      rw [this, hsl_act]; rfl
    rw [hqr'_eq] at hrinv1
    -- Extract exact updated slot slice via `reasm_free_wf_spec` for `activeSlots` and `hscan`
    obtain ⟨r1', hfree_ok', hwf1', _, _, _, hfree_slices⟩ :=
      reasm_free_wf_spec mem s.reasm atIdx hinv.reasm.wf.laws hinv.reasm.wf.dataMaxBound
        hinv.reasm.wf.dataMaxAligned hinv.reasm.wf.holdingBound hat hhold_ne
        ⟨ss, bs, hss, hbs, hcnt_le, hblen, hswfs, fun i hi _ => hheld_m i hi, huniq⟩
    rw [hfree_ok, Result.ok.injEq] at hfree_ok'; subst hfree_ok'
    obtain ⟨ss1, bs1, hss1, hbs1, _⟩ := hwf1'.memSlices
    obtain ⟨_, hss1_len, _, hss1_set, _⟩ := hfree_slices ss bs ss1 bs1 hss hbs hss1 hbs1
    have hss1_val : ss1.val = ss.val.set atIdx.val { sl with phase := .Free } := hss1_set hvl
    have hact_dec : activeSlots mem { host := s.host, reasm := r1 } + 1 = activeSlots mem s := by
      rw [activeSlots_eq mem { host := s.host, reasm := r1 } ss1 hss1,
          activeSlots_eq mem s ss hss, hcnt1, hss1_val, take_set_of_lt _ _ _ _ hat]
      have hlen_t : atIdx.val < (ss.val.take s.reasm.count.val).length := by
        rw [List.length_take]; simp only [Slice.length] at hcnt_le; omega
      have hget_t : (ss.val.take s.reasm.count.val)[atIdx.val]'hlen_t = sl := by
        rw [List.getElem_take]
      exact countP_set_false (fun x : reasm.Slot => x.phase.isActive) { sl with phase := .Free }
        rfl (ss.val.take s.reasm.count.val) atIdx.val hlen_t (by rw [hget_t]; exact hsl_act)
    have hscan1 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ssx →
        ∀ j < atIdx.val + 1, ∀ (hj : j < ssx.val.length),
          (ssx.val[j]'hj).phase.isActive = true → (ssx.val[j]'hj).deadline.val < U64.max →
          eff.val < (ssx.val[j]'hj).deadline.val := by
      intro ssx hssx j hj hjlen hact hlt
      rw [hss1, Result.ok.injEq] at hssx; subst hssx
      by_cases hjeq : j = atIdx.val
      · subst hjeq
        have hfr : (ss1.val[atIdx.val]'hjlen).phase = .Free := by
          simp only [hss1_val, List.getElem_set_self]
        rw [hfr] at hact; cases hact
      · have hjlt : j < atIdx.val := by omega
        have hjlen0 : j < ss.val.length := by simp only [Slice.length] at hss1_len; omega
        have hsame : ss1.val[j]'hjlen = ss.val[j]'hjlen0 := by
          simp only [hss1_val, List.getElem_set_ne (Ne.symm hjeq)]
        rw [hsame] at hact hlt ⊢
        exact hscan ss hss j hjlt hjlen0 hact hlt
    have hinv6' : ReasmV6Inv (hostOf c e4 e6 g4 g6) qr' := reasmV6Inv_filter hinv6 _
    -- Dispatch host update + RFC step depending on `(Gathering ∧ head > 0)` and version
    let b1 : Bool := match sl.phase with | .Free => false | .Gathering => true | .Abandoned => false | .Held => false
    have hb1_ok : (match sl.phase with
        | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false) = ok b1 := by
      dsimp only [b1]; cases sl.phase <;> rfl
    -- Helper to combine updated `h1` with freed `r1` into `IpInv`
    have hmk_inv : ∀ (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb) (q_mid : Whole.State),
        IpInv mem c e4 e6 g4 g6 { s with host := h1 } q_mid →
        q_mid.reasm = q.reasm →
        IpInv mem c e4 e6 g4 g6 { host := h1, reasm := r1 } { q_mid with reasm := qr' } := by
      intro h1 q_mid hm hqm
      exact
        { memLaws := hm.memLaws, cfgEq := hm.cfgEq, cfgOk := hm.cfgOk, pmax := hm.pmax,
          addr4 := hm.addr4, addr6 := hm.addr6, groups4 := hm.groups4, groups6 := hm.groups6,
          last4 := hm.last4, last4Redir := hm.last4Redir, last6 := hm.last6,
          reasm := hrinv1,
          reasmV4Ok := fun k0 r0 hm0 hv40 =>
            hm.reasmV4Ok k0 r0 (by rw [hqm]; exact (List.mem_filter.mp hm0).1) hv40,
          owed := hm.owed, icmpCountHalf := hm.icmpCountHalf, icmpSize := hm.icmpSize,
          owedOk := hm.owedOk, limit := hm.limit, limit4 := hm.limit4, limitNow := hm.limitNow,
          paths := hm.paths, sent4Atomic := hm.sent4Atomic, noIpsec := hm.noIpsec, heldNone := hm.heldNone, defaults := hm.defaults, pmtu := hm.pmtu }
    by_cases hsend : (b1 && (sl.head > 0#usize)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hsend
      obtain ⟨hb1_t, hhd_pos⟩ := hsend
      have hgath : sl.phase = .Gathering := by
        cases hp : sl.phase with
        | Gathering => rfl
        | Free => simp [b1, hp] at hb1_t
        | Abandoned => simp [b1, hp] at hb1_t
        | Held => simp [b1, hp] at hb1_t
      have hhd_pos_n : 0 < sl.head.val := by scalar_tac
      cases hv : sl.key.version with
      | V4 =>
        obtain ⟨h1, owe, hto_ok, hstep, hinv_m, _, hnow1, hww1, hcnt_h1, hlen_h1, hsz_owe⟩ :=
          v4_timed_out_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q
            hinv_eff hroom atIdx eff eff.val hat ss bs hss hbs hvl hgath hhd_pos_n hv k r_ent hmem hmatch hexp_rfc
        let q1 : Whole.State := { q with owed := q.owed ++ owe, reasm := qr' }
        have hinv1 := hmk_inv h1 { q with owed := q.owed ++ owe } hinv_m rfl
        refine ⟨h1, r1, q1, [.expireReasm4 eff.val k owe], ?_, hinv1, hinv6', hcnt1,
          hww1, hcnt_h1, (by simp [hnow1]), (fun h => by cases h), (fun _ => by simp [hnow1]),
          hact_dec, hlen_h1, (fun kr hkr => (List.mem_filter.mp hkr).1),
          hscan1, Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil (init := (· = q)) rfl) hstep,
          (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩), ⟨⟨owe, rfl, hsz_owe⟩, rfl⟩⟩
        refine reasm_step_bind hexp_ok ?_; simp only [↓reduceIte]
        refine reasm_step_bind hslot_ok ?_; refine reasm_step_bind hb1_ok ?_
        have hcond_t : (b1 && (sl.head > 0#usize)) = true := by simp [hb1_t, hhd_pos]
        simp only [hcond_t, ↓reduceIte, hv]
        exact reasm_step_bind hto_ok (reasm_step_bind hfree_ok rfl)
      | V6 =>
        obtain ⟨h1, owe, hto_ok, hstep, hinv_m, hcore1, hlen_h1, hsz_owe⟩ :=
          v6_timed_out_spec mem c e4 e6 g4 g6 { s with host := { s.host with now := eff } } q
            hinv_eff hinv6 atIdx eff rfl hat ss bs hss hbs hvl hgath hhd_pos_n hv k r_ent hmem hmatch hexp_rfc
        let q1 : Whole.State :=
          { q.owe q.paths owe with reasm := qr', errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList }
        have hinv1 := hmk_inv h1 { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => eff.val)).toList } hinv_m rfl
        rcases hcore1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnow1, _, hww1, _, hcnt_h1⟩
        refine ⟨h1, r1, q1, [.expireReasm6 eff.val k owe], ?_, hinv1, hinv6', hcnt1,
          hww1, hcnt_h1, (by simp [hnow1]), (fun h => by cases h), (fun _ => by simp [hnow1]),
          hact_dec, hlen_h1, (fun kr hkr => (List.mem_filter.mp hkr).1),
          hscan1, Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil (init := (· = q)) rfl) hstep,
          (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩), ⟨⟨owe.toList, rfl, fun f hf => hsz_owe f (by cases owe <;> simp_all)⟩, rfl⟩⟩
        refine reasm_step_bind hexp_ok ?_; simp only [↓reduceIte]
        refine reasm_step_bind hslot_ok ?_; refine reasm_step_bind hb1_ok ?_
        have hcond_t : (b1 && (sl.head > 0#usize)) = true := by simp [hb1_t, hhd_pos]
        simp only [hcond_t, ↓reduceIte, hv]
        exact reasm_step_bind hto_ok (reasm_step_bind hfree_ok rfl)
    · -- Either `sl.phase = .Abandoned` or `sl.head = 0#usize`: silent expiry with `owe = []` / `none`!
      have hcond_f : (b1 && (sl.head > 0#usize)) = false := Bool.eq_false_iff.mpr hsend
      have hab_or_z0 : r_ent.zero = none ∨ r_ent.abandoned = true := by
        cases hp : sl.phase with
        | Free => rw [hp] at hsl_act; cases hsl_act
        | Held => rw [hp] at hsl_act; cases hsl_act
        | Abandoned =>
          rcases hmatch.phaseMatch with ⟨hg, _⟩ | ⟨_, hab⟩
          · rw [hp] at hg; cases hg
          · exact Or.inr hab
        | Gathering =>
          have hb1_t : b1 = true := by dsimp only [b1]; rw [hp]
          have hhd0 : sl.head.val = 0 := by
            simp only [hb1_t, Bool.true_and, decide_eq_false_iff_not] at hcond_f
            scalar_tac
          exact Or.inl ((hmatch.gathering hp).2.2.2.2.2.2.2.1.mp hhd0)
      let h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with now := eff }
      let q1 : Whole.State := { q with reasm := qr' }
      have hinv1 := hmk_inv h1 q hinv_eff rfl
      have hrun_step : (do
          let b ← reasm.Reassembly.expired mem s.reasm atIdx eff
          if b then do
            let slot ← reasm.Reassembly.slot mem s.reasm atIdx
            let b1 ← match slot.phase with
              | .Free => ok false | .Gathering => ok true | .Abandoned => ok false | .Held => ok false
            let h1 ← if b1 && (slot.head > 0#usize) then
                match slot.key.version with
                | .V4 => v4.timed_out mem { s.host with now := eff } s.reasm atIdx eff
                | .V6 => v6.timed_out mem { s.host with now := eff } s.reasm atIdx eff
              else ok { s.host with now := eff }
            let r1 ← reasm.Reassembly.free mem s.reasm atIdx
            ok (h1, r1)
          else ok (s.host, s.reasm)) = ok (h1, r1) := by
        refine reasm_step_bind hexp_ok ?_; simp only [↓reduceIte]
        refine reasm_step_bind hslot_ok ?_; refine reasm_step_bind hb1_ok ?_
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, bind_ok]
        exact reasm_step_bind hfree_ok rfl
      cases hv : sl.key.version with
      | V4 =>
        have hk4 : ∃ sv dv pv iv, k = .v4 sv dv pv iv := by
          dsimp only [k]; unfold keyOf; rw [hv]; exact ⟨_, _, _, _, rfl⟩
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm4 eff.val k []) q1 :=
          ⟨r_ent, hmem, hk4, hexp_rfc, Or.inl ⟨rfl, hab_or_z0.imp id Or.inl⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [q1, qr', hhn]⟩
        exact ⟨h1, r1, q1, [.expireReasm4 eff.val k []], hrun_step, hinv1, hinv6', hcnt1,
          rfl, rfl, le_refl _, (fun h => by cases h), (fun _ => rfl),
          hact_dec, (by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega),
          (fun kr hkr => (List.mem_filter.mp hkr).1), hscan1,
          Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil (init := (· = q)) rfl) hstep,
          (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩), ⟨⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩, rfl⟩⟩
      | V6 =>
        have hk6 : ∃ sv dv iv, k = .v6 sv dv iv := by
          dsimp only [k]; unfold keyOf; rw [hv]; exact ⟨_, _, _, rfl⟩
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 eff.val k none) q1 :=
          ⟨r_ent, hmem, hk6, hexp_rfc, trivial, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [q1, qr', Whole.State.owe, hhn]⟩
        exact ⟨h1, r1, q1, [.expireReasm6 eff.val k none], hrun_step, hinv1, hinv6', hcnt1,
          rfl, rfl, le_refl _, (fun h => by cases h), (fun _ => rfl),
          hact_dec, (by show s.host.icmp.len.val ≤ s.host.icmp.len.val + 1; omega),
          (fun kr hkr => (List.mem_filter.mp hkr).1), hscan1,
          Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil (init := (· = q)) rfl) hstep,
          (fun e he => by simp only [List.mem_singleton] at he; subst he; exact ⟨rfl, rfl, rfl, rfl, rfl⟩), ⟨⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩, rfl⟩⟩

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

/-- Exact 41-tuple representation returned by `Ip.expire_loop`. -/
private def ipTuple {M A4 A6 R4 R6 Sl Re Ms Mb : Type} (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) :=
  (s.host.config, s.host.v4, s.host.v4_len, s.host.v6,
   s.host.v6_len, s.host.last4, s.host.last6,
   s.host.identification, s.host.limit, s.host.limit4,
   s.host.icmp.queue, s.host.icmp.bytes, s.host.icmp.count,
   s.host.icmp.size, s.host.icmp.start, s.host.icmp.len,
   s.host.payload_max, s.host.routes4_len, s.host.routes6_len,
   s.host.now, s.host.last4_until, s.host.last6_until,
   s.host.routes4, s.host.routes6, s.host.want_wake,
   s.host.redirect4_src, s.host.redirect4_dst,
   s.host.redirect4_tos, s.host.redirect4_set, s.host.redirect4_gw,
   s.host.groups4_len, s.host.groups6_len, s.host.groups4,
   s.host.groups6, s.host.pmtu6, s.reasm.memory, s.reasm.slots, s.reasm.count,
   s.reasm.data_max, s.reasm.holding, s.reasm.earliest)

private theorem ip_expire_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (eff : U64) :
    ∀ (fuel : Nat) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (atIdx : Usize),
      s.reasm.count.val - atIdx.val ≤ fuel →
      atIdx.val ≤ s.reasm.count.val →
      IpInv mem c e4 e6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm →
      s.host.now.val ≤ eff.val →
      (∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
        ∀ j < atIdx.val, ∀ (hj : j < ss.val.length),
          (ss.val[j]'hj).phase.isActive = true → (ss.val[j]'hj).deadline.val < U64.max →
          eff.val < (ss.val[j]'hj).deadline.val) →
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
        (s1.host.icmp.len.val < s1.host.icmp.count.val →
          ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
            ∀ j < s1.reasm.count.val, ∀ (hj : j < ss1.val.length),
              (ss1.val[j]'hj).phase.isActive = true → (ss1.val[j]'hj).deadline.val < U64.max →
              eff.val < (ss1.val[j]'hj).deadline.val) ∧
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1 ∧
        (∀ e ∈ es,
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some eff.val) ∧
        Grows q q1
  | 0, s, q, atIdx, hfuel, hat_le, hinv, hinv6, heff_ge, hscan => by
    have hat_eq : atIdx.val = s.reasm.count.val := by omega
    have hcond_f : ((atIdx < s.reasm.count) && (s.host.icmp.len < s.host.icmp.count)) = false := by
      have hng : ¬ (atIdx < s.reasm.count) := by scalar_tac
      simp [hng]
    refine ⟨s, q, [], by rw [Ip.expire_loop]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]; rfl,
      hinv, hinv6, rfl, rfl, fun _ => rfl, fun h => absurd rfl h, by simp, by simp,
      fun _ hm => hm, fun _ ss1 hss1 j hj hjlen hact hlt => hscan ss1 hss1 j (by omega) hjlen hact hlt,
      .nil rfl, (fun _ h => nomatch h), grows_refl q⟩
  | fuel + 1, s, q, atIdx, hfuel, hat_le, hinv, hinv6, heff_ge, hscan => by
    by_cases hcond : ((atIdx < s.reasm.count) && (s.host.icmp.len < s.host.icmp.count)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hat_lt : atIdx.val < s.reasm.count.val := by scalar_tac
      have hroom : s.host.icmp.len.val < s.host.icmp.count.val := by scalar_tac
      obtain ⟨h1, r1, q1, es1, hstep_ok, hinv1, hinv6_1, hcnt1, hww1, hcnt_h1, hnow1_le,
        hstep_nil, hnow1_cons, hact1, hlen1, hsub1, hscan1, hruns1, hio1, hgrow1⟩ :=
        ip_expire_step mem c e4 e6 g4 g6 s q eff atIdx hinv hinv6 heff_ge hat_lt hroom hscan
      have hstep_eq_s : es1 = [] → ({ host := h1, reasm := r1 } : Ip M A4 A6 R4 R6 Sl Re Ms Mb) = s := by
        intro hnil
        obtain ⟨hh, hr⟩ := hstep_nil hnil
        cases s; simp only [Ip.mk.injEq]; exact ⟨hh, hr⟩
      obtain ⟨at1, hat1_ok, hat1_val⟩ := ok_of_spec
        (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
      have hat1_v : at1.val = atIdx.val + 1 := by
        have h1v : (1#usize : Usize).val = 1 := rfl
        rw [hat1_val, h1v]
      obtain ⟨s2, q2, es2, hloop2, hinv2, hinv6_2, hww2, hcnt2, hnil2, hcons2, hact2, hlen2, hsub2, hscan2, hruns2, hio2, hgrow2⟩ :=
        ip_expire_loop_spec mem c e4 e6 g4 g6 eff fuel { host := h1, reasm := r1 } q1 at1
          (by rw [hcnt1, hat1_v]; omega) (by rw [hcnt1, hat1_v]; omega)
          hinv1 hinv6_1 hnow1_le (by rw [hat1_v]; exact hscan1)
      have hrun_full : Ip.expire_loop mem s eff atIdx = ok (ipTuple s2) := by
        obtain ⟨_, _, _, b, _, _, hexp_ok, _, _⟩ :=
          reasm_expired_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx eff hinv.reasm hat_lt
        rw [Ip.expire_loop]
        have hcond_t : ((atIdx < s.reasm.count) && (s.host.icmp.len < s.host.icmp.count)) = true := by
          simp [hcond.1, hcond.2]
        simp only [hcond_t, ↓reduceIte, hexp_ok, bind_ok]
        rw [hexp_ok, bind_ok] at hstep_ok
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at hstep_ok ⊢
          obtain ⟨rfl, rfl⟩ := hstep_ok
          simp only [bind_ok, hat1_ok]
          exact hloop2
        | true =>
          simp only [↓reduceIte] at hstep_ok ⊢
          exact (congrArg (fun m => do
              let (h, r) ← m
              let at1 ← atIdx + 1#usize
              Ip.expire_loop mem { host := h, reasm := r } eff at1) hstep_ok).trans
            (reasm_step_bind (a := (h1, r1)) rfl (reasm_step_bind hat1_ok hloop2))
      refine ⟨s2, q2, es1 ++ es2, hrun_full, hinv2, hinv6_2,
        hww2.trans hww1, hcnt2.trans hcnt_h1,
        fun hnil => ?_, fun hne => ?_,
        by simp only [List.length_append]; omega,
        by dsimp only at hlen2; simp only [List.length_append]; omega,
        fun kr hkr => hsub1 kr (hsub2 kr hkr),
        hscan2, runs_append hruns1 hruns2,
        (fun e he => by
          rcases List.mem_append.mp he with h1 | h2
          · exact hio1 e h1
          · exact hio2 e h2), grows_trans hgrow1 hgrow2⟩
      · obtain ⟨hn1, hn2⟩ := List.append_eq_nil_iff.mp hnil
        exact (hnil2 hn2).trans (hstep_eq_s hn1)
      · by_cases hn2 : es2 = []
        · have hn1 : es1 ≠ [] := fun h => hne (by simp [h, hn2])
          rw [hnil2 hn2]; exact hnow1_cons hn1
        · exact hcons2 hn2
    · have hcond_f : ((atIdx < s.reasm.count) && (s.host.icmp.len < s.host.icmp.count)) = false :=
        Bool.eq_false_iff.mpr hcond
      refine ⟨s, q, [], by rw [Ip.expire_loop]; simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]; rfl,
        hinv, hinv6, rfl, rfl, fun _ => rfl, fun h => absurd rfl h, by simp, by simp,
        fun _ hm => hm, ?_, .nil rfl, (fun _ h => nomatch h), grows_refl q⟩
      intro hroom ss1 hss1 j hj hjlen hact hlt
      have hrm : s.host.icmp.len < s.host.icmp.count := by scalar_tac
      have hge : ¬ (atIdx < s.reasm.count) := fun hlt_a => hcond (by simp [hlt_a, hrm])
      have hat_eq : atIdx.val = s.reasm.count.val := by scalar_tac
      exact hscan ss1 hss1 j (by omega) hjlen hact hlt

/-- Full specification of `Ip.expire` with `activeSlots` progress and `earliest` advance. -/
theorem ip_expire_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (eff : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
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
      (s1.host.icmp.len.val < s1.host.icmp.count.val → eff.val < U64.max - 1 →
        eff.val < s1.reasm.earliest.val) ∧
      (s.host.icmp.len.val < s.host.icmp.count.val →
        s.reasm.earliest.val ≤ eff.val → eff.val < U64.max →
        (∀ kr ∈ q.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
        activeSlots mem s1 < activeSlots mem s) ∧
      Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1 ∧
      (∀ e ∈ es,
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
        (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some eff.val) ∧
      Grows q q1 := by
  obtain ⟨s1, q1, es, hloop, hinv1, hinv6_1, hww1, hcnt1, hnil1, hcons1, hact1, hlen1, hsub1, hscan1, hruns1, hio1, hgrow1⟩ :=
    ip_expire_loop_spec mem c e4 e6 g4 g6 eff s.reasm.count.val s q 0#usize
      (by simp) (by simp) hinv hinv6 heff_ge (fun _ _ j hj => by simp at hj)
  have hexp_ok : Ip.expire mem s eff = ok s1 := by
    unfold Ip.expire
    rw [hloop, bind_ok]
    cases s1; rename_i h r; cases h; rename_i hi; cases hi; cases r; rfl
  refine ⟨s1, q1, es, hexp_ok, hinv1, hinv6_1, hww1, hcnt1, hnil1, hcons1, hact1, hlen1, hsub1,
    ?_, ?_, hruns1, hio1, hgrow1⟩
  · intro hroom hlt_m1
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
    by_cases hdm : (ss1.val[j]'hjlen).deadline.val < U64.max
    · unfold slotWake
      have hne : (ss1.val[j]'hjlen).deadline.val ≠ U64.max := by omega
      simp only [hne, ↓reduceIte]
      exact hscan1 hroom ss1 hss1 j hjc hjlen hact hdm
    · unfold slotWake
      have hle : (ss1.val[j]'hjlen).deadline.val ≤ U64.max := by scalar_tac
      have heq : (ss1.val[j]'hjlen).deadline.val = U64.max := by omega
      simp only [heq, ↓reduceIte]; omega
  · intro hroom hearl_le heff_lt hdl_lt
    by_cases hne : es ≠ []
    · have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
      omega
    · exfalso
      have hnil : es = [] := Classical.not_not.mp hne
      have hs1_eq : s1 = s := hnil1 hnil
      subst s1
      obtain ⟨ss, bs, hss, hbs, hcnt_le, _, _, _, _⟩ := hinv.reasm.wf.memSlices
      obtain ⟨hearl, hslotToSpec, _⟩ := hinv.reasm.matchSlices ss bs hss hbs
      rw [hearl] at hearl_le
      obtain ⟨sl, hsl, hact, hsw_le⟩ := minWake_exists_le _ eff.val heff_lt hearl_le
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
      rw [List.length_take] at hj
      have hjc : j < s.reasm.count.val := by omega
      have hjlen : j < ss.val.length := by simp only [Slice.length] at hcnt_le; omega
      rw [List.getElem_take] at hact hsw_le
      obtain ⟨r_ent, hmem, hmatch⟩ := hslotToSpec j hjc hjlen hact
      have hdl_val : (ss.val[j]'hjlen).deadline.val < U64.max := by
        rw [hmatch.deadlineEq]
        have hlt := hdl_lt (keyOf (ss.val[j]'hjlen).key, r_ent) hmem
        exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hlt
      have hne_max : (ss.val[j]'hjlen).deadline.val ≠ U64.max := by omega
      unfold slotWake at hsw_le
      simp only [hne_max, ↓reduceIte] at hsw_le
      have hgt := hscan1 hroom ss hss j hjc hjlen hact hdl_val
      omega

/-- Progress weight of `host.want_wake`: `2` when freshly armed (`0`), `1` when
scheduled (`1..U64.max-1`), `0` when idle (`U64.max`). -/
def wantWeight (w : U64) : Nat :=
  if w = 0#u64 then 2 else if w = core.num.U64.MAX then 0 else 1

/-- Combined well-founded progress rank for `MeetsRfc.progress`. -/
noncomputable def ipRank {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Nat :=
  2 * activeSlots mem s + wantWeight s.host.want_wake

/-- Per-instant burst measure for `MeetsRfc.progress` (`emit`/`unsent`). -/
noncomputable def ipBurst {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) : Nat :=
  2 * activeSlots mem s + s.host.icmp.len.val

end IpLayerExpire
