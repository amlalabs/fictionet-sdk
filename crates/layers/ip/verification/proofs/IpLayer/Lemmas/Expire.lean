import IpLayer.Lemmas.ExpireFitting
import IpLayer.Lemmas.ReportDropRuns
import IpLayer.Lemmas.Reassemble.ExpireRule
import IpLayer.Lemmas.Reassemble.NoneDue
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Lemmas.SpecFields.ReasmSlots
import IpLayer.Lemmas.SpecFields.HostStep
import IpLayer.Lemmas.Id4.SixOwes
import CoreProofs.Lemmas.Loop.Admissible

/-! # Reassembly expiration (`Ip.expire`) and progress measures

This file: `activeSlots`, `activeSlots_eq`, `countP_set_false`, `take_set_of_lt`, `minWake_exists_le`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6 IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerExpire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Number of active (`Gathering` or `Abandoned`) reassembly slots in `s`. -/
noncomputable def activeSlots
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Nat :=
  open Classical in
  if h : ∃ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss then
    ((Classical.choose h).val.take s.reasm.count.val).countP (fun sl => sl.phase.isActive)
  else 0

private theorem activeSlots_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ss : Slice reasm.Slot)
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

theorem minWake_exists_le (slots : List reasm.Slot) (t : Nat)
    (ht : t < U64.max) (hle : minWake slots U64.max ≤ t) :
    ∃ sl ∈ slots, sl.phase.isActive = true ∧ slotWake sl.deadline ≤ t := by
  by_contra hnone
  have hall : ∀ sl ∈ slots, sl.phase.isActive = true → t < slotWake sl.deadline := by
    intro sl hsl hact
    by_contra hng
    exact hnone ⟨sl, hsl, hact, Nat.le_of_not_lt hng⟩
  have hlt := minWake_gt_of_all slots t ht hall
  omega

/-! ## Single step of `Ip.expire_loop` -/

/-- An event that takes nothing, gives nothing, and happens at the time `t`, by name. -/
structure QuietAt (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (e : Whole.Ev) (t : Nat) : Prop where
  below : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = []
  above : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = []
  up : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = []
  down : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = []
  time : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t

/-- `e` is the end, at the time `t`, of the reassembly of `k`, whose deadline came. It carries what that
reassembly owes: the frames of its Time Exceeded, or none. -/
def ExpiryOf (e : Whole.Ev) (t : Nat) (k : Key) : Prop :=
  (∃ owe, e = .expireReasm4 t k owe) ∨ (∃ owe, e = .expireReasm6 t k owe)

/-- Expiry frees a reassembly or discards an oversized head to make room for its report. -/
def ExpiryAt (e : Whole.Ev) (t : Nat) : Prop :=
  (∃ k, ExpiryOf e t k) ∨ ∃ f, e = .outTooBig t f

theorem ExpiryAt.quiet {e : Whole.Ev} {t : Nat} (h : ExpiryAt e t)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) :
    QuietAt c e4 e6 g4 g6 e t := by
  rcases h with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩ <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem report_then_expiry_count (t : Nat) (drops : List StackBoundary.Frame)
    (e : Whole.Ev) {k : Key} (ends : ExpiryOf e t k) :
    (drops.map (Whole.Ev.outTooBig t) ++ [e]).countP endsReassembly = 1 := by
  rcases ends with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    induction drops <;> simp_all [endsReassembly]

private theorem report_then_expiry {t : Nat} {drops : List StackBoundary.Frame} {e ev : Whole.Ev}
    {k : Key} (ends : ExpiryOf ev t k) (member : e ∈ drops.map (Whole.Ev.outTooBig t) ++ [ev]) :
    ExpiryAt e t := by
  rcases List.mem_append.mp member with dropped | ended
  · obtain ⟨f, _, rfl⟩ := List.mem_map.mp dropped
    exact .inr ⟨f, rfl⟩
  · obtain rfl := List.mem_singleton.mp ended
    exact .inl ⟨k, ends⟩

/-- When every event of `es` ends an IPv4 reassembly, the limit on the rate of ICMPv6 errors stays: the time
it counts from, and the times the records hold. Only the end of an IPv6 one can owe such an error. -/
def LimitKept (es : List Whole.Ev) (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q q1 : Whole.State) : Prop :=
  (∀ e ∈ es, ∀ t k owe, e ≠ .expireReasm6 t k owe) →
    s1.host.limit.last = s.host.limit.last ∧ q1.errors6 = q.errors6

theorem LimitKept.trans {es es' : List Whole.Ev} {s s1 s2 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q1 q2 : Whole.State}
    (first : LimitKept es s s1 q q1) (second : LimitKept es' s1 s2 q1 q2) : LimitKept (es ++ es') s s2 q q2 :=
  fun only4 =>
    have one := first fun e he => only4 e (List.mem_append_left _ he)
    have two := second fun e he => only4 e (List.mem_append_right _ he)
    ⟨two.1.trans one.1, two.2.trans one.2⟩

/-- Expiry can discard a prefix and append Time Exceeded frames of at most 1280 octets.
It keeps the paths in the records. -/
def Grows (q q' : Whole.State) : Prop :=
  (∃ x, q'.owed <:+ q.owed ++ x ∧ ∀ f ∈ x, f.bytes.length ≤ 1280) ∧ q'.paths = q.paths

theorem grows_refl (q : Whole.State) : Grows q q :=
  ⟨⟨[], by simp, fun _ h => by cases h⟩, rfl⟩

theorem grows_trans {q0 q1 q2 : Whole.State} (h1 : Grows q0 q1) (h2 : Grows q1 q2) : Grows q0 q2 := by
  obtain ⟨⟨x1, ⟨d1, queue1⟩, small1⟩, paths1⟩ := h1
  obtain ⟨⟨x2, ⟨d2, queue2⟩, small2⟩, paths2⟩ := h2
  refine ⟨⟨x1 ++ x2, ⟨d1 ++ d2, ?_⟩, fun f member => ?_⟩, paths2.trans paths1⟩
  · rw [List.append_assoc d1, queue2, ← List.append_assoc d1, queue1, List.append_assoc]
  · exact (List.mem_append.mp member).elim (small1 f) (small2 f)

/-- Every reassembly of the table is due no earlier than `reasm.earliest`, which is below `U64.max`. -/
theorem earliest_le_first_timeout
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∀ kr ∈ q.reasm, s.reasm.earliest.val ≤ kr.2.deadline ∧
      s.reasm.earliest.val < U64.max :=
  hinv.reasm.earliest_le

/-- What one step of `Ip.expire_loop` at slot `atIdx` leaves: `s1` and the records `q1`, after
the events `es` (an expiry when the slot was due, else nothing). -/
structure IpExpireStepPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (eff : U64) (atIdx : Usize)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) (es : List Whole.Ev) : Prop where
  run : (do
    let b ← reasm.Reassembly.expired mem s.reasm atIdx eff
    if b then Ip.end_slot mem s atIdx eff else ok s) = ok s1
  inv : IpInv mem c e4 e6 g4 g6 s1 q1
  /-- The IPv6 reassembly records stay well formed. -/
  inv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm
  count_eq : s1.reasm.count = s.reasm.count
  data_max_eq : s1.reasm.data_max = s.reasm.data_max
  sent4_eq : q1.sent4 = q.sent4
  want_wake_eq : s1.host.want_wake = s.host.want_wake
  deferred_eq : s1.deferred_at = s.deferred_at
  retry_eq : s1.retry = s.retry
  icmp_count_eq : s1.host.icmp.count = s.host.icmp.count
  /-- The clock does not pass the expiry time. -/
  now_le : s1.host.now.val ≤ eff.val
  /-- With nothing expired, nothing changes. -/
  none_expired : es = [] → s1 = s
  /-- When anything expired, the clock is at the expiry time. -/
  now_eq : es ≠ [] → s1.host.now.val = eff.val
  /-- Each expiry frees one active slot. -/
  active_slots : activeSlots mem s1 + es.countP endsReassembly = activeSlots mem s
  has_end : es ≠ [] → 0 < es.countP endsReassembly
  /-- Each expiry owes at most one frame. -/
  owed_len_le : q1.owed.length ≤ q.owed.length + es.length
  /-- No reassembly record is added. -/
  reasm_sub : ∀ kr ∈ q1.reasm, kr ∈ q.reasm
  /-- No reassembly of the slot's key is left due. -/
  slot_unexpired : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∀ (hj : atIdx.val < ss.val.length), (ss.val[atIdx.val]'hj).phase.isActive = true →
      ∀ r, (keyOf (ss.val[atIdx.val]'hj).key, r) ∈ q1.reasm → eff.val < r.deadline
  /-- What ends is the reassembly of the slot's key, once. -/
  own : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∀ (hj : atIdx.val < ss.val.length), es = [] ∨
      ∃ (drops : List StackBoundary.Frame) (ev : Whole.Ev), es = drops.map (Whole.Ev.outTooBig eff.val) ++ [ev] ∧ ExpiryOf ev eff.val (keyOf (ss.val[atIdx.val]'hj).key)
  /-- When no active slot before this one is due, none up to it is afterwards. -/
  scanned : NoneDue mem s.reasm eff.val atIdx.val → NoneDue mem s1.reasm eff.val (atIdx.val + 1)
  /-- The events run, and take the counters of Identifications to those of the host. -/
  ids : IdsRun (hostOf c e4 e6 g4 g6) c q (hostIds s.host) es q1 (hostIds s1.host)
  /-- The expiry events take nothing, give nothing, and happen at the expiry time. -/
  io : ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e eff.val
  /-- Every event is the end of one reassembly, with what it owes. -/
  expiries : ∀ e ∈ es, ExpiryAt e eff.val
  /-- The records only grow (what is owed, sent and recorded). -/
  grows : Grows q q1
  fitting : ExpiryHeadFits (hostOf c e4 e6 g4 g6) q → KeepsFitting (hostOf c e4 e6 g4 g6) q q1 es
  limit_kept : LimitKept es s s1 q q1

/-- **The slot that is freed was in use, and is not.** -/
theorem activeSlots_freed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {slots : Slice reasm.Slot} {at_ : Usize}
    {inside : at_.val < slots.val.length}
    (read : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok slots) (wf : ReasmWf mem s.reasm)
    (below : at_.val < s.reasm.count.val) (active : (slots.val[at_.val]'inside).phase.isActive = true)
    (count : s1.reasm.count = s.reasm.count) (wf1 : ReasmWf mem s1.reasm)
    (freed : ∀ slots1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok slots1 →
      slots1.val = slots.val.set at_.val { slots.val[at_.val]'inside with phase := .Free }) :
    activeSlots mem s1 + 1 = activeSlots mem s := by
  obtain ⟨slots1, _, after⟩ := wf1.memSlices
  obtain ⟨_, _, before⟩ := wf.memSlices
  obtain rfl := Library.ok_inj (read.symm.trans before.slots_ref)
  have most := before.count_le
  have taken : at_.val < (slots.val.take s.reasm.count.val).length := by
    rw [List.length_take]; simp only [Slice.length] at most; omega
  rw [activeSlots_eq mem s1 slots1 after.slots_ref, activeSlots_eq mem s slots read, count, freed _ after.slots_ref,
    take_set_of_lt _ _ _ _ below]
  exact countP_set_false (·.phase.isActive)
      { slots.val[at_.val]'inside with phase := .Free } rfl _ _ taken (by rw [List.getElem_take]; exact active)

/-- One step of `Ip::expire`'s loop: `Ip::end_slot` when the slot at `atIdx` is past its deadline. -/
theorem ip_expire_step
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (eff : U64) (atIdx : Usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max)
    (hat : atIdx.val < s.reasm.count.val) :
    ∃ s1 q1, ∃ es : List Whole.Ev, IpExpireStepPost mem c e4 e6 g4 g6 s q eff atIdx s1 q1 es := by
  obtain ⟨ss, bs, b, hexp_at⟩ :=
    reasm_expired_at mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx eff hinv.reasm hat
  have hvl := hexp_at.idx_lt; have hexp_post := hexp_at.post
  have hss := hexp_post.slots_ref
  have hbs := hexp_post.memory_ref
  have hexp_ok := hexp_post.ok_eq
  have hb_iff := hexp_post.expired_iff
  cases b with
  | false =>
    have hnot_exp : ¬ ((ss.val[atIdx.val]'hvl).phase.isActive = true ∧
        (ss.val[atIdx.val]'hvl).first.val + (ss.val[atIdx.val]'hvl).timeout_ms.val ≤ eff.val) := by
      intro h; have := hb_iff.mpr h; cases this
    refine ⟨s, q, [],
        { run := by rw [hexp_ok, bind_ok]; rfl, inv := hinv, inv6 := hinv6, count_eq := rfl, data_max_eq := rfl, sent4_eq := rfl,
          slot_unexpired := ?_,
          want_wake_eq := rfl, deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := rfl, now_le := heff_ge,
          none_expired := fun _ => rfl, now_eq := fun h => absurd rfl h, active_slots := by simp, has_end := fun h => absurd rfl h,
          owed_len_le := by simp, reasm_sub := fun _ hm => hm,
          scanned := fun none_ => none_.next hss hvl hnot_exp, ids := .nil,
          io := (fun _ h => nomatch h), expiries := (fun _ h => nomatch h), grows := grows_refl q,
          fitting := fun fit => ⟨fit, ⟨[], by simp, nofun⟩, rfl⟩,
          own := fun _ _ _ => .inl rfl, limit_kept := fun _ => ⟨rfl, rfl⟩ }⟩
    · intro ss' hss' hvl' hact r hr
      rw [hss, Result.ok.injEq] at hss'; subst hss'
      obtain ⟨r_ent, hmem, hmatch⟩ := (hinv.reasm.matchSlices ss bs hss hbs).2.1 atIdx.val hat hvl hact
      obtain rfl : r = r_ent := pairwise_unique_val hinv.reasm.pairwise hr hmem
      have h1 := hmatch.firstEq
      have h2 := hmatch.timeoutEq
      have h3 : ¬ ((ss.val[atIdx.val]'hvl).first.val + (ss.val[atIdx.val]'hvl).timeout_ms.val ≤ eff.val) :=
        fun h => hnot_exp ⟨hact, h⟩
      omega
  | true =>
    obtain ⟨hsl_act, hsl_le⟩ := hb_iff.mp rfl
    obtain ⟨r_ent, hentry⟩ := hexp_post.on_expired rfl
    have hmem := hentry.mem; have hmatch := hentry.slot_matches; have hexp_rfc := hentry.past_timeout
    have hunf : ¬ ∃ n z, Finished r_ent n z := hunfq _ hmem
    have hbind : ∀ s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6, Ip.end_slot mem s atIdx eff = ok s1 →
        (do
          let b ← reasm.Reassembly.expired mem s.reasm atIdx eff
          if b then Ip.end_slot mem s atIdx eff else ok s) = ok s1 := by
      intro s1 h1
      rw [hexp_ok, bind_ok]; simp only [↓reduceIte]; exact h1
    have hact_dec := fun s1 => activeSlots_freed (s1 := s1) hss hinv.reasm.wf hat hsl_act
    cases hv : (ss.val[atIdx.val]'hvl).key.version with
    | V4 =>
      obtain ⟨h1, r1, owe, left, drops, hend_post⟩ :=
        end_slot4_spec mem c e4 e6 g4 g6 s q hinv atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv r_ent hmem
          hmatch hunf hexp_rfc
      have hend := hend_post.run
      have hstep := hend_post.step
      have hinv1 := hend_post.inv
      have hcnt1 := hend_post.count
      have hnow1 := hend_post.now_eq
      have hww1 := hend_post.want_wake
      have hcnt_h1 := hend_post.icmp_count
      have hsz_owe := hend_post.owe_size
      have hslots1 := hend_post.slots_free
      let ev : Whole.Ev := .expireReasm4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe
      have ends : ExpiryOf ev eff.val (keyOf (ss.val[atIdx.val]'hvl).key) := .inl ⟨owe, rfl⟩
      have retained := hend_post.retained
      have entries : left.reasm = q.reasm := by rw [retained]
      have ordered := congrArg List.length hend_post.ordered
      rw [List.length_append] at ordered
      refine ⟨{ s with host := h1, reasm := r1 }, _, drops.map (Whole.Ev.outTooBig eff.val) ++ [ev],
          { run := hbind _ hend, inv := hinv1, inv6 := by rw [entries]; exact reasmV6Inv_filter hinv6 _, count_eq := hcnt1,
            data_max_eq := hend_post.data_max, sent4_eq := by rw [retained],
            slot_unexpired := (fun ss' hss' _ _ r hr => by
              rw [hss, Result.ok.injEq] at hss'; subst hss'
              have := (List.mem_filter.mp hr).2
              simp at this),
            want_wake_eq := hww1,
            deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := hcnt_h1, now_le := (by simp [hnow1]),
            none_expired := (fun h => by simp at h), now_eq := (fun _ => by simp [hnow1]),
            active_slots := by rw [report_then_expiry_count _ _ _ ends]; exact hact_dec { s with host := h1, reasm := r1 } hcnt1 hinv1.reasm.wf hslots1
            has_end := fun _ => by rw [report_then_expiry_count _ _ _ ends]; decide
            owed_len_le := by
              rw [List.length_append, List.length_append]
              simp only [List.length_singleton, List.length_map]
              have := hend_post.owe_len
              omega,
            reasm_sub := (fun kr hkr => by rw [← entries]; exact (List.mem_filter.mp hkr).1),
            scanned := fun none_ => none_.freed hss hvl hslots1,
            ids := (IdsRun.queue_drops hend_post.prefix_run).snoc hstep hend_post.ids,
            io := fun _ member => (report_then_expiry ends member).quiet c e4 e6 g4 g6
            expiries := fun _ member => report_then_expiry ends member
            own := (fun ss' hss' _ => by
              rw [hss, Result.ok.injEq] at hss'; subst hss'
              exact .inr ⟨drops, _, rfl, .inl ⟨_, rfl⟩⟩),
            limit_kept := fun _ => ⟨hend_post.limit_last, by rw [retained]⟩,
            grows := ⟨⟨owe, ⟨drops, by rw [hend_post.ordered, List.append_assoc]⟩, hsz_owe⟩,
              by rw [retained]⟩
            fitting := keepsFitting_one hinv1 rfl (by change left.paths = q.paths; rw [retained])
              (by change left.cfg6 _ = q.cfg6 _; rw [retained]; rfl) hend_post.prefix_run hsz_owe rfl }⟩
    | V6 =>
      obtain ⟨h1, r1, owe, left, drops, hes⟩ :=
        end_slot6_spec mem c e4 e6 g4 g6 s q hinv hinv6 atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv r_ent hmem
          hmatch hunf hexp_rfc
      have hnow1 := hes.core.now
      let ev : Whole.Ev := .expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe
      have ends : ExpiryOf ev eff.val (keyOf (ss.val[atIdx.val]'hvl).key) := .inr ⟨owe, rfl⟩
      have retained := hes.retained
      have owes : (left.owe left.paths owe).owed = left.owed ++ owe.toList := rfl
      have entries : left.reasm = q.reasm := by rw [retained]
      have ordered := congrArg List.length hes.ordered
      rw [List.length_append] at ordered
      refine ⟨{ s with host := h1, reasm := r1 }, _, drops.map (Whole.Ev.outTooBig eff.val) ++ [ev],
          { run := hbind _ hes.end_slot_ok, inv := hes.inv, inv6 := by rw [entries]; exact reasmV6Inv_filter hinv6 _, count_eq := hes.count,
            data_max_eq := hes.data_max, sent4_eq := by
              change left.sent4 = q.sent4
              rw [retained]
            slot_unexpired := (fun ss' hss' _ _ r hr => by
              rw [hss, Result.ok.injEq] at hss'; subst hss'
              have := (List.mem_filter.mp hr).2
              simp at this),
            want_wake_eq := hes.core.want_wake,
            deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := hes.core.icmp_count, now_le := (by simp [hnow1]),
            none_expired := (fun h => by simp at h), now_eq := (fun _ => by simp [hnow1]),
            active_slots := by rw [report_then_expiry_count _ _ _ ends]; exact hact_dec { s with host := h1, reasm := r1 } hes.count hes.inv.reasm.wf hes.slots_freed
            has_end := fun _ => by rw [report_then_expiry_count _ _ _ ends]; decide
            owed_len_le := by
              change (left.owe left.paths owe).owed.length ≤ q.owed.length + _
              rw [owes, List.length_append]
              have one : owe.toList.length ≤ 1 := by cases owe <;> simp
              simp only [List.length_append, List.length_map, List.length_singleton]
              omega,
            reasm_sub := (fun kr hkr => by rw [← entries]; exact (List.mem_filter.mp hkr).1),
            scanned := fun none_ => none_.freed hss hvl hes.slots_freed,
            ids := (IdsRun.queue_drops hes.prefix_run).snoc hes.step (.six hes.step trivial
              (hostIds_idle hes.core.ident4 (by rw [hes.core.now]; exact heff_ge))),
            io := fun _ member => (report_then_expiry ends member).quiet c e4 e6 g4 g6
            expiries := fun _ member => report_then_expiry ends member
            own := (fun ss' hss' _ => by
              rw [hss, Result.ok.injEq] at hss'; subst hss'
              exact .inr ⟨drops, _, rfl, .inr ⟨_, rfl⟩⟩),
            limit_kept := fun only4 => absurd rfl (only4 _ (List.mem_append_right _ List.mem_cons_self) _ _ _),
            grows := ⟨⟨owe.toList, ⟨drops, by
              change drops ++ (left.owe left.paths owe).owed = q.owed ++ owe.toList
              rw [owes, hes.ordered, List.append_assoc]⟩,
              fun f hf => hes.owe_size f (Option.mem_toList.mp hf)⟩, by
                change left.paths = q.paths
                rw [retained]⟩
            fitting := keepsFitting_one hes.inv owes (by change left.paths = q.paths; rw [retained])
              (by change left.cfg6 _ = q.cfg6 _; rw [retained]; rfl) hes.prefix_run
              (fun f hf => hes.owe_size f (Option.mem_toList.mp hf)) rfl }⟩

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

theorem runs_nil_eq {α β : Type} {S : α → β → α → Prop} {q q1 : α} {es : List β}
    (h : Machines.Rfc.Runs (· = q) S es q1) (hnil : es = []) : q1 = q := by
  revert hnil
  induction h with
  | nil h0 => intro _; exact h0
  | snoc _ _ _ => intro hn; simp at hn

/-- What `Ip.expire` leaves of `s` and `q` after its first `n` slots: `s1` and `q1`, by the events `es`. -/
private structure IpExpireLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (eff : U64) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (n : Nat)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) (es : List Whole.Ev) : Prop where
  inv : IpInv mem c e4 e6 g4 g6 s1 q1
  inv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm
  count_eq : s1.reasm.count = s.reasm.count
  data_max_eq : s1.reasm.data_max = s.reasm.data_max
  sent4_eq : q1.sent4 = q.sent4
  want_wake_eq : s1.host.want_wake = s.host.want_wake
  deferred_eq : s1.deferred_at = s.deferred_at
  retry_eq : s1.retry = s.retry
  icmp_count_eq : s1.host.icmp.count = s.host.icmp.count
  now_le : s1.host.now.val ≤ eff.val
  none_expired : es = [] → s1 = s
  now_eq : es ≠ [] → s1.host.now.val = eff.val
  active_slots : activeSlots mem s1 + es.countP endsReassembly = activeSlots mem s
  has_end : es ≠ [] → 0 < es.countP endsReassembly
  owed_len_le : q1.owed.length ≤ q.owed.length + es.length
  reasm_sub : ∀ kr ∈ q1.reasm, kr ∈ q.reasm
  scanned : NoneDue mem s1.reasm eff.val n
  /-- The events run, and take the counters of Identifications to those of the host. -/
  ids : IdsRun (hostOf c e4 e6 g4 g6) c q (hostIds s.host) es q1 (hostIds s1.host)
  io : ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e eff.val
  expiries : ∀ e ∈ es, ExpiryAt e eff.val
  grows : Grows q q1
  fitting : ExpiryHeadFits (hostOf c e4 e6 g4 g6) q → KeepsFitting (hostOf c e4 e6 g4 g6) q q1 es
  limit_kept : LimitKept es s s1 q q1

/-- What `Ip.expire` at `eff` leaves: `s1` and the records `q1`, after the expiry events `es`. -/
structure IpExpirePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (eff : U64)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) (es : List Whole.Ev) : Prop where
  run : Ip.expire mem s eff = ok s1
  inv : IpInv mem c e4 e6 g4 g6 s1 q1
  /-- The IPv6 reassembly records stay well formed. -/
  inv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm
  count_eq : s1.reasm.count = s.reasm.count
  data_max_eq : s1.reasm.data_max = s.reasm.data_max
  sent4_eq : q1.sent4 = q.sent4
  want_wake_eq : s1.host.want_wake = s.host.want_wake
  deferred_eq : s1.deferred_at = s.deferred_at
  retry_eq : s1.retry = s.retry
  icmp_count_eq : s1.host.icmp.count = s.host.icmp.count
  /-- With nothing expired, nothing changes. -/
  none_expired : es = [] → s1 = s
  /-- When anything expired, the clock is at the expiry time. -/
  now_eq : es ≠ [] → s1.host.now.val = eff.val
  /-- Each expiry frees one active slot. -/
  active_slots : activeSlots mem s1 + es.countP endsReassembly = activeSlots mem s
  has_end : es ≠ [] → 0 < es.countP endsReassembly
  /-- Each expiry owes at most one frame. -/
  owed_len_le : q1.owed.length ≤ q.owed.length + es.length
  /-- No reassembly record is added. -/
  reasm_sub : ∀ kr ∈ q1.reasm, kr ∈ q.reasm
  /-- Short of the maximum, the next reassembly wake is after the expiry time. -/
  earliest_after : eff.val < U64.max - 1 → eff.val < s1.reasm.earliest.val
  /-- At the clock's end, the next reassembly wake is the clock's end or never. -/
  earliest_late : U64.max - 1 ≤ eff.val → U64.max - 1 ≤ s1.reasm.earliest.val
  /-- When a deadline was due, an active slot is freed. -/
  progress : s.reasm.earliest.val ≤ eff.val → eff.val < U64.max →
    (s.reasm.earliest.val < U64.max - 1 ∨ ∀ kr ∈ q.reasm, kr.2.deadline < U64.max) →
    activeSlots mem s1 < activeSlots mem s
  /-- The events run, and take the counters of Identifications to those of the host. -/
  ids : IdsRun (hostOf c e4 e6 g4 g6) c q (hostIds s.host) es q1 (hostIds s1.host)
  /-- The expiry events take nothing, give nothing, and happen at the expiry time. -/
  io : ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e eff.val
  /-- Every event is the end of one reassembly, with what it owes. -/
  expiries : ∀ e ∈ es, ExpiryAt e eff.val
  /-- Every reassembly that remains is not yet due. -/
  not_due : ∀ kr ∈ q1.reasm, eff.val < kr.2.deadline
  /-- The records only grow (what is owed, sent and recorded). -/
  grows : Grows q q1
  fitting : ExpiryHeadFits (hostOf c e4 e6 g4 g6) q → KeepsFitting (hostOf c e4 e6 g4 g6) q q1 es
  limit_kept : LimitKept es s s1 q q1

/-- The run of the events. -/
theorem IpExpirePost.runs {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q1 : Whole.State}
    {eff : U64} {es : List Whole.Ev} (post : IpExpirePost mem c e4 e6 g4 g6 s q eff s1 q1 es) :
    Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1 := post.ids.runs

/-- Full specification of `Ip.expire`: the reassemblies past their deadline end, whatever the ICMP queue
holds, and every one that remains is not yet due. -/
theorem ip_expire_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (eff : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q1, ∃ es : List Whole.Ev, IpExpirePost mem c e4 e6 g4 g6 s q eff s1 q1 es := by
  obtain ⟨s1, hexp_ok, q1, es, hloopPost⟩ := expire_rule (mem := mem) (now := eff) (s := s)
    (holds := fun n s1 => ∃ q1 es, IpExpireLoopPost mem c e4 e6 g4 g6 eff s q n s1 q1 es)
    ⟨q, [], { inv := hinv, inv6 := hinv6, count_eq := rfl, data_max_eq := rfl, sent4_eq := rfl, want_wake_eq := rfl
              deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := rfl, now_le := heff_ge
              none_expired := fun _ => rfl, now_eq := fun h => absurd rfl h, active_slots := by simp, has_end := fun h => absurd rfl h
              owed_len_le := by simp, reasm_sub := fun _ hm => hm, scanned := .zero, ids := .nil
              io := (fun _ h => nomatch h), expiries := (fun _ h => nomatch h), grows := grows_refl q
              fitting := fun fit => ⟨fit, ⟨[], by simp, nofun⟩, rfl⟩
              limit_kept := fun _ => ⟨rfl, rfl⟩ }⟩
    (fun i s1 below ⟨q1, es1, before⟩ => by
      rw [callNow_of_lt heff_lt]
      obtain ⟨s2, q2, es2, step⟩ := ip_expire_step mem c e4 e6 g4 g6 s1 q1 eff i before.inv before.inv6
        (fun e he => hunfq e (before.reasm_sub e he)) before.now_le heff_lt below
      have hact1 := before.active_slots; have hact2 := step.active_slots
      have hlen1 := before.owed_len_le; have hlen2 := step.owed_len_le
      refine ⟨s2, step.run, step.count_eq, q2, es1 ++ es2,
        { inv := step.inv, inv6 := step.inv6, count_eq := step.count_eq.trans before.count_eq
          data_max_eq := step.data_max_eq.trans before.data_max_eq, sent4_eq := step.sent4_eq.trans before.sent4_eq
          want_wake_eq := step.want_wake_eq.trans before.want_wake_eq
          deferred_eq := step.deferred_eq.trans before.deferred_eq, retry_eq := step.retry_eq.trans before.retry_eq
          icmp_count_eq := step.icmp_count_eq.trans before.icmp_count_eq, now_le := step.now_le
          none_expired := fun hnil => ?_, now_eq := fun hne => ?_
          active_slots := by rw [List.countP_append]; omega
          has_end := fun some_ => by
            rw [List.countP_append]
            by_cases first : es1 = []
            · exact Nat.lt_of_lt_of_le (step.has_end (fun none_ => some_ (List.append_eq_nil_iff.mpr ⟨first, none_⟩)))
                (Nat.le_add_left _ _)
            · exact Nat.lt_of_lt_of_le (before.has_end first) (Nat.le_add_right _ _)
          owed_len_le := by rw [List.length_append]; omega
          reasm_sub := fun kr hkr => before.reasm_sub kr (step.reasm_sub kr hkr), scanned := step.scanned before.scanned
          ids := runs_append before.ids step.ids
          io := fun e he => (List.mem_append.mp he).elim (before.io e) (step.io e)
          expiries := fun e he => (List.mem_append.mp he).elim (before.expiries e) (step.expiries e)
          grows := grows_trans before.grows step.grows
          fitting := fun fit => by
            have first := before.fitting fit
            have next := step.fitting first.head
            obtain ⟨more, append, small⟩ := first.append
            obtain ⟨more', append', small'⟩ := next.append
            refine ⟨next.head, ⟨more ++ more', by rw [append', append, List.append_assoc], fun f member =>
              (List.mem_append.mp member).elim (small f) (small' f)⟩, ?_⟩
            rw [List.countP_append, first.ends, next.ends, List.length_append]
          limit_kept := before.limit_kept.trans step.limit_kept }⟩
      · obtain ⟨hn1, hn2⟩ := List.append_eq_nil_iff.mp hnil
        exact (step.none_expired hn2).trans (before.none_expired hn1)
      · by_cases hn2 : es2 = []
        · rw [step.none_expired hn2]; exact before.now_eq fun h => hne (by simp [h, hn2])
        · exact step.now_eq hn2)
  have hinv1 := hloopPost.inv; have hnil1 := hloopPost.none_expired; have hruns1 := hloopPost.ids.runs
  have hact1 := hloopPost.active_slots; have hscan1 := hloopPost.scanned
  have hndue := entries_not_due hinv1.reasm hscan1
  refine ⟨s1, q1, es, { hloopPost with
    run := hexp_ok, not_due := hndue, earliest_after := earliest_after hinv1.reasm hscan1
    earliest_late := fun late => ?_, progress := ?_ }⟩
  · have := earliest_after hinv1.reasm (hscan1.earlier (clock' := U64.max - 2) (by omega))
      (by simp [U64.max, U64.numBits])
    omega
  · intro hearl_le heff_lt hdl_lt
    by_cases hne : es ≠ []
    · have hpos := hloopPost.has_end hne
      omega
    · exfalso
      have hnil : es = [] := Classical.not_not.mp hne
      have hs1_eq : s1 = s := hnil1 hnil
      have hq1 : q1 = q := runs_nil_eq hruns1 hnil
      subst hq1
      subst s1
      -- nothing ended, so the loop saw every slot in order: a slot due at `earliest` would have ended
      obtain ⟨ss, bs, hsl⟩ := hinv.reasm.wf.memSlices
      have hss := hsl.slots_ref
      have hbs := hsl.memory_ref
      have hcnt_le := hsl.count_le
      obtain ⟨hearl, hslotToSpec, _⟩ := hinv.reasm.matchSlices ss bs hss hbs
      rcases hdl_lt with hlt1 | hdl_lt
      · -- the slot at the earliest wake is due by `eff`, its deadline short of the maximum
        obtain ⟨sl, hsl, hact, hsw_le⟩ := minWake_exists_le _ _ (by omega) (le_of_eq hearl.symm)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
        rw [List.length_take] at hj
        have hjc : j < s.reasm.count.val := by omega
        have hjlen : j < ss.val.length := by simp only [Slice.length] at hcnt_le; omega
        rw [List.getElem_take] at hact hsw_le
        obtain ⟨r_ent, hmem, hmatch⟩ := hslotToSpec j hjc hjlen hact
        have hne_max : (ss.val[j]'hjlen).deadline.val ≠ U64.max := by
          intro h
          unfold slotWake at hsw_le
          simp only [h, ↓reduceIte] at hsw_le
          omega
        have hdl := hmatch.deadlineEq
        have hdl_eq : (ss.val[j]'hjlen).deadline.val =
            r_ent.deadline := by
          rw [Nat.min_def] at hdl
          split_ifs at hdl <;> omega
        unfold slotWake at hsw_le
        simp only [hne_max, ↓reduceIte] at hsw_le
        have hgt : eff.val < r_ent.deadline :=
          hndue (keyOf (ss.val[j]'hjlen).key, r_ent) hmem
        omega
      rw [hearl] at hearl_le
      have hlt_max : eff.val < U64.max := heff_lt
      obtain ⟨sl, hsl, hact, hsw_le⟩ := minWake_exists_le _ eff.val hlt_max hearl_le
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
      rw [List.length_take] at hj
      have hjc : j < s.reasm.count.val := by omega
      have hjlen : j < ss.val.length := by simp only [Slice.length] at hcnt_le; omega
      rw [List.getElem_take] at hact hsw_le
      obtain ⟨r_ent, hmem, hmatch⟩ := hslotToSpec j hjc hjlen hact
      have hlt' : r_ent.deadline < U64.max :=
        hdl_lt (keyOf (ss.val[j]'hjlen).key, r_ent) hmem
      have hdl_eq : (ss.val[j]'hjlen).deadline.val =
          r_ent.deadline := by
        rw [hmatch.deadlineEq]; exact Nat.min_eq_right (Nat.le_of_lt hlt')
      have hne_max : (ss.val[j]'hjlen).deadline.val ≠ U64.max := by omega
      unfold slotWake at hsw_le
      simp only [hne_max, ↓reduceIte] at hsw_le
      have hgt : eff.val < r_ent.deadline :=
        hndue (keyOf (ss.val[j]'hjlen).key, r_ent) hmem
      omega

/-- Progress weight of `host.want_wake`: `2` when freshly armed (`0`), `1` when
scheduled (`1..U64.max-1`), `0` when idle (`U64.max`). -/
def wantWeight (w : U64) : Nat :=
  if w = 0#u64 then 2 else if w = core.num.U64.MAX then 0 else 1

end IpLayerExpire

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- IP with the fields the loop of `Ip::expire` answers. -/
private abbrev looped (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 × Re × Sl × Usize × Usize × Usize × U64 × U64 ×
      Option (fictionet_core.addresses.Address × fictionet_core.layer.Retry) × U128) :
    Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { ip with
    host := out.1
    reasm := { ip.reasm with slots := out.2.2.1 }
    deferred_at := out.2.2.2.2.2.2.2.1
    retry := out.2.2.2.2.2.2.2.2.1 }

private theorem ip_expire_loop_moves (laws : MemLaws mem) {i : Usize} {out}
    (ran : Ip.expire_loop mem ip now i = ok out) :
    IpMoves mem now ip (looped ip out) := by
  revert ip i out ran
  apply Ip.expire_loop.fixpoint_induct mem now
    (motive := fun f => ∀ ip i out, f ip i = ok out →
      IpMoves mem now ip (looped ip out))
  · exact Loop.answers_admissible2 _
  · intro f ih ip i out ran
    dsimp only at ran
    split at ran
    · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨next, ends, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
      have first : IpMoves mem now ip next := by
        split at ends
        · exact ip_end_slot_moves laws ends
        · cases Library.ok_inj ends; exact .refl _
      have all := first.trans (ih _ _ _ ran)
      exact ⟨all.host, all.slots, all.deferral⟩
    · cases Library.ok_inj ran; exact .refl _

theorem ip_expire_moves (laws : MemLaws mem) (ran : Ip.expire mem ip now = ok ip') : IpMoves mem now ip ip' := by
  unfold Ip.expire at ran
  obtain ⟨_, time, ran⟩ := Library.bind_ok_inv ran
  have le := call_time_le time
  obtain ⟨_, loop, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  have moves := (ip_expire_loop_moves laws loop).at_time (now := now) (by omega)
  exact ⟨moves.host, moves.slots, moves.deferral⟩

end IpLayerMoves
