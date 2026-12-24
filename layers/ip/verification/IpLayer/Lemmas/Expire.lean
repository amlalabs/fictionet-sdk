import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Lemmas.SpecFields.ReasmSlots
import IpLayer.Lemmas.SpecFields.HostStep
import CoreProofs.Lemmas.Loop.Admissible

/-! # Reassembly expiration (`Ip.expire`) and progress measures

This file: `activeSlots`, `activeSlots_eq`, `countP_set_false`, `take_set_of_lt`, `minWake_gt_of_all`, `minWake_exists_le`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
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

/-! ## Single step of `Ip.expire_loop` -/

/-- An event that takes nothing, gives nothing, and happens at the time `t`, by name. -/
structure QuietAt (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (e : Whole.Ev) (t : Nat) : Prop where
  below : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = []
  above : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e = []
  up : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = []
  down : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = []
  time : (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t

/-- `e` is the end, at the time `t`, of the reassembly of `k`, whose deadline came. It carries what that
reassembly owes: the frames of its Time Exceeded, or none. -/
def ExpiryOf (e : Whole.Ev) (t : Nat) (k : Key) : Prop :=
  (∃ owe, e = .expireReasm4 t k owe) ∨ (∃ owe, e = .expireReasm6 t k owe)

/-- `e` is the end, at the time `t`, of one reassembly whose deadline came. -/
def ExpiryAt (e : Whole.Ev) (t : Nat) : Prop := ∃ k, ExpiryOf e t k

/-- The end of a reassembly takes nothing from another layer and gives it nothing: what it owes waits in
IP's own queue. -/
theorem ExpiryAt.quiet {e : Whole.Ev} {t : Nat} (h : ExpiryAt e t)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) :
    QuietAt c e4 e6 g4 g6 e t := by
  rcases h with ⟨k, ⟨owe, rfl⟩ | ⟨owe, rfl⟩⟩ <;>
    exact { below := rfl, above := rfl, up := rfl, down := rfl, time := rfl }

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
theorem earliest_le_first_timeout
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q) :
    ∀ kr ∈ q.reasm, s.reasm.earliest.val ≤ kr.2.deadline ∧
      s.reasm.earliest.val < U64.max := by
  intro kr hkr
  obtain ⟨ss, bs, hsl⟩ := hinv.reasm.wf.memSlices
  have hss := hsl.slots_ref
  have hbs := hsl.memory_ref
  have hcnt_le := hsl.count_le
  obtain ⟨hearl, _, hqr_act⟩ := hinv.reasm.matchSlices ss bs hss hbs
  obtain ⟨i, hs⟩ := hqr_act kr.1 kr.2 hkr
  have hi := hs.lt_count; have hilen := hs.lt_len; have hact := hs.active
  have hm := hs.slot_matches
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
  have hfirst : (ss.val[i]'hilen).deadline.val ≤ kr.2.deadline := by
    rw [hdl]; exact Nat.min_le_right _ _
  omega

/-- What one step of `Ip.expire_loop` at slot `atIdx` leaves: `s1` and the records `q1`, after
the events `es` (an expiry when the slot was due, else nothing). -/
structure IpExpireStepPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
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
  ident4_wake_eq : s1.host.ident4_wake = s.host.ident4_wake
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
  active_slots : activeSlots mem s1 + es.length = activeSlots mem s
  /-- Each expiry owes at most one ICMP message. -/
  icmp_len_le : s1.host.icmp.len.val ≤ s.host.icmp.len.val + es.length
  /-- No reassembly record is added. -/
  reasm_sub : ∀ kr ∈ q1.reasm, kr ∈ q.reasm
  /-- No reassembly of the slot's key is left due. -/
  slot_unexpired : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∀ (hj : atIdx.val < ss.val.length), (ss.val[atIdx.val]'hj).phase.isActive = true →
      ∀ r, (keyOf (ss.val[atIdx.val]'hj).key, r) ∈ q1.reasm → eff.val < r.deadline
  /-- What ends is the reassembly of the slot's key, once. -/
  own : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∀ (hj : atIdx.val < ss.val.length), es = [] ∨
      ∃ ev, es = [ev] ∧ ExpiryOf ev eff.val (keyOf (ss.val[atIdx.val]'hj).key)
  /-- When no active slot before this one is due, none up to it is afterwards. -/
  scanned : (∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
      ∀ j < atIdx.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true →
        eff.val < (ss.val[j]'hj).first.val + (ss.val[j]'hj).timeout_ms.val) →
    ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
    ∀ j < atIdx.val + 1, ∀ (hj : j < ss1.val.length),
      (ss1.val[j]'hj).phase.isActive = true →
      eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1
  /-- The expiry events take nothing, give nothing, and happen at the expiry time. -/
  io : ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e eff.val
  /-- Every event is the end of one reassembly, with what it owes. -/
  expiries : ∀ e ∈ es, ExpiryAt e eff.val
  /-- The records only grow (what is owed, sent and recorded). -/
  grows : Grows q q1
  limit_kept : LimitKept es s s1 q q1

/-- One step of `Ip::expire`'s loop: `Ip::end_slot` when the slot at `atIdx` is past its deadline. -/
theorem ip_expire_step
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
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
          want_wake_eq := rfl, ident4_wake_eq := rfl, deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := rfl, now_le := heff_ge,
          none_expired := fun _ => rfl, now_eq := fun h => absurd rfl h, active_slots := by simp,
          icmp_len_le := by simp, reasm_sub := fun _ hm => hm,
          scanned := fun hscan ss1 hss1 j hj hjlen hact => ?_, runs := .nil rfl,
          io := (fun _ h => nomatch h), expiries := (fun _ h => nomatch h), grows := grows_refl q,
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
    rw [hss, Result.ok.injEq] at hss1; subst hss1
    by_cases hlt_j : j < atIdx.val
    · exact hscan ss hss j hlt_j hjlen hact
    · have hjeq : j = atIdx.val := by omega
      subst hjeq
      by_contra hng
      exact hnot_exp ⟨hact, Nat.le_of_not_lt hng⟩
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
    -- the slots after the freed slot `atIdx` is `Free`
    have hscan_after : ∀ (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
        (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
          ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) →
        (∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
      ∀ j < atIdx.val, ∀ (hj : j < ss.val.length),
        (ss.val[j]'hj).phase.isActive = true →
        eff.val < (ss.val[j]'hj).first.val + (ss.val[j]'hj).timeout_ms.val) →
        ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
          ∀ j < atIdx.val + 1, ∀ (hj : j < ss1.val.length),
            (ss1.val[j]'hj).phase.isActive = true →
            eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val := by
      intro s1 hslots hscan ss1 hss1 j hj hjlen hact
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
    have hact_dec : ∀ (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6), s1.reasm.count = s.reasm.count →
        ReasmWf mem s1.reasm →
        (∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
          ss1.val = ss.val.set atIdx.val { ss.val[atIdx.val]'hvl with phase := .Free }) →
        activeSlots mem s1 + 1 = activeSlots mem s := by
      intro s1 hcnt1 hwf1 hslots
      obtain ⟨ss1, bs1, hsl1⟩ := hwf1.memSlices
      have hss1 := hsl1.slots_ref
      have hss1_val := hslots ss1 hss1
      obtain ⟨ss0, bs0, hsl0⟩ := hinv.reasm.wf.memSlices
      have hss0 := hsl0.slots_ref
      have hcnt_le := hsl0.count_le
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
      obtain ⟨h1, r1, owe, hend_post⟩ :=
        end_slot4_spec mem c e4 e6 g4 g6 s q hinv atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv r_ent hmem
          hmatch hunf hexp_rfc
      have hend := hend_post.run
      have hstep := hend_post.step
      have hinv1 := hend_post.inv
      have hcnt1 := hend_post.count
      have hnow1 := hend_post.now_eq
      have hww1 := hend_post.want_wake
      have hcnt_h1 := hend_post.icmp_count
      have hlen_h1 := hend_post.icmp_len
      have hsz_owe := hend_post.owe_size
      have hslots1 := hend_post.slots_free
      refine ⟨{ s with host := h1, reasm := r1 }, _, [.expireReasm4 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe],
          { run := hbind _ hend, inv := hinv1, inv6 := reasmV6Inv_filter hinv6 _, count_eq := hcnt1,
            data_max_eq := hend_post.data_max, sent4_eq := rfl,
            slot_unexpired := (fun ss' hss' _ _ r hr => by
              rw [hss, Result.ok.injEq] at hss'; subst hss'
              have := (List.mem_filter.mp hr).2
              simp at this),
            want_wake_eq := hww1, ident4_wake_eq := hend_post.ident4_wake,
            deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := hcnt_h1, now_le := (by simp [hnow1]),
            none_expired := (fun h => by cases h), now_eq := (fun _ => by simp [hnow1]),
            active_slots := hact_dec { s with host := h1, reasm := r1 } hcnt1 hinv1.reasm.wf hslots1, icmp_len_le := hlen_h1,
            reasm_sub := (fun kr hkr => (List.mem_filter.mp hkr).1),
            scanned := hscan_after { s with host := h1, reasm := r1 } hslots1,
            runs := Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil (init := (· = q)) rfl) hstep,
            io := (fun e he => by simp only [List.mem_singleton] at he; subst he; exact { below := rfl, above := rfl, up := rfl, down := rfl, time := rfl }),
            expiries := (fun e he => ⟨_, Or.inl ⟨_, List.mem_singleton.mp he⟩⟩),
            own := (fun ss' hss' _ => by
              rw [hss, Result.ok.injEq] at hss'; subst hss'
              exact .inr ⟨_, rfl, .inl ⟨_, rfl⟩⟩),
            limit_kept := fun _ => ⟨hend_post.limit_last, rfl⟩,
            grows := ⟨⟨owe, rfl, hsz_owe⟩, rfl⟩ }⟩
    | V6 =>
      obtain ⟨h1, r1, owe, hes⟩ :=
        end_slot6_spec mem c e4 e6 g4 g6 s q hinv hinv6 atIdx eff heff_ge heff_lt hat ss bs hss hbs hvl hsl_act hv r_ent hmem
          hmatch hunf hexp_rfc
      have hnow1 := hes.core.now
      refine ⟨{ s with host := h1, reasm := r1 }, _, [.expireReasm6 eff.val (keyOf (ss.val[atIdx.val]'hvl).key) owe],
          { run := hbind _ hes.end_slot_ok, inv := hes.inv, inv6 := reasmV6Inv_filter hinv6 _, count_eq := hes.count,
            data_max_eq := hes.data_max, sent4_eq := rfl,
            slot_unexpired := (fun ss' hss' _ _ r hr => by
              rw [hss, Result.ok.injEq] at hss'; subst hss'
              have := (List.mem_filter.mp hr).2
              simp at this),
            want_wake_eq := hes.core.want_wake, ident4_wake_eq := hes.core.ident4_wake,
            deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := hes.core.icmp_count, now_le := (by simp [hnow1]),
            none_expired := (fun h => by cases h), now_eq := (fun _ => by simp [hnow1]),
            active_slots := hact_dec { s with host := h1, reasm := r1 } hes.count hes.inv.reasm.wf hes.slots_freed, icmp_len_le := hes.icmp_len_le,
            reasm_sub := (fun kr hkr => (List.mem_filter.mp hkr).1),
            scanned := hscan_after { s with host := h1, reasm := r1 } hes.slots_freed,
            runs := Machines.Rfc.Runs.snoc (Machines.Rfc.Runs.nil (init := (· = q)) rfl) hes.step,
            io := (fun e he => by simp only [List.mem_singleton] at he; subst he; exact { below := rfl, above := rfl, up := rfl, down := rfl, time := rfl }),
            expiries := (fun e he => ⟨_, Or.inr ⟨_, List.mem_singleton.mp he⟩⟩),
            own := (fun ss' hss' _ => by
              rw [hss, Result.ok.injEq] at hss'; subst hss'
              exact .inr ⟨_, rfl, .inr ⟨_, rfl⟩⟩),
            limit_kept := fun only4 => absurd rfl (only4 _ (List.mem_singleton.mpr rfl) _ _ _),
            grows := ⟨⟨owe.toList, rfl, fun f hf => hes.owe_size f (by cases owe <;> simp_all)⟩, rfl⟩ }⟩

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

/-- Exact result tuple returned by `Ip.expire_loop`. -/
private def ipTuple (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (s.host, s.reasm.memory, s.reasm.slots, s.reasm.count, s.reasm.data_max, s.reasm.holding, s.reasm.earliest,
    s.deferred_at, s.retry, s.failed_v6)

theorem runs_nil_eq {α β : Type} {S : α → β → α → Prop} {q q1 : α} {es : List β}
    (h : Machines.Rfc.Runs (· = q) S es q1) (hnil : es = []) : q1 = q := by
  revert hnil
  induction h with
  | nil h0 => intro _; exact h0
  | snoc _ _ _ => intro hn; simp at hn

/-- What `Ip.expire_loop` from slot `atIdx` leaves: `s1` and the records `q1`, after the expiry
events `es`. -/
private structure IpExpireLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (eff : U64) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (atIdx : Usize)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) (es : List Whole.Ev) : Prop where
  run : Ip.expire_loop mem s eff atIdx = ok (ipTuple s1)
  inv : IpInv mem c e4 e6 g4 g6 s1 q1
  /-- The IPv6 reassembly records stay well formed. -/
  inv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm
  count_eq : s1.reasm.count = s.reasm.count
  data_max_eq : s1.reasm.data_max = s.reasm.data_max
  sent4_eq : q1.sent4 = q.sent4
  want_wake_eq : s1.host.want_wake = s.host.want_wake
  ident4_wake_eq : s1.host.ident4_wake = s.host.ident4_wake
  deferred_eq : s1.deferred_at = s.deferred_at
  retry_eq : s1.retry = s.retry
  icmp_count_eq : s1.host.icmp.count = s.host.icmp.count
  /-- With nothing expired, nothing changes. -/
  none_expired : es = [] → s1 = s
  /-- When anything expired, the clock is at the expiry time. -/
  now_eq : es ≠ [] → s1.host.now.val = eff.val
  /-- Each expiry frees one active slot. -/
  active_slots : activeSlots mem s1 + es.length = activeSlots mem s
  /-- Each expiry owes at most one ICMP message. -/
  icmp_len_le : s1.host.icmp.len.val ≤ s.host.icmp.len.val + es.length
  /-- No reassembly record is added. -/
  reasm_sub : ∀ kr ∈ q1.reasm, kr ∈ q.reasm
  /-- Every active slot scanned so far is not due. -/
  scanned : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s1.reasm.slots = ok ss1 →
    ∀ j < s1.reasm.count.val, ∀ (hj : j < ss1.val.length),
      (ss1.val[j]'hj).phase.isActive = true →
      eff.val < (ss1.val[j]'hj).first.val + (ss1.val[j]'hj).timeout_ms.val
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1
  /-- The expiry events take nothing, give nothing, and happen at the expiry time. -/
  io : ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e eff.val
  /-- Every event is the end of one reassembly, with what it owes. -/
  expiries : ∀ e ∈ es, ExpiryAt e eff.val
  /-- The records only grow (what is owed, sent and recorded). -/
  grows : Grows q q1
  limit_kept : LimitKept es s s1 q q1

private theorem ip_expire_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (eff : U64) :
    ∀ (fuel : Nat) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (atIdx : Usize),
      s.reasm.count.val - atIdx.val ≤ fuel →
      atIdx.val ≤ s.reasm.count.val →
      IpInv mem c e4 e6 g4 g6 s q →
      ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm →
      (∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z) →
      s.host.now.val ≤ eff.val →
      eff.val < U64.max →
      (∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
        ∀ j < atIdx.val, ∀ (hj : j < ss.val.length),
          (ss.val[j]'hj).phase.isActive = true →
          eff.val < (ss.val[j]'hj).first.val + (ss.val[j]'hj).timeout_ms.val) →
      ∃ s1 q1, ∃ es : List Whole.Ev, IpExpireLoopPost mem c e4 e6 g4 g6 eff s q atIdx s1 q1 es
  | 0, s, q, atIdx, hfuel, hat_le, hinv, hinv6, hunfq, heff_ge, heff_lt, hscan => by
    have hat_eq : atIdx.val = s.reasm.count.val := by omega
    have hcond_f : ¬ (atIdx < s.reasm.count) := by scalar_tac
    refine ⟨s, q, [],
        { run := by rw [Ip.expire_loop]; simp only [hcond_f, ↓reduceIte]; rfl, inv := hinv,
          inv6 := hinv6, count_eq := rfl, data_max_eq := rfl, sent4_eq := rfl, want_wake_eq := rfl, ident4_wake_eq := rfl, deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := rfl, none_expired := fun _ => rfl,
          now_eq := fun h => absurd rfl h, active_slots := by simp, icmp_len_le := by simp,
          reasm_sub := fun _ hm => hm,
          scanned := fun ss1 hss1 j hj hjlen hact => hscan ss1 hss1 j (by omega) hjlen hact,
          runs := .nil rfl, io := (fun _ h => nomatch h), expiries := (fun _ h => nomatch h), grows := grows_refl q,
          limit_kept := fun _ => ⟨rfl, rfl⟩ }⟩
  | fuel + 1, s, q, atIdx, hfuel, hat_le, hinv, hinv6, hunfq, heff_ge, heff_lt, hscan => by
    by_cases hcond : atIdx < s.reasm.count
    · have hat_lt : atIdx.val < s.reasm.count.val := by scalar_tac
      obtain ⟨s1, q1, es1, hstepPost⟩ :=
        ip_expire_step mem c e4 e6 g4 g6 s q eff atIdx hinv hinv6 hunfq heff_ge heff_lt hat_lt
      have hstep_ok := hstepPost.run; have hinv1 := hstepPost.inv; have hinv6_1 := hstepPost.inv6
      have hcnt1 := hstepPost.count_eq; have hww1 := hstepPost.want_wake_eq
      have hcnt_h1 := hstepPost.icmp_count_eq; have hnow1_le := hstepPost.now_le
      have hstep_nil := hstepPost.none_expired; have hnow1_cons := hstepPost.now_eq
      have hact1 := hstepPost.active_slots; have hlen1 := hstepPost.icmp_len_le
      have hsub1 := hstepPost.reasm_sub; have hscan1 := hstepPost.scanned hscan
      have hruns1 := hstepPost.runs; have hio1 := hstepPost.io; have hgrow1 := hstepPost.grows
      obtain ⟨at1, hat1_ok, hat1_val⟩ := ok_of_spec
        (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
      have hat1_v : at1.val = atIdx.val + 1 := by
        have h1v : (1#usize : Usize).val = 1 := rfl
        rw [hat1_val, h1v]
      obtain ⟨s2, q2, es2, hloopPost⟩ :=
        ip_expire_loop_spec mem c e4 e6 g4 g6 eff fuel s1 q1 at1
          (by rw [hcnt1, hat1_v]; omega) (by rw [hcnt1, hat1_v]; omega)
          hinv1 hinv6_1 (fun e he => hunfq e (hsub1 e he)) hnow1_le heff_lt (by rw [hat1_v]; exact hscan1)
      have hloop2 := hloopPost.run; have hinv2 := hloopPost.inv; have hinv6_2 := hloopPost.inv6
      have hww2 := hloopPost.want_wake_eq; have hcnt2 := hloopPost.icmp_count_eq
      have hnil2 := hloopPost.none_expired; have hcons2 := hloopPost.now_eq
      have hact2 := hloopPost.active_slots; have hlen2 := hloopPost.icmp_len_le
      have hsub2 := hloopPost.reasm_sub; have hscan2 := hloopPost.scanned
      have hruns2 := hloopPost.runs; have hio2 := hloopPost.io; have hgrow2 := hloopPost.grows
      have hrun_full : Ip.expire_loop mem s eff atIdx = ok (ipTuple s2) := by
        obtain ⟨ssx, bsx, bx, hexp_at⟩ :=
          reasm_expired_at mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx eff hinv.reasm hat_lt
        have hvlx := hexp_at.idx_lt; have hexp_post := hexp_at.post
        have hexp_okx := hexp_post.ok_eq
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
      refine ⟨s2, q2, es1 ++ es2,
          { run := hrun_full, inv := hinv2, inv6 := hinv6_2,
            count_eq := hloopPost.count_eq.trans hcnt1, data_max_eq := hloopPost.data_max_eq.trans hstepPost.data_max_eq,
            sent4_eq := hloopPost.sent4_eq.trans hstepPost.sent4_eq, want_wake_eq := hww2.trans hww1,
            ident4_wake_eq := hloopPost.ident4_wake_eq.trans hstepPost.ident4_wake_eq,
            deferred_eq := hloopPost.deferred_eq.trans hstepPost.deferred_eq,
            retry_eq := hloopPost.retry_eq.trans hstepPost.retry_eq,
            icmp_count_eq := hcnt2.trans hcnt_h1, none_expired := fun hnil => ?_,
            now_eq := fun hne => ?_, active_slots := by simp only [List.length_append]; omega,
            icmp_len_le := by simp only [List.length_append]; omega,
            reasm_sub := fun kr hkr => hsub1 kr (hsub2 kr hkr), scanned := hscan2,
            runs := runs_append hruns1 hruns2,
            io := (fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · exact hio1 e h1
              · exact hio2 e h2),
            expiries := (fun e he => (List.mem_append.mp he).elim (hstepPost.expiries e) (hloopPost.expiries e)),
            grows := grows_trans hgrow1 hgrow2, limit_kept := hstepPost.limit_kept.trans hloopPost.limit_kept }⟩
      · obtain ⟨hn1, hn2⟩ := List.append_eq_nil_iff.mp hnil
        exact (hnil2 hn2).trans (hstep_nil hn1)
      · by_cases hn2 : es2 = []
        · have hn1 : es1 ≠ [] := fun h => hne (by simp [h, hn2])
          rw [hnil2 hn2]; exact hnow1_cons hn1
        · exact hcons2 hn2
    · have hat_eq : atIdx.val = s.reasm.count.val := by scalar_tac
      refine ⟨s, q, [],
          { run := by rw [Ip.expire_loop]; simp only [hcond, ↓reduceIte]; rfl, inv := hinv,
            inv6 := hinv6, count_eq := rfl, data_max_eq := rfl, sent4_eq := rfl, want_wake_eq := rfl, ident4_wake_eq := rfl, deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := rfl, none_expired := fun _ => rfl,
            now_eq := fun h => absurd rfl h, active_slots := by simp, icmp_len_le := by simp,
            reasm_sub := fun _ hm => hm,
            scanned := fun ss1 hss1 j hj hjlen hact => hscan ss1 hss1 j (by omega) hjlen hact,
            runs := .nil rfl, io := (fun _ h => nomatch h), expiries := (fun _ h => nomatch h), grows := grows_refl q,
            limit_kept := fun _ => ⟨rfl, rfl⟩ }⟩

/-- What `Ip.expire` at `eff` leaves: `s1` and the records `q1`, after the expiry events `es`. -/
structure IpExpirePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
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
  ident4_wake_eq : s1.host.ident4_wake = s.host.ident4_wake
  deferred_eq : s1.deferred_at = s.deferred_at
  retry_eq : s1.retry = s.retry
  icmp_count_eq : s1.host.icmp.count = s.host.icmp.count
  /-- With nothing expired, nothing changes. -/
  none_expired : es = [] → s1 = s
  /-- When anything expired, the clock is at the expiry time. -/
  now_eq : es ≠ [] → s1.host.now.val = eff.val
  /-- Each expiry frees one active slot. -/
  active_slots : activeSlots mem s1 + es.length = activeSlots mem s
  /-- Each expiry owes at most one ICMP message. -/
  icmp_len_le : s1.host.icmp.len.val ≤ s.host.icmp.len.val + es.length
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
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q1
  /-- The expiry events take nothing, give nothing, and happen at the expiry time. -/
  io : ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e eff.val
  /-- Every event is the end of one reassembly, with what it owes. -/
  expiries : ∀ e ∈ es, ExpiryAt e eff.val
  /-- Every reassembly that remains is not yet due. -/
  not_due : ∀ kr ∈ q1.reasm, eff.val < kr.2.deadline
  /-- The records only grow (what is owed, sent and recorded). -/
  grows : Grows q q1
  limit_kept : LimitKept es s s1 q q1

/-- Full specification of `Ip.expire`: the reassemblies past their deadline end, whatever the ICMP queue
holds, and every one that remains is not yet due. -/
theorem ip_expire_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (eff : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunfq : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q1, ∃ es : List Whole.Ev, IpExpirePost mem c e4 e6 g4 g6 s q eff s1 q1 es := by
  obtain ⟨s1, q1, es, hloopPost⟩ :=
    ip_expire_loop_spec mem c e4 e6 g4 g6 eff s.reasm.count.val s q 0#usize
      (by simp) (by simp) hinv hinv6 hunfq heff_ge heff_lt (fun _ _ j hj => by simp at hj)
  have hloop := hloopPost.run; have hinv1 := hloopPost.inv; have hinv6_1 := hloopPost.inv6
  have hww1 := hloopPost.want_wake_eq; have hcnt1 := hloopPost.icmp_count_eq
  have hnil1 := hloopPost.none_expired; have hcons1 := hloopPost.now_eq
  have hact1 := hloopPost.active_slots; have hlen1 := hloopPost.icmp_len_le
  have hsub1 := hloopPost.reasm_sub; have hscan1 := hloopPost.scanned; have hruns1 := hloopPost.runs
  have hio1 := hloopPost.io; have hgrow1 := hloopPost.grows
  have hexp_ok : Ip.expire mem s eff = ok s1 := by
    unfold Ip.expire
    rw [call_time_eq, bind_ok, callNow_of_lt heff_lt, hloop, bind_ok]
    rfl
  -- every reassembly that remains is not yet due
  have hndue : ∀ kr ∈ q1.reasm, eff.val < kr.2.deadline := by
    intro kr hkr
    obtain ⟨ss1, bs1, hsl1⟩ := hinv1.reasm.wf.memSlices
    have hss1 := hsl1.slots_ref
    have hbs1 := hsl1.memory_ref
    obtain ⟨_, _, hqr_act⟩ := hinv1.reasm.matchSlices ss1 bs1 hss1 hbs1
    obtain ⟨i, hs⟩ := hqr_act kr.1 kr.2 hkr
    have hi := hs.lt_count; have hilen := hs.lt_len; have hact := hs.active
    have hm := hs.slot_matches
    have := hscan1 ss1 hss1 i hi hilen hact
    rw [hm.firstEq, ← hm.timeoutEq] at this
    exact this
  refine ⟨s1, q1, es,
      { run := hexp_ok, inv := hinv1, inv6 := hinv6_1, count_eq := hloopPost.count_eq,
        data_max_eq := hloopPost.data_max_eq, sent4_eq := hloopPost.sent4_eq, want_wake_eq := hww1,
        ident4_wake_eq := hloopPost.ident4_wake_eq, deferred_eq := hloopPost.deferred_eq,
        retry_eq := hloopPost.retry_eq, icmp_count_eq := hcnt1,
        none_expired := hnil1, now_eq := hcons1, active_slots := hact1, icmp_len_le := hlen1,
        reasm_sub := hsub1, earliest_after := ?_, earliest_late := ?_, progress := ?_, runs := hruns1, io := hio1, expiries := hloopPost.expiries,
        not_due := hndue, grows := hgrow1, limit_kept := hloopPost.limit_kept }⟩
  · intro hlt_m1
    obtain ⟨ss1, bs1, hsl1⟩ := hinv1.reasm.wf.memSlices
    have hss1 := hsl1.slots_ref
    have hbs1 := hsl1.memory_ref
    have hcnt1_le := hsl1.count_le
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
    rw [hmatch.firstEq, ← hmatch.timeoutEq] at hlt
    have hdl := hmatch.deadlineEq
    unfold slotWake
    by_cases hdm : (ss1.val[j]'hjlen).deadline.val < U64.max
    · have hne : (ss1.val[j]'hjlen).deadline.val ≠ U64.max := by omega
      simp only [hne, ↓reduceIte]
      rw [hdl] at hdm ⊢
      have : (min U64.max (r_ent.deadline)) =
          r_ent.deadline := by
        rw [Nat.min_def]; split_ifs with h <;> omega
      rw [this]; omega
    · have hle : (ss1.val[j]'hjlen).deadline.val ≤ U64.max := by scalar_tac
      have heq : (ss1.val[j]'hjlen).deadline.val = U64.max := by omega
      simp only [heq, ↓reduceIte]; omega
  · intro hlt_m1
    have h2max : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
    suffices hs : U64.max - 2 < s1.reasm.earliest.val by omega
    obtain ⟨ss1, bs1, hsl1⟩ := hinv1.reasm.wf.memSlices
    have hss1 := hsl1.slots_ref
    have hbs1 := hsl1.memory_ref
    have hcnt1_le := hsl1.count_le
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
    rw [hmatch.firstEq, ← hmatch.timeoutEq] at hlt
    have hdl := hmatch.deadlineEq
    unfold slotWake
    by_cases hdm : (ss1.val[j]'hjlen).deadline.val < U64.max
    · have hne : (ss1.val[j]'hjlen).deadline.val ≠ U64.max := by omega
      simp only [hne, ↓reduceIte]
      rw [hdl] at hdm ⊢
      have : (min U64.max (r_ent.deadline)) =
          r_ent.deadline := by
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
      Option (fictionet_core.addresses.Address × fictionet_core.layer.Retry) × U64) :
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
