import TcpEngineRefines.Rel
import TcpEngineRefines.WindowOps
import TcpEngineSpec.HeldBlocks

/-! # How many SACK blocks a segment carries, and the payload limit

RFC 2018 section 4 and RFC 9293 section 3.7.1. `TcpSpec.reportBlocks`
lists the held runs a segment reports, at most as many as its option space
holds; `TcpSpec.payloadLimit` takes their option octets off the MSS. The
engine never builds that list to size a segment: `report_count` is the
least of the budget and the window's cached count of runs
(`receive::Window::runs`), and `payload_limit` subtracts its octets.

- `units_length`: the maximal runs of a set of positions are as many as
  the positions whose predecessor is not in the set (one start per run).
- `heldRuns_blocks`: the window's count of runs is the number of the
  spec's held blocks (`TcpSpec.heldBlocks`), given the spec's own
  `Tcb.HeldWf` fact that every held position is after RCV.NXT.
- `reportBlocks_length`: the spec's list has the least of its budget and
  the number of held blocks (the triggering and repeated blocks are held
  blocks, so `eraseDups` leaves exactly the held blocks).
- `report_budget_spec`, `report_count_read`, `payload_limit_spec`: the
  translated functions against those values, from `Body`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp

namespace TcpEngineRefines

/-! ## Runs of positions -/

/-- Two members of a pairwise-related list are equal or related one way. -/
theorem pairwise_cases {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b ∨ R b a
  | [], _, _, _, ha, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha1 <;> rcases List.mem_cons.mp hb with rfl | hb1
    · exact .inl rfl
    · exact .inr (.inl (h.1 _ hb1))
    · exact .inr (.inr (h.1 _ ha1))
    · exact pairwise_cases h.2 ha1 hb1

/-- The maximal runs of the positions `ks` (`mergeBlocks` of unit
intervals) are as many as the positions of `ks` whose predecessor is not in
`ks`: each run starts at one of them. -/
theorem units_length (ks : List Int) :
    (TcpSpec.mergeBlocks (ks.map fun k => (k, k + 1))).length =
      (ks.toFinset.filter (fun p => p - 1 ∉ ks)).card := by
  obtain ⟨ne, apart, cov⟩ := TcpSpec.mergeBlocks_units ks
  generalize TcpSpec.mergeBlocks (ks.map fun k => (k, k + 1)) = bl at ne apart cov
  have nd : (bl.map Prod.fst).Nodup := by
    refine List.pairwise_map.mpr (apart.imp_of_mem fun ha _ h => ?_)
    have := ne _ ha
    omega
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup nd]
  congr 1
  ext p
  simp only [List.mem_toFinset, Finset.mem_filter, List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(cov b.1).mpr ⟨b, hb, le_refl _, ne b hb⟩, fun h => ?_⟩
    obtain ⟨c, hc, h1, h2⟩ := (cov _).mp h
    rcases pairwise_cases apart hb hc with rfl | h | h
    · omega
    · have := ne b hb; omega
    · omega
  · rintro ⟨hp, hq⟩
    obtain ⟨b, hb, h1, h2⟩ := (cov p).mp hp
    refine ⟨b, hb, ?_⟩
    by_contra hne
    exact hq ((cov _).mpr ⟨b, hb, by omega, by omega⟩)

/-! ## The window's runs -/

/-- The positions of `heldFrom`: the set slots of `[base, base + k)`, as
spec positions. -/
theorem heldFrom_mem (n : Nat) (l : List U64) (bytes : List U8) :
    ∀ k base (q : Int), q ∈ (heldFrom n l bytes base k).map Prod.fst ↔
      ∃ p, base ≤ p ∧ p < base + k ∧ bitOf l (p % n) = true ∧ q = (p : Int) - 2 ^ 32 := by
  intro k
  induction k with
  | zero =>
    intro base q
    simp only [heldFrom, List.map_nil, List.not_mem_nil, false_iff, not_exists, not_and]
    intro p h1 h2
    omega
  | succ k ih =>
    intro base q
    have step : ∀ (q : Int), (∃ p, base + 1 ≤ p ∧ p < base + 1 + k ∧ bitOf l (p % n) = true ∧
        q = (p : Int) - 2 ^ 32) →
        ∃ p, base ≤ p ∧ p < base + (k + 1) ∧ bitOf l (p % n) = true ∧ q = (p : Int) - 2 ^ 32 := by
      rintro q ⟨p, h1, h2, h3, h4⟩
      exact ⟨p, by omega, by omega, h3, h4⟩
    unfold heldFrom
    split
    · next hb =>
      rw [List.map_cons, List.mem_cons, ih]
      constructor
      · rintro (h | h)
        · exact ⟨base, le_refl _, by omega, hb, h⟩
        · exact step q h
      · rintro ⟨p, h1, h2, h3, h4⟩
        by_cases hp : p = base
        · subst hp; exact .inl h4
        · exact .inr ⟨p, by omega, by omega, h3, h4⟩
    · next hb =>
      rw [ih]
      constructor
      · exact step q
      · rintro ⟨p, h1, h2, h3, h4⟩
        have hp : p ≠ base := by
          rintro rfl
          exact hb h3
        exact ⟨p, by omega, by omega, h3, h4⟩

/-- The run starts among `heldFrom`'s positions are the window's run
starts in `[base, base + k)`, when the slot of `base` is clear. -/
theorem heldFrom_starts (n : Nat) (l : List U64) (bytes : List U8) (base k : Nat) (hn : 0 < n)
    (clear : 0 < k → bitOf l (base % n) = false) :
    (((heldFrom n l bytes base k).map Prod.fst).toFinset.filter
      (fun q => q - 1 ∉ (heldFrom n l bytes base k).map Prod.fst)).card =
      startsIn n l base (base + k) := by
  generalize hks : (heldFrom n l bytes base k).map Prod.fst = ks
  have mem := fun q => (heldFrom_mem n l bytes k base q)
  rw [hks] at mem
  let f : Nat → Int := fun p => (p : Int) - 2 ^ 32
  have inj : Function.Injective f := fun a b h => by simp only [f] at h; omega
  have eq : ks.toFinset.filter (fun q => q - 1 ∉ ks) =
      ((Finset.Ico base (base + k)).filter (fun p => runStart n l p = true)).map ⟨f, inj⟩ := by
    ext q
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_map, Finset.mem_Ico,
      Function.Embedding.coeFn_mk, mem]
    constructor
    · rintro ⟨⟨p, h1, h2, h3, rfl⟩, h4⟩
      refine ⟨p, ⟨⟨h1, h2⟩, ?_⟩, rfl⟩
      have hp : base < p := by
        rcases Nat.lt_or_ge base p with h | h
        · exact h
        · have : p = base := by omega
          subst this
          rw [clear (by omega)] at h3
          exact absurd h3 (by decide)
      unfold runStart
      rw [h3, Bool.true_and, Bool.not_eq_true']
      rcases hb : bitOf l ((p + n - 1) % n) with _ | _
      · rfl
      · exact absurd ⟨p - 1, by omega, by omega,
          by rw [show p - 1 = (p + n - 1) - n by omega, ← Nat.mod_eq_sub_mod (by omega)]; exact hb,
          by show (p : Int) - 2 ^ 32 - 1 = ((p - 1 : Nat) : Int) - 2 ^ 32; omega⟩ h4
    · rintro ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      unfold runStart at h3
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h3
      refine ⟨⟨p, h1, h2, h3.1, rfl⟩, ?_⟩
      rintro ⟨p', h1', h2', h3', h4'⟩
      have h4'' : (p : Int) - 2 ^ 32 - 1 = (p' : Int) - 2 ^ 32 := h4'
      have p1 : 1 ≤ p := by omega
      have hp : p' = p - 1 := by omega
      subst hp
      have : (p + n - 1) % n = (p - 1) % n := by
        rw [show p + n - 1 = (p - 1) + n by omega, Nat.add_mod_right]
      rw [this, h3'] at h3
      exact absurd h3.2 (by decide)
  rw [eq, Finset.card_map, Finset.card_filter]
  unfold startsIn
  apply Finset.sum_congr rfl
  intro p _
  cases runStart n l p <;> rfl

/-- RFC 2018 section 4: the window's count of held runs is the number of
the spec's held blocks. `above` is part of the spec's `Tcb.HeldWf` (text at
RCV.NXT is taken at once, so it is never held). -/
theorem heldRuns_blocks {N WORDS : Usize} {w : receive.Window N WORDS} {t : TcpSpec.Tcb}
    (v : WindowView w t) (above : ∀ e ∈ t.held, t.rcvNext < e.1) :
    heldRuns w = (TcpSpec.heldBlocks t).length := by
  have sh := v.shape
  have hN : 0 < N.val := by have := sh.some_words; have := sh.words; omega
  have eqb : TcpSpec.heldBlocks t = TcpSpec.mergeBlocks ((t.held.map Prod.fst).map fun k => (k, k + 1)) := by
    unfold TcpSpec.heldBlocks
    rw [List.map_map]
    rfl
  rw [eqb, units_length]
  have perm := v.held.map Prod.fst
  have hmem : ∀ q, q ∈ t.held.map Prod.fst ↔ q ∈ (heldList w).map Prod.fst := fun q => perm.mem_iff
  rw [List.toFinset_eq_of_perm _ _ perm]
  rw [Finset.filter_congr (q := fun q => q - 1 ∉ (heldList w).map Prod.fst)
    (fun q _ => by rw [hmem])]
  let c := w.start.val + w.ready.val
  have hk : c + (N.val - w.ready.val) = w.start.val + N.val := by have := sh.ready_le; omega
  unfold heldList
  rw [heldFrom_starts _ _ _ _ _ hN, hk, heldRuns_from w hN c,
    startsIn_split _ _ c (w.start.val + N.val) (c + N.val) (by have := sh.ready_le; omega) (by omega)]
  · -- The ready slots hold no bit, so no run starts there.
    have zero : startsIn N.val w.held.val (w.start.val + N.val) (c + N.val) = 0 := by
      unfold startsIn
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_Ico] at hp
      unfold runStart
      have hc := sh.ready_clear (p - N.val) (by omega) (by omega)
      rw [← Nat.mod_eq_sub_mod (by omega)] at hc
      rw [hc]
      rfl
    rw [zero, Nat.add_zero]
  · -- The slot of RCV.NXT is clear: a held octet there is after RCV.NXT.
    intro _
    rcases hb : bitOf w.held.val (c % N.val) with _ | _
    · rfl
    · exfalso
      have hin : ((c : Nat) : Int) - 2 ^ 32 ∈ (heldList w).map Prod.fst := by
        unfold heldList
        exact (heldFrom_mem _ _ _ _ _ _).mpr ⟨c, le_refl _, by omega, hb, rfl⟩
      obtain ⟨e, he, hfst⟩ := List.mem_map.mp ((hmem _).mpr hin)
      have h1 := above e he
      have h2 := v.next
      unfold nextPos at h2
      split at h2 <;> omega

/-! ## The spec's count -/

/-- `TcpSpec.reportBlocks`' `count`: how many blocks the option space holds. -/
def blockBudget (t : TcpSpec.Tcb) (withData : Bool) : Nat :=
  let headerBudget := t.pathMtu - (if t.ipv6 then 60 else 40) - t.ipOptionBytes -
    (if t.timestampsActive then 12 else 0)
  let budget := if withData then min headerBudget (t.congestion.mss - 1) else headerBudget
  min ((budget - 4) / 8) (if t.timestampsActive then 3 else 4)

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: xs => by
    rw [List.eraseDups_cons, List.nodup_cons]
    have : (xs.filter fun b => !b == a).length < xs.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ xs)
    refine ⟨fun h => ?_, eraseDups_nodup _⟩
    rw [List.mem_eraseDups, List.mem_filter] at h
    simp at h
termination_by l => l.length

/-- RFC 2018 section 4: the spec reports the least of its budget and the
number of held blocks. -/
theorem reportBlocks_length (t : TcpSpec.Tcb) (withData : Bool) :
    (TcpSpec.reportBlocks t withData).length =
      if t.sackPeer then min (blockBudget t withData) (TcpSpec.heldBlocks t).length else 0 := by
  unfold TcpSpec.reportBlocks
  cases hs : t.sackPeer
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_take]
    have nd : (TcpSpec.heldBlocks t).Nodup := by
      obtain ⟨ne, apart, -⟩ := TcpSpec.heldBlocks_runs t
      refine apart.imp_of_mem fun ha _ h heq => ?_
      subst heq
      have := ne _ ha
      omega
    generalize hl : (t.sackTrigger.toList.flatMap fun pos =>
        ((TcpSpec.heldBlocks t).find? fun b => b.1 ≤ pos && pos < b.2).toList) ++
      (t.sackHistory.filterMap fun old =>
        (TcpSpec.heldBlocks t).find? fun b => b.1 ≤ old.1 && old.2 ≤ b.2) = pre
    have sub : ∀ x ∈ pre, x ∈ TcpSpec.heldBlocks t := by
      intro x hx
      rw [← hl] at hx
      simp only [List.mem_append, List.mem_flatMap, Option.mem_toList, List.mem_filterMap] at hx
      rcases hx with ⟨_, _, hx⟩ | ⟨_, _, hx⟩
      · exact List.mem_of_find?_eq_some hx
      · exact List.mem_of_find?_eq_some hx
    have len : (pre ++ TcpSpec.heldBlocks t).eraseDups.length = (TcpSpec.heldBlocks t).length := by
      rw [← List.toFinset_card_of_nodup (eraseDups_nodup _), ← List.toFinset_card_of_nodup nd]
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_eraseDups, List.mem_append]
      exact ⟨fun h => h.elim (sub x) id, .inr⟩
    rw [len]
    rfl

/-! ## The engine's count -/

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `ip_option_bytes` is `TcpSpec.Tcb.ipOptionBytes` (RFC 9293 section 3.7.1). -/
theorem ip_option_bytes_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services) :
    ∃ r, rules.TcpConnection.ip_option_bytes W.asRef W.asMut W.clone W.services s = ok r ∧
      r.val = t.ipOptionBytes := by
  obtain ⟨n, hn, hv⟩ := W.options s.services s.tcb.source_route serves
  refine ⟨UScalar.cast .U64 n, ?_, ?_⟩
  · unfold rules.TcpConnection.ip_option_bytes
    rw [hn, bind_ok]
  · rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by have := n.hBounds; simp only [UScalarTy.numBits] at *; omega),
      hv, TcpSpec.Tcb.ipOptionBytes, body.options, body.tcb.sourceRoute]

/-- `report_budget` is `TcpSpec.reportBlocks`' `count`. -/
theorem report_budget_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services) (wd : Bool) :
    ∃ r, rules.TcpConnection.report_budget W.asRef W.asMut W.clone W.services s wd = ok r ∧
      r.val = blockBudget t wd := by
  have r := body.tcb
  obtain ⟨o, ho, hov⟩ := ip_option_bytes_spec W body serves
  have mss : s.tcb.congestion.mss.val = t.congestion.mss := by rw [← r.congestion]; rfl
  obtain ⟨hd, hhd, hhdv⟩ := TableProofs.ok_of_spec
    (sub0_spec s.tcb.path_mtu (if s.tcb.ipv6 then 60#u64 else 40#u64))
  obtain ⟨i2, hi2, hi2v⟩ := TableProofs.ok_of_spec (sub0_spec hd o)
  obtain ⟨hb, hhb, hhbv⟩ := TableProofs.ok_of_spec
    (sub0_spec i2 (if s.tcb.timestamps_active then 12#u64 else 0#u64))
  obtain ⟨m1, hm1, hm1v⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.congestion.mss 1#u64)
  obtain ⟨mb, hmb, hmbv⟩ := TableProofs.ok_of_spec (min64_spec hb m1)
  let budget := if wd then mb else hb
  obtain ⟨b4, hb4, hb4v⟩ := TableProofs.ok_of_spec (sub0_spec budget 4#u64)
  obtain ⟨q, hq, hqv⟩ := TableProofs.ok_of_spec (U64.div_spec b4 (y := 8#u64) (by decide))
  obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec
    (min64_spec q (if s.tcb.timestamps_active then 3#u64 else 4#u64))
  refine ⟨c, ?_, ?_⟩
  · unfold rules.TcpConnection.report_budget
    have e1 : (if s.tcb.ipv6 then ok 60#u64 else ok 40#u64 : Result U64) =
        ok (if s.tcb.ipv6 then 60#u64 else 40#u64) := by split <;> rfl
    have e2 : (if s.tcb.timestamps_active then ok 12#u64 else ok 0#u64 : Result U64) =
        ok (if s.tcb.timestamps_active then 12#u64 else 0#u64) := by split <;> rfl
    have e3 : (if s.tcb.timestamps_active then ok 3#u64 else ok 4#u64 : Result U64) =
        ok (if s.tcb.timestamps_active then 3#u64 else 4#u64) := by split <;> rfl
    have e4 : (if wd then (do let i3 ← control.sub0 s.tcb.congestion.mss 1#u64; control.min64 hb i3)
        else ok hb) = ok budget := by
      cases wd
      · rfl
      · simp only [↓reduceIte, hm1, bind_ok, hmb, budget]
    simp only [e1, e2, e3, bind_ok, hhd, ho, hi2, hhb, e4, hb4, hq, hc]
  · have hpm : s.tcb.path_mtu.val = t.pathMtu := r.pathMtu
    have h6 : (if s.tcb.ipv6 then 60#u64 else 40#u64).val = if t.ipv6 then 60 else 40 := by
      rw [← r.ipv6]; split <;> rfl
    have h12 : (if s.tcb.timestamps_active then 12#u64 else 0#u64).val =
        if t.timestampsActive then 12 else 0 := by
      rw [← r.timestampsActive]; split <;> rfl
    have h3 : (if s.tcb.timestamps_active then 3#u64 else 4#u64).val =
        if t.timestampsActive then 3 else 4 := by
      rw [← r.timestampsActive]; split <;> rfl
    have hbud : budget.val = if wd then min hb.val (t.congestion.mss - 1) else hb.val := by
      cases wd
      · rfl
      · show mb.val = _
        rw [hmbv, hm1v, mss]; rfl
    rw [hcv, hqv, hb4v, hbud, hhbv, hi2v, hhdv, hov, hpm, h6, h12, h3]
    rfl

/-- RFC 2018 section 4: `report_count` is the length of the spec's
`reportBlocks`. -/
theorem report_count_read (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) (wd : Bool) :
    ∃ r, rules.TcpConnection.report_count W.asRef W.asMut W.clone W.services s wd = ok r ∧
      r.val = (TcpSpec.reportBlocks t wd).length := by
  obtain ⟨b, hb, hbv⟩ := report_budget_spec W body serves wd
  obtain ⟨r, hr, hrv⟩ := report_count_spec W.asRef W.asMut W.clone W.services s wd b hb
    body.window.runs
  refine ⟨r, hr, ?_⟩
  rw [hrv, reportBlocks_length, hbv, heldRuns_blocks body.window above, body.tcb.sackPeer]

/-- RFC 9293 section 3.7.1: `payload_limit` is `TcpSpec.payloadLimit`. -/
theorem payload_limit_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (serves : W.Serves s.services)
    (above : ∀ e ∈ t.held, t.rcvNext < e.1) :
    ∃ r, rules.TcpConnection.payload_limit W.asRef W.asMut W.clone W.services s = ok r ∧
      r.val = TcpSpec.payloadLimit t := by
  obtain ⟨n, hn, hnv⟩ := report_count_read W body serves above true
  have four : (TcpSpec.reportBlocks t true).length ≤ 4 := by
    have hb4 : blockBudget t true ≤ 4 := by
      unfold blockBudget
      exact le_trans (Nat.min_le_right _ _) (by split <;> omega)
    rw [reportBlocks_length]
    split <;> omega
  have mss : s.tcb.congestion.mss.val = t.congestion.mss := by rw [← body.tcb.congestion]; rfl
  have nv : n.val ≤ 4 := by omega
  by_cases h0 : n = 0#u64
  · obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.congestion.mss 0#u64)
    refine ⟨x, ?_, ?_⟩
    · unfold rules.TcpConnection.payload_limit
      simp only [hn, bind_ok, h0, ↓reduceIte, hx]
    · have : (TcpSpec.reportBlocks t true).length = 0 := by rw [← hnv, h0]; rfl
      show _ = t.congestion.mss - (if (TcpSpec.reportBlocks t true).isEmpty then 0
        else 4 + 8 * (TcpSpec.reportBlocks t true).length)
      rw [hxv, mss, List.isEmpty_iff_length_eq_zero.mpr this]
      rfl
  · have hn0 : n.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (U64.mul_spec (x := 8#u64) (y := n)
      (by simp only [U64.max_eq]; scalar_tac))
    obtain ⟨a, ha, hav⟩ := TableProofs.ok_of_spec (U64.add_spec (x := 4#u64) (y := m)
      (by simp only [U64.max_eq]; scalar_tac))
    obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.congestion.mss a)
    refine ⟨x, ?_, ?_⟩
    · unfold rules.TcpConnection.payload_limit
      simp only [hn, bind_ok, h0, ↓reduceIte, hm, ha, hx]
    · have ne : (TcpSpec.reportBlocks t true).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        exact List.exists_mem_of_length_pos (by omega)
      show _ = t.congestion.mss - (if (TcpSpec.reportBlocks t true).isEmpty then 0
        else 4 + 8 * (TcpSpec.reportBlocks t true).length)
      rw [hxv, mss, ne, hav, hmv, hnv]
      rfl

#print axioms units_length
#print axioms heldRuns_blocks
#print axioms reportBlocks_length
#print axioms report_budget_spec
#print axioms report_count_read
#print axioms payload_limit_spec

end TcpEngineRefines
