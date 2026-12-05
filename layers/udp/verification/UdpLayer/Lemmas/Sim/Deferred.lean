import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Rfc.SendQueue

/-! # Deferred sends

`clear_deferred_spec` states `Udp::clear_deferred`; `select_sender_spec` is the
sender selection `pull` and `prepare` share: it clears the deferrals when
`now` is not `deferred_at` and selects the next ready row, keeping `Sim`;
`wake_deferred_loop_spec` states the loop of `wake_deferred`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

/-- `Udp.clear_deferred_loop` clears `deferred := false` on every populated socket
from `at'` up to `count`, preserving row count, slot count, and all other fields. -/
theorem clear_deferred_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) (count : Usize) :
    ∀ (k : Nat) (at' : Usize) (rows : R), count.val - at'.val = k → at'.val ≤ count.val →
      rowsI.count rows = ok count →
      ∃ rows', Udp.clear_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
          rows count at' = ok rows' ∧
        rowsI.count rows' = ok count ∧
        Udp.Host.udpSlotCount rowsI rows' = Udp.Host.udpSlotCount rowsI rows ∧
        (∀ i, i.val < at'.val → rowsI.row rows' i = rowsI.row rows i) ∧
        (∀ i, at'.val ≤ i.val → i.val < count.val →
          (rowsI.row rows i = ok none → rowsI.row rows' i = ok none) ∧
          (∀ sock, rowsI.row rows i = ok (some sock) →
            rowsI.row rows' i = ok (some { sock with deferred := false }))) := by
  intro k
  induction k with
  | zero =>
    intro at' rows hk hle hcnt
    have hlt : ¬ at' < count := by scalar_tac
    refine ⟨rows, by rw [Udp.clear_deferred_loop]; simp [hlt], hcnt, rfl, fun _ _ => rfl,
      fun i hi1 hi2 => by omega⟩
  | succ k ih =>
    intro at' rows hk hle hcnt
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, back, hro, hrm⟩ := hRows.1.1 rows at'
    rcases o with _ | sock
    · have hback := hRows.2.2 rows at' back hrm
      obtain ⟨rows', hloop, hcnt', hslots', hpre, hpost⟩ :=
        ih at1 rows (by omega) (by omega) hcnt
      refine ⟨rows', by rw [Udp.clear_deferred_loop]; simp [hlt, hrm, hback, hat1, hloop],
        hcnt', hslots', fun i hi => hpre i (by omega), fun i hi1 hi2 => ?_⟩
      by_cases e : i = at'
      · subst e
        exact ⟨fun _ => (hpre i (by omega)).trans hro, fun sock hs => by rw [hro] at hs; simp at hs⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact hpost i (by omega) hi2
    · set sock1 : Socket M P := { sock with deferred := false } with hsock1
      obtain ⟨hcnt1, hrow1⟩ := hRows.1.2 rows at' sock back hrm sock1
      have hslots1 : Udp.Host.udpSlotCount rowsI (back (some sock1)) =
          Udp.Host.udpSlotCount rowsI rows :=
        udpSlotCount_row_mut rowsI hRows hcnt hro hrm
      obtain ⟨rows', hloop, hcnt', hslots', hpre, hpost⟩ :=
        ih at1 (back (some sock1)) (by omega) (by omega) (by rw [hcnt1, hcnt])
      refine ⟨rows', ?_, hcnt', by rw [hslots', hslots1], fun i hi => ?_, fun i hi1 hi2 => ?_⟩
      · rw [Udp.clear_deferred_loop]
        simp [hlt, hrm, hat1, hsock1]
        exact hloop
      · rw [hpre i (by omega), hrow1, ite_eq_right (fun e => by subst e; omega)]
      · by_cases e : i = at'
        · subst e
          refine ⟨fun h => by rw [hro] at h; simp at h, fun sock' hs => ?_⟩
          rw [hro, Result.ok.injEq, Option.some.injEq] at hs; subst hs
          rw [hpre i (by omega), hrow1]; simp [hsock1]
        · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
          have hri := hpost i (by omega) hi2
          rw [hrow1, ite_eq_right e] at hri
          exact hri

/-- `Udp.clear_deferred` clears `deferred_at` to `U64.MAX` and clears `deferred`
on every populated socket, preserving `Sim` with no RFC state change. -/
theorem clear_deferred_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI refA BOOT c s q ups n) :
    ∃ s',
      Udp.clear_deferred (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s = ok s' ∧
      Sim refM refP rowsI refA BOOT c s' q ups n ∧
      s'.deferred_at = core.num.U64.MAX ∧
      s'.turn = s.turn ∧ s'.chosen = s.chosen ∧
      s'.send_error = s.send_error ∧ s'.send_error_at = s.send_error_at ∧
      (∀ i, i.val < n.val →
        (rowsI.row s.rows i = ok none → rowsI.row s'.rows i = ok none) ∧
        (∀ sock, rowsI.row s.rows i = ok (some sock) →
          rowsI.row s'.rows i = ok (some { sock with deferred := false }))) := by
  obtain ⟨rows', hloop, hcnt', hslots', -, hpost⟩ :=
    clear_deferred_loop_spec (X := X) refM mutM refP mutP rowsI refA BOOT hRows n n.val 0#usize s.rows
      (by simp) (by simp) hs.count
  have hrow_rel : ∀ i, i.val < n.val →
      (rowsI.row s.rows i = ok none → rowsI.row rows' i = ok none) ∧
      (∀ sock, rowsI.row s.rows i = ok (some sock) →
        rowsI.row rows' i = ok (some { sock with deferred := false })) :=
    fun i hi => hpost i (by simp) hi
  have hrow_back : ∀ i s', i.val < n.val → rowsI.row rows' i = ok (some s') →
      ∃ s0, rowsI.row s.rows i = ok (some s0) ∧ s' = { s0 with deferred := false } := by
    intro i s' hi hsi
    obtain ⟨o, -, hro, -⟩ := hRows.1.1 s.rows i
    rcases o with _ | s0
    · rw [(hrow_rel i hi).1 hro] at hsi; simp at hsi
    · have h1 := (hrow_rel i hi).2 s0 hro
      rw [h1, Result.ok.injEq, Option.some.injEq] at hsi
      exact ⟨s0, hro, hsi.symm⟩
  have hrow_none_back : ∀ i, i.val < n.val → rowsI.row rows' i = ok none →
      rowsI.row s.rows i = ok none := by
    intro i hi hni
    obtain ⟨o, -, hro, -⟩ := hRows.1.1 s.rows i
    rcases o with _ | s0
    · exact hro
    · rw [(hrow_rel i hi).2 s0 hro] at hni; simp at hni
  refine ⟨{ s with rows := rows', deferred_at := core.num.U64.MAX }, ?_, ?_, rfl, rfl, rfl, rfl, rfl, hrow_rel⟩
  · unfold Udp.clear_deferred
    simp [hs.count, hloop]
  · obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    refine ⟨hs.config, hs.ephemeral, hcnt', by rw [hslots', hs.slots], ?_, hs.nodup, ?_,
      hs.heldPorts, hs.errs, hs.sentBound, ?_, hs.far,
      boot_congr hs.boot rfl
        (fun i s0 hi hro => ⟨_, (hrow_rel i hi).2 s0 hro, rfl, rfl, rfl, rfl⟩)
        (fun i s' hi hro' => by
          obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hro'
          exact ⟨s0, hro, rfl, rfl, rfl, rfl⟩), hs.bootstrapMode⟩
    · intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, s0, hi, hro, hp0, hp⟩
        exact ⟨i, { s0 with deferred := false }, hi, (hrow_rel i hi).2 s0 hro, hp0, hp⟩
      · rintro ⟨i, s', hi, hro', hp0, hp⟩
        obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hro'
        exact ⟨i, s0, hi, hro, hp0, hp⟩
    · intro i j si sj hi hj hsi hsj hpi hpj hij
      obtain ⟨si0, hsi0, rfl⟩ := hrow_back i si hi hsi
      obtain ⟨sj0, hsj0, rfl⟩ := hrow_back j sj hj hsj
      exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 hpi hpj hij
    · refine ⟨g, fun i s' hi hsi => ?_, fun i hi hni => hgn i hi (hrow_none_back i hi hni), hperm⟩
      obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hsi
      exact row_deferred_congr (hg i s0 hi hro) false

/-- `Udp.next_sender_deferred_loop` scans `count` rows starting at `a0`,
returning the first populated row with `tx.len > 0` and `deferred = false`. -/
theorem next_sender_deferred_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (t : R) (count : Usize) (a0 : Nat) (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' seen : Usize), count.val - seen.val = k → seen.val ≤ count.val →
      (seen.val < count.val → at'.val = (a0 + seen.val) % count.val) →
      ∃ r, Udp.next_sender_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
          t count at' seen = ok r ∧
        match r with
        | some j => j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ s.deferred = false
        | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
            j.val = (a0 + k') % count.val → ∀ s, rowsI.row t j = ok (some s) →
            s.tx.len = 0#usize ∨ s.deferred = true := by
  intro k
  induction k with
  | zero =>
    intro at' seen hk _ _
    refine ⟨none, ?_, fun k' hk1 hk2 => by omega⟩
    rw [Udp.next_sender_deferred_loop]
    have : ¬ seen < count := by scalar_tac
    simp only [this, ↓reduceIte]
  | succ k ih =>
    intro at' seen hk hle hat
    have hlt : seen < count := by scalar_tac
    have hatv := hat (by scalar_tac)
    have hc0 : 0 < count.val := by scalar_tac
    have hatlt : at'.val < count.val := by rw [hatv]; exact Nat.mod_lt _ hc0
    obtain ⟨seen1, hs1, hs1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨at1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hs1v ha1v
    have hnext : ∃ nx : Usize,
        (if at1 = count then
          Udp.next_sender_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
            t count 0#usize seen1
        else
          Udp.next_sender_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
            t count at1 seen1) =
          Udp.next_sender_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
            t count nx seen1 ∧
        (seen1.val < count.val → nx.val = (a0 + seen1.val) % count.val) := by
      by_cases he : at1 = count
      · refine ⟨0#usize, by simp [he], fun _ => ?_⟩
        have hv : at1.val = count.val := by rw [he]
        have : (a0 + seen.val) % count.val + 1 = count.val := by rw [← hatv]; omega
        have hd := Nat.div_add_mod (a0 + seen.val) count.val
        have e : a0 + seen.val + 1 = count.val * ((a0 + seen.val) / count.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        show (0#usize).val = _
        rw [hs1v, ← Nat.add_assoc, e, Nat.mul_mod_right]; rfl
      · refine ⟨at1, by simp [he], fun _ => ?_⟩
        have hv : at1.val ≠ count.val := fun e => he (UScalar.eq_of_val_eq e)
        rw [ha1v, hatv, hs1v, ← Nat.add_assoc]
        have h1 : (a0 + seen.val) % count.val + 1 < count.val := by rw [← hatv]; omega
        rw [Nat.add_mod (a0 + seen.val) 1, Nat.mod_eq_of_lt (a := 1) (by omega)]
        exact (Nat.mod_eq_of_lt h1).symm
    obtain ⟨nx, hnx, hnxv⟩ := hnext
    obtain ⟨r, hr, hm⟩ := ih nx seen1 (by omega) (by omega) hnxv
    obtain ⟨o, ho⟩ := hrow at'
    have rest : (∀ s, rowsI.row t at' = ok (some s) → s.tx.len = 0#usize ∨ s.deferred = true) →
        (match (generalizing := false) r with
          | some j => j.val < count.val ∧ ∃ s, rowsI.row t j = ok (some s) ∧
              s.tx.len ≠ 0#usize ∧ s.deferred = false
          | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
              j.val = (a0 + k') % count.val → ∀ s, rowsI.row t j = ok (some s) →
              s.tx.len = 0#usize ∨ s.deferred = true) := by
      intro hhere
      rcases r with _ | j
      · intro k' hk1 hk2 j hj s hs
        by_cases e : k' = seen.val
        · subst e
          have : j = at' := UScalar.eq_of_val_eq (by rw [hj, hatv])
          subst this
          exact hhere s hs
        · exact hm k' (by omega) hk2 j hj s hs
      · exact hm
    rcases o with _ | s
    · refine ⟨r, ?_, rest (fun s hs => by rw [ho] at hs; simp at hs)⟩
      rw [Udp.next_sender_deferred_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, hs1, ha1]
      rw [hnx, hr]
    · by_cases hlen : s.tx.len > 0#usize
      · have hne : s.tx.len ≠ 0#usize := by
          intro e; have : 0 < s.tx.len.val := hlen; rw [e] at this; simp at this
        cases hdef : s.deferred with
        | false =>
          refine ⟨some at', ?_, hatlt, s, ho, hne, hdef⟩
          rw [Udp.next_sender_deferred_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, Bool.false_eq_true]
        | true =>
          refine ⟨r, ?_, rest (fun s' hs' => ?_)⟩
          · rw [Udp.next_sender_deferred_loop]
            simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, hs1, ha1]
            rw [hnx, hr]
          · rw [ho, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'
            exact Or.inr hdef
      · have hlenv : s.tx.len.val = 0 := by
          have : ¬ (0 < s.tx.len.val) := hlen; omega
        refine ⟨r, ?_, rest (fun s' hs' => ?_)⟩
        · rw [Udp.next_sender_deferred_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hs1, ha1]
          rw [hnx, hr]
        · rw [ho, Result.ok.injEq, Option.some.injEq] at hs'; subst hs'
          exact Or.inl (UScalar.eq_of_val_eq (by rw [hlenv]; rfl))

/-- Shared sender-selection step used by both `Takes.pull` and `Layer.prepare`:
clears deferrals when `now ≠ deferred_at` and selects the next ready row,
preserving `Sim` and guaranteeing idempotence when re-evaluated at the same `now`. -/
theorem select_sender_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (hRows : RowsOk rowsI) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI refA BOOT c s q ups n) (now : U64) :
    ∃ s1 r,
      (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s
        ok (s, at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s now
        ok (u2, at1)) = ok (s1, r) ∧
      Sim refM refP rowsI refA BOOT c s1 q ups n ∧
      s1.send_error = s.send_error ∧ s1.send_error_at = s.send_error_at ∧
      s1.turn = s.turn ∧
      (s1.deferred_at = core.num.U64.MAX ∨ s1.deferred_at = now) ∧
      (s.deferred_at ≠ core.num.U64.MAX → now ≠ s.deferred_at → s1.deferred_at = core.num.U64.MAX) ∧
      (∀ u : Udp X M P R AD, u.rows = s1.rows → u.turn = s1.turn → u.deferred_at = s1.deferred_at →
        (if u.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) u
          ok (u, at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) u now
          ok (u2, at1)) = ok (u, r)) ∧
      match r with
      | some at' => at'.val < n.val ∧ ∃ sock, rowsI.row s1.rows at' = ok (some sock) ∧
          sock.tx.len ≠ 0#usize
      | none => ∀ i sock, i.val < n.val → rowsI.row s1.rows i = ok (some sock) →
          sock.tx.len = 0#usize ∨
            (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true) := by
  have hnext_of : ∀ (u : Udp X M P R AD), rowsI.count u.rows = ok n →
      ∃ r, Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) u = ok r ∧
        (∀ u' : Udp X M P R AD, u'.rows = u.rows → u'.turn = u.turn →
          Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) u' = ok r) ∧
        match r with
        | some at' => at'.val < n.val ∧ ∃ sock, rowsI.row u.rows at' = ok (some sock) ∧
            sock.tx.len ≠ 0#usize
        | none => ∀ i sock, i.val < n.val → rowsI.row u.rows i = ok (some sock) →
            sock.tx.len = 0#usize := by
    intro u hucnt
    have hrow : ∀ i, ∃ o, rowsI.row u.rows i = ok o := fun i => by
      obtain ⟨o, _, h, _⟩ := hRows.1.1 u.rows i; exact ⟨o, h⟩
    set a0 : Usize := if u.turn < n then u.turn else 0#usize with ha0
    obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := X) refM mutM refP mutP rowsI refA BOOT u.rows n a0.val
      hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
        simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
        rw [Nat.mod_eq_of_lt]
        rw [ha0]; split
        · scalar_tac
        · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
    have hns : ∀ u' : Udp X M P R AD, u'.rows = u.rows → u'.turn = u.turn →
        Udp.next_sender (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) u' = ok r := by
      intro u' hr' ht'
      unfold Udp.next_sender
      simp only [hr', ht', hucnt, bind_ok]
      rw [show (if u.turn < n then ok u.turn else ok 0#usize : Result Usize) = ok a0 by
        rw [ha0]; split <;> rfl, bind_ok]
      exact hr
    refine ⟨r, hns u rfl rfl, hns, ?_⟩
    rcases r with _ | at'
    · intro i sock hi hsi
      obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm sock hsi
    · exact hm
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · obtain ⟨r, hns, hns', hm⟩ := hnext_of s hs.count
    refine ⟨s, r, by simp [hdef, hns], hs, rfl, rfl, rfl, Or.inl hdef,
      fun h => absurd hdef h,
      fun u hr ht hd => by simp [hd, hdef, hns' u hr ht], ?_⟩
    rcases r with _ | at'
    · intro i sock hi hsi; exact Or.inl (hm i sock hi hsi)
    · exact hm
  · by_cases hnow : now = s.deferred_at
    · have hrow : ∀ i, ∃ o, rowsI.row s.rows i = ok o := fun i => by
        obtain ⟨o, _, h, _⟩ := hRows.1.1 s.rows i; exact ⟨o, h⟩
      set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
      obtain ⟨r, hr, hm⟩ := next_sender_deferred_loop_spec (X := X) refM mutM refP mutP rowsI refA BOOT
        s.rows n a0.val hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
          simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
          rw [Nat.mod_eq_of_lt]
          rw [ha0]; split
          · scalar_tac
          · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
      have hnsd : ∀ u' : Udp X M P R AD, u'.rows = s.rows → u'.turn = s.turn →
          Udp.next_sender_deferred (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) u' = ok r := by
        intro u' hr' ht'
        unfold Udp.next_sender_deferred
        simp only [hr', ht', hs.count, bind_ok]
        rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
          rw [ha0]; split <;> rfl, bind_ok]
        exact hr
      have hbne : (now != s.deferred_at) = false := by simp [hnow]
      refine ⟨s, r, ?_, hs, rfl, rfl, rfl, Or.inr hnow.symm,
        fun _ hne => absurd hnow hne, fun u hr' ht' hd' => ?_, ?_⟩
      · simp only [hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hbne, hnsd s rfl rfl]
      · simp only [hd', hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hd', hbne, hnsd u hr' ht']
      · rcases r with _ | at'
        · intro i sock hi hsi
          obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
          rcases hm k (by simp) hk i hkv.symm sock hsi with h0 | hd
          · exact Or.inl h0
          · exact Or.inr ⟨hnow.symm, hdef, hd⟩
        · exact ⟨hm.1, let ⟨sock, hsock, hne, _⟩ := hm.2; ⟨sock, hsock, hne⟩⟩
    · obtain ⟨s1, hclr, hsim1, hd1, ht1, -, hse1, hsea1, -⟩ :=
        clear_deferred_spec refM mutM refP mutP rowsI refA BOOT hRows hs
      obtain ⟨r, hns, hns', hm⟩ := hnext_of s1 hsim1.count
      have hbne : (now != s.deferred_at) = true := by simp [hnow]
      refine ⟨s1, r, ?_, hsim1, hse1, hsea1, ht1, Or.inl hd1, fun _ _ => hd1,
        fun u hr' ht' hd' => by simp [hd', hd1, hns' u hr' ht'], ?_⟩
      · simp only [hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hbne, hclr, hns]
      · rcases r with _ | at'
        · intro i sock hi hsi; exact Or.inl (hm i sock hi hsi)
        · exact hm

/-- `Udp.wake_deferred_loop` returns `0` if any non-deferred socket in `[at', count)`
has a queued datagram, `U64.MAX - 1` if only deferred sockets (or `anyDef`) do,
and `U64.MAX` otherwise. -/
theorem wake_deferred_loop_spec {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    (t : R) (count : Usize) (hrow : ∀ i, ∃ o, rowsI.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize) (anyDef : Bool), count.val - at'.val = k → at'.val ≤ count.val →
      ∃ w : U64,
        Udp.wake_deferred_loop (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD)
          t count anyDef at' = ok w ∧
        (w = core.num.U64.MAX →
          anyDef = false ∧
          ∀ i sock, at'.val ≤ i.val → i.val < count.val → rowsI.row t i = ok (some sock) →
            sock.tx.len = 0#usize) ∧
        ((∀ i sock, at'.val ≤ i.val → i.val < count.val → rowsI.row t i = ok (some sock) →
            sock.tx.len = 0#usize) → anyDef = false → w = core.num.U64.MAX) ∧
        ((∀ i sock, at'.val ≤ i.val → i.val < count.val → rowsI.row t i = ok (some sock) →
            sock.tx.len = 0#usize ∨ sock.deferred = true) →
          w ≠ core.num.U64.MAX → w.val = U64.max - 1) := by
  have hmax_sub : ∃ u : U64, core.num.U64.MAX - 1#u64 = ok u ∧ u.val = U64.max - 1 := by
    obtain ⟨u, hu, huv, -⟩ := ok_of_spec (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by
      simp [core.num.U64.MAX, U64.max_eq, U64.rMax]))
    refine ⟨u, hu, ?_⟩
    have hm : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    have h1 : (1#u64).val = 1 := rfl
    omega
  intro k
  induction k with
  | zero =>
    intro at' anyDef hk hle
    have hlt : ¬ at' < count := by scalar_tac
    cases anyDef with
    | false =>
      refine ⟨core.num.U64.MAX, by rw [Udp.wake_deferred_loop]; simp [hlt],
        fun _ => ⟨rfl, fun i _ h1 h2 => by omega⟩, fun _ _ => rfl,
        fun _ hne => absurd rfl hne⟩
    | true =>
      obtain ⟨u, hu, huv⟩ := hmax_sub
      have hune : u ≠ core.num.U64.MAX := fun e => by
        have := congrArg UScalar.val e
        rw [huv] at this
        simp [core.num.U64.MAX, U64.max_eq, U64.rMax] at this
      refine ⟨u, by rw [Udp.wake_deferred_loop]; simp [hlt, hu],
        fun e => absurd e hune, (fun _ h => by cases h), fun _ _ => huv⟩
  | succ k ih =>
    intro at' anyDef hk hle
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, ho⟩ := hrow at'
    rcases o with _ | s
    · obtain ⟨w, hw, h1, h2, h3⟩ := ih at1 anyDef (by omega) (by omega)
      refine ⟨w, by rw [Udp.wake_deferred_loop]; simp only [hlt, ↓reduceIte, ho, bind_ok, hat1, hw],
        ?_, ?_, ?_⟩
      · intro hwm
        obtain ⟨had, hall⟩ := h1 hwm
        refine ⟨had, fun i sock hi1 hi2 hsi => ?_⟩
        by_cases e : i = at'
        · subst e; rw [ho] at hsi; simp at hsi
        · exact hall i sock (by have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hi2 hsi
      · intro hall had
        exact h2 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) had
      · intro hall hne
        exact h3 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) hne
    · by_cases hlen : s.tx.len > 0#usize
      · have hne0 : s.tx.len ≠ 0#usize := by
          intro e; have : 0 < s.tx.len.val := hlen; rw [e] at this; simp at this
        cases hdef : s.deferred with
        | false =>
          have h0ne : (0#u64 : U64) ≠ core.num.U64.MAX := by decide
          refine ⟨0#u64, by
              rw [Udp.wake_deferred_loop]
              simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, Bool.false_eq_true],
            fun e => absurd e h0ne,
            fun hall _ => absurd (hall at' s (le_refl _) hltv ho) hne0,
            fun hall _ => by
              rcases hall at' s (le_refl _) hltv ho with h0 | hd
              · exact absurd h0 hne0
              · rw [hdef] at hd; cases hd⟩
        | true =>
          obtain ⟨w, hw, h1, h2, h3⟩ := ih at1 true (by omega) (by omega)
          refine ⟨w, by
              rw [Udp.wake_deferred_loop]
              simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, hat1, hw],
            (fun hwm => by obtain ⟨htr, -⟩ := h1 hwm; cases htr),
            fun hall _ => absurd (hall at' s (le_refl _) hltv ho) hne0,
            fun hall hne => h3 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) hne⟩
      · have hlen0 : s.tx.len = 0#usize := UScalar.eq_of_val_eq (by
          have : ¬ (0 < s.tx.len.val) := hlen; show s.tx.len.val = 0; omega)
        obtain ⟨w, hw, h1, h2, h3⟩ := ih at1 anyDef (by omega) (by omega)
        refine ⟨w, by
            rw [Udp.wake_deferred_loop]
            simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hat1, hw],
          ?_, ?_, ?_⟩
        · intro hwm
          obtain ⟨had, hall⟩ := h1 hwm
          refine ⟨had, fun i sock hi1 hi2 hsi => ?_⟩
          by_cases e : i = at'
          · subst e; rw [ho, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi; exact hlen0
          · exact hall i sock (by have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev); omega) hi2 hsi
        · intro hall had
          exact h2 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) had
        · intro hall hne
          exact h3 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) hne

end UdpLayerSim
