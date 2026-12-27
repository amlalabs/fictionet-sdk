import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Inv.Sim.Frame

/-! # Deferred sends

`clear_deferred_spec` states `Udp::clear_deferred`; `select_sender_spec` is the
sender selection `pull` and `prepare` share: it clears the deferrals when
`now` is not `deferred_at` and selects the next ready row, keeping `Sim`;
`wake_deferred_loop_spec` states the loop of `wake_deferred`, and
`wake_deferred_ready` that it answers `0` while a send waits that is not deferred. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `Udp.clear_deferred_loop` from `at'` leaves of the rows `rows`: the
rows `rows'` it answers, with the same count and slot count, the places before
`at'` unchanged, and each populated place from `at'` on its socket with
`deferred := false`. -/
structure ClearDeferredLoopOut (rows : R) (count at' : Usize) (rows' : R) : Prop where
  /-- The loop answers `rows'`. -/
  loop : Udp.clear_deferred_loop mem rows count at' = ok rows'
  /-- The row count. -/
  row_count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows' = ok count
  /-- The slot count. -/
  slots : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows' = Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows
  /-- The places before `at'`. -/
  before : ∀ i, i.val < at'.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i
  /-- The places from `at'` on. -/
  after : ∀ i, at'.val ≤ i.val → i.val < count.val →
    (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok none → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok none) ∧
    (∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some { sock with deferred := false }))

/-- `Udp.clear_deferred_loop` clears `deferred := false` on every populated socket
from `at'` up to `count`, preserving row count, slot count, and all other fields. -/
theorem clear_deferred_loop_spec
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (count : Usize) :
    ∀ (k : Nat) (at' : Usize) (rows : R), count.val - at'.val = k → at'.val ≤ count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok count →
      ∃ rows', ClearDeferredLoopOut mem rows count at' rows' := by
  intro k
  induction k with
  | zero =>
    intro at' rows hk hle hcnt
    have hlt : ¬ at' < count := by scalar_tac
    refine ⟨rows, { loop := (by rw [Udp.clear_deferred_loop]; simp [hlt]), row_count := hcnt, slots := rfl, before := (fun _ _ => rfl), after := (fun i hi1 hi2 => by omega) }⟩
  | succ k ih =>
    intro at' rows hk hle hcnt
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, back, hrowAt⟩ := hRows.law.agree rows at'
    have hro := hrowAt.row
    have hrm := hrowAt.row_mut
    rcases o with _ | sock
    · have hback := hRows.none_back rows at' back hrm
      obtain ⟨rows', hcl'⟩ :=
        ih at1 rows (by omega) (by omega) hcnt
      have hloop := hcl'.loop
      have hpre := hcl'.before
      have hpost := hcl'.after
      refine ⟨rows', { hcl' with loop := (by rw [Udp.clear_deferred_loop]; simp [hlt, hrm, hback, hat1, hloop]), before := (fun i hi => hpre i (by omega)), after := (fun i hi1 hi2 => ?_) }⟩
      by_cases e : i = at'
      · subst e
        exact ⟨fun _ => (hpre i (by omega)).trans hro, fun sock hs => by rw [hro] at hs; simp at hs⟩
      · have : i.val ≠ at'.val := fun ev => e (UScalar.eq_of_val_eq ev)
        exact hpost i (by omega) hi2
    · set sock1 : Socket M P := { sock with deferred := false } with hsock1
      have hwrit := hRows.law.write rows at' sock back hrm sock1
      have hcnt1 := hwrit.count
      have hrow1 := hwrit.rows
      have hslots1 : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some sock1)) =
          Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst rows :=
        udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hcnt hro hrm
      obtain ⟨rows', hcl⟩ :=
        ih at1 (back (some sock1)) (by omega) (by omega) (by rw [hcnt1, hcnt])
      have hloop := hcl.loop
      have hslots' := hcl.slots
      have hpre := hcl.before
      have hpost := hcl.after
      refine ⟨rows', { hcl with loop := ?_, slots := (by rw [hslots', hslots1]), before := (fun i hi => ?_), after := (fun i hi1 hi2 => ?_) }⟩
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

/-- What `Udp.clear_deferred` leaves of the state `s`: `s'`, still standing
for `q` (`Sim`), with `deferred_at` cleared, the turn, the chosen row and the
pending error kept, and each populated row's socket with `deferred := false`. -/
structure ClearDeferredOut (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up')
    (n : Usize) (s' : Udp X M P R AD) : Prop where
  /-- `clear_deferred` answers `s'`. -/
  clear : Udp.clear_deferred mem s = ok s'
  /-- `s'` stands for `q`. -/
  sim : Sim mem c s' q ups n
  /-- `deferred_at` is cleared. -/
  deferred_at : s'.deferred_at = core.num.U64.MAX
  /-- The turn. -/
  turn : s'.turn = s.turn
  /-- The chosen row. -/
  chosen : s'.chosen = s.chosen
  /-- The pending IP SEND error. -/
  send_error : s'.send_error = s.send_error
  /-- Where the pending error was. -/
  send_error_at : s'.send_error_at = s.send_error_at
  /-- Each place's socket, `deferred := false`. -/
  rows : ∀ i, i.val < n.val →
    (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok none) ∧
    (∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some { sock with deferred := false }))

/-- `Udp.clear_deferred` clears `deferred_at` to `U64.MAX` and clears `deferred`
on every populated socket, preserving `Sim` with no RFC state change. -/
theorem clear_deferred_spec
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) :
    ∃ s', ClearDeferredOut mem c s q ups n s' := by
  obtain ⟨rows', hcl⟩ :=
    clear_deferred_loop_spec (X := X) mem hRows n n.val 0#usize s.rows
      (by simp) (by simp) hs.count
  have hloop := hcl.loop
  have hcnt' := hcl.row_count
  have hslots' := hcl.slots
  have hpost := hcl.after
  have hrow_rel : ∀ i, i.val < n.val →
      (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok none) ∧
      (∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some { sock with deferred := false })) :=
    fun i hi => hpost i (by simp) hi
  have hrow_back : ∀ i s', i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok (some s') →
      ∃ s0, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some s0) ∧ s' = { s0 with deferred := false } := by
    intro i s' hi hsi
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i
    have hro := hrowAt.row
    rcases o with _ | s0
    · rw [(hrow_rel i hi).1 hro] at hsi; simp at hsi
    · have h1 := (hrow_rel i hi).2 s0 hro
      rw [h1, Result.ok.injEq, Option.some.injEq] at hsi
      exact ⟨s0, hro, hsi.symm⟩
  have hrow_none_back : ∀ i, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows' i = ok none →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none := by
    intro i hi hni
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i
    have hro := hrowAt.row
    rcases o with _ | s0
    · exact hro
    · rw [(hrow_rel i hi).2 s0 hro] at hni; simp at hni
  refine ⟨{ s with rows := rows', deferred_at := core.num.U64.MAX }, { clear := ?_, sim := ?_, deferred_at := rfl, turn := rfl, chosen := rfl, send_error := rfl, send_error_at := rfl, rows := hrow_rel }⟩
  · unfold Udp.clear_deferred
    simp [hs.count, hloop]
  · obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
    refine sim_frame hs [.rows, .deferredAt] [] (by sim_same) (by sim_kept) ?_
    sim_rest
    case count => exact hcnt'
    case slots => exact by rw [hslots', hs.slots]
    case ports =>
      intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, s0, hb_i, hp⟩
        have hi := hb_i.lt
        have hro := hb_i.row
        exact ⟨i, { s0 with deferred := false }, { hb_i with row := (hrow_rel i hi).2 s0 hro }, hp⟩
      · rintro ⟨i, s', hb_i, hp⟩
        have hi := hb_i.lt
        have hro' := hb_i.row
        obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hro'
        exact ⟨i, s0, { hb_i with row := hro }, hp⟩
    case apart =>
      intro i j si sj hi hj hsi hsj hpi hpj hij
      obtain ⟨si0, hsi0, rfl⟩ := hrow_back i si hi hsi
      obtain ⟨sj0, hsj0, rfl⟩ := hrow_back j sj hj hsj
      exact hs.apart i j si0 sj0 hi hj hsi0 hsj0 hpi hpj hij
    case rows =>
      refine ⟨g, fun i s' hi hsi => ?_, fun i hi hni => hgn i hi (hrow_none_back i hi hni), hperm⟩
      obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hsi
      exact row_deferred_congr (hg i s0 hi hro) false
    case boot => exact boot_congr hs.boot rfl
                         (fun i s0 hi hro => ⟨_, (hrow_rel i hi).2 s0 hro,
                           { port := rfl, bootstrap := rfl, address := rfl, remote := rfl }⟩)
                         (fun i s' hi hro' => by
                           obtain ⟨s0, hro, rfl⟩ := hrow_back i s' hi hro'
                           exact ⟨s0, hro, { port := rfl, bootstrap := rfl, address := rfl, remote := rfl }⟩)

/-- `Udp.next_sender_deferred_loop` scans `count` rows starting at `a0`,
returning the first populated row with `tx.len > 0` and `deferred = false`. -/
theorem next_sender_deferred_loop_spec
    (t : R) (count : Usize) (a0 : Nat) (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' seen : Usize), count.val - seen.val = k → seen.val ≤ count.val →
      (seen.val < count.val → at'.val = (a0 + seen.val) % count.val) →
      ∃ r, Udp.next_sender_deferred_loop mem
          t count at' seen = ok r ∧
        match r with
        | some j => j.val < count.val ∧ ∃ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ s.deferred = false
        | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
            j.val = (a0 + k') % count.val → ∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) →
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
          Udp.next_sender_deferred_loop mem
            t count 0#usize seen1
        else
          Udp.next_sender_deferred_loop mem
            t count at1 seen1) =
          Udp.next_sender_deferred_loop mem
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
    have rest : (∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at' = ok (some s) → s.tx.len = 0#usize ∨ s.deferred = true) →
        (match (generalizing := false) r with
          | some j => j.val < count.val ∧ ∃ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) ∧
              s.tx.len ≠ 0#usize ∧ s.deferred = false
          | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
              j.val = (a0 + k') % count.val → ∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) →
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
          have hready : ∃ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at' = ok (some s) ∧
              s.tx.len ≠ 0#usize ∧ s.deferred = false := ⟨s, ho, hne, hdef⟩
          refine ⟨some at', ?_, hatlt, hready⟩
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

/-- `next_sender_deferred` answers a row with a queued datagram that is not
deferred, or none when every send queue is empty or deferred. -/
theorem next_sender_deferred_spec (s : Udp X M P R AD) (n : Usize)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o) :
    ∃ r, Udp.next_sender_deferred mem s = ok r ∧
      match r with
      | some j => j.val < n.val ∧ ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sock) ∧
          sock.tx.len ≠ 0#usize ∧ sock.deferred = false
      | none => ∀ (i : Usize) sock, i.val < n.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
          sock.tx.len = 0#usize ∨ sock.deferred = true := by
  set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
  obtain ⟨r, hr, hm⟩ := next_sender_deferred_loop_spec (X := X) mem
    s.rows n a0.val hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
      rw [Nat.mod_eq_of_lt]
      rw [ha0]; split
      · scalar_tac
      · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
  refine ⟨r, ?_, ?_⟩
  · unfold Udp.next_sender_deferred
    simp only [count, bind_ok]
    rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
      rw [ha0]; split <;> rfl, bind_ok, hr]
  · rcases r with _ | j
    · intro i sock hi hsi
      obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm sock hsi
    · exact hm

/-- `next_sender_deferred` reads the rows and the turn alone. -/
theorem next_sender_deferred_congr {s u : Udp X M P R AD} (rows : u.rows = s.rows) (turn : u.turn = s.turn) :
    Udp.next_sender_deferred mem u = Udp.next_sender_deferred mem s := by
  unfold Udp.next_sender_deferred
  rw [rows, turn]

/-- What the sender selection at `now` leaves of the rows of `s` (the first
`n`) and its `deferred_at`, in `s1`: both as they were, or, when `now` moved
past a deferral, `deferred_at` cleared and each populated row's socket with
`deferred := false`. -/
def SelectKept (s s1 : Udp X M P R AD) (n : Usize) (now : U64) : Prop :=
  (s1.rows = s.rows ∧ s1.deferred_at = s.deferred_at) ∨
  (s.deferred_at ≠ core.num.U64.MAX ∧ now ≠ s.deferred_at ∧ s1.deferred_at = core.num.U64.MAX ∧
    ∀ i, i.val < n.val →
      (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows i = ok none) ∧
      (∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows i =
          ok (some { sock with deferred := false })))

theorem SelectKept.send_queues {s next : Udp X M P R AD} {n : Usize} {now : U64}
    {c : Cfg} {q : Udp.Host.Run} {history : List Up'}
    {g : Nat → List Udp.Host.Taken}
    (kept : SelectKept mem s next n now)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (view : RowsWithSends mem c s q history n g) :
    RowsWithSends mem c next q history n g := by
  obtain ⟨all, absent, permutation⟩ := view
  rcases kept with ⟨read, _⟩ | ⟨_, _, _, rowsAfter⟩
  · exact ⟨fun i sock inside slot => all i sock inside (by rw [← read]; exact slot),
      fun i inside slot => absent i inside (by rw [← read]; exact slot), permutation⟩
  · refine ⟨?_, ?_, permutation⟩
    · intro i sock inside slot
      obtain ⟨before, _, access⟩ := rows.law.agree s.rows i
      obtain ⟨empty, present⟩ := rowsAfter i inside
      cases before with
      | none =>
        rw [empty access.row] at slot
        cases Library.ok_inj slot
      | some old =>
        obtain rfl := (Option.some.inj (Library.ok_inj ((present old access.row).symm.trans slot))).symm
        exact row_deferred_congr (all i old inside access.row) false
    · intro i inside slot
      obtain ⟨before, _, access⟩ := rows.law.agree s.rows i
      cases before with
      | none => exact absent i inside access.row
      | some old =>
        rw [(rowsAfter i inside).2 old access.row] at slot
        cases Library.ok_inj slot

/-- What the shared sender selection gives from the state `s` at `now`: the
state `s1` and row `r` it answers, `s1` standing for `q` with its pending error
and turn kept, `deferred_at` cleared or `now` (cleared when `now` moved on), the
same answer from any state with `s1`'s rows, turn and `deferred_at`, and `r` a
row with a queued send, or none when every queue is empty or deferred at `now`. -/
structure SelectSenderOut (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up')
    (n : Usize) (now : U64) (s1 : Udp X M P R AD) (r : Option Usize) : Prop where
  /-- The selection answers `s1` and `r`. -/
  sel : (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s
        ok (s, at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem s now
        ok (u2, at1)) = ok (s1, r)
  /-- `s1` stands for `q`. -/
  sim : Sim mem c s1 q ups n
  /-- The pending IP SEND error. -/
  send_error : s1.send_error = s.send_error
  /-- Where the pending error was. -/
  send_error_at : s1.send_error_at = s.send_error_at
  /-- The turn. -/
  turn : s1.turn = s.turn
  /-- `deferred_at` is cleared or `now`. -/
  deferred_at : s1.deferred_at = core.num.U64.MAX ∨ s1.deferred_at = now
  /-- Cleared when `now` moved on. -/
  cleared : s.deferred_at ≠ core.num.U64.MAX → now ≠ s.deferred_at → s1.deferred_at = core.num.U64.MAX
  /-- The same answer from any state with `s1`'s rows, turn and `deferred_at`. -/
  idem : ∀ u : Udp X M P R AD, u.rows = s1.rows → u.turn = s1.turn → u.deferred_at = s1.deferred_at →
    (if u.deferred_at = core.num.U64.MAX then do
      let at1 ← Udp.next_sender mem u
      ok (u, at1)
    else do
      let (at1, u2) ← Udp.next_sender_maybe_deferred mem u now
      ok (u2, at1)) = ok (u, r)
  /-- The row chosen, or none ready. -/
  found : match r with
    | some at' => at'.val < n.val ∧ ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows at' = ok (some sock) ∧
        sock.tx.len ≠ 0#usize
    | none => ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows i = ok (some sock) →
        sock.tx.len = 0#usize ∨
          (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
  /-- The rows and `deferred_at` as they were, or cleared when `now` moved on. -/
  kept : SelectKept mem s s1 n now
  /-- The row chosen is not deferred, unless no deferral is set. -/
  fresh : ∀ at', r = some at' → ∀ sock,
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows at' = ok (some sock) →
    sock.deferred = true → s1.deferred_at = core.num.U64.MAX

/-- What `next_sender` answers on `u` (`r`): the same for every state with
`u`'s rows and turn, and a row among the first `n` with a queued datagram,
or none when every row has an empty queue. -/
structure NextSenderOut (u : Udp X M P R AD) (n : Usize) (r : Option Usize) : Prop where
  /-- `next_sender` answers `r`. -/
  answer : Udp.next_sender mem u = ok r
  /-- And answers it on every state with the same rows and turn. -/
  stable : ∀ u' : Udp X M P R AD, u'.rows = u.rows → u'.turn = u.turn →
    Udp.next_sender mem u' = ok r
  /-- The row it answers has a queued datagram; none means every queue is empty. -/
  found : match r with
    | some at' => at'.val < n.val ∧ ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows at' = ok (some sock) ∧
        sock.tx.len ≠ 0#usize
    | none => ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
        sock.tx.len = 0#usize

/-- Shared sender-selection step used by both `Takes.pull` and `Layer.prepare`:
clears deferrals when `now ≠ deferred_at` and selects the next ready row,
preserving `Sim` and guaranteeing idempotence when re-evaluated at the same `now`. -/
theorem select_sender_spec
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) :
    ∃ s1 r, SelectSenderOut mem c s q ups n now s1 r := by
  have hnext_of : ∀ (u : Udp X M P R AD), mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n →
      ∃ r, NextSenderOut mem u n r := by
    intro u hucnt
    have hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok o := fun i => by
      obtain ⟨o, _, hrowAt⟩ := hRows.law.agree u.rows i; exact ⟨o, hrowAt.row⟩
    obtain ⟨r, hr, hm⟩ := next_sender_spec mem u n hucnt hrow
    refine ⟨r, { answer := hr, found := ?_
                 stable := fun u' rows turn => (next_sender_congr mem rows turn).trans hr }⟩
    rcases r with _ | at'
    · exact hm
    · exact ⟨hm.below, hm.queued⟩
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · obtain ⟨r, hno⟩ := hnext_of s hs.count
    have hns := hno.answer
    have hns' := hno.stable
    have hm := hno.found
    refine ⟨s, r, { sel := (by simp [hdef, hns]), sim := hs, send_error := rfl, send_error_at := rfl, turn := rfl, deferred_at := Or.inl hdef, cleared := (fun h => absurd hdef h), idem := (fun u hr ht hd => by simp [hd, hdef, hns' u hr ht]), found := ?_, kept := Or.inl ⟨rfl, rfl⟩, fresh := fun _ _ _ _ _ => hdef }⟩
    rcases r with _ | at'
    · intro i sock hi hsi; exact Or.inl (hm i sock hi hsi)
    · exact hm
  · by_cases hnow : now = s.deferred_at
    · have hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
        obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩
      obtain ⟨r, hr, hm⟩ := next_sender_deferred_spec mem s n hs.count hrow
      have hnsd : ∀ u' : Udp X M P R AD, u'.rows = s.rows → u'.turn = s.turn →
          Udp.next_sender_deferred mem u' = ok r :=
        fun u' rows turn => (next_sender_deferred_congr mem rows turn).trans hr
      have hbne : (now != s.deferred_at) = false := by simp [hnow]
      refine ⟨s, r, { sel := ?_, sim := hs, send_error := rfl, send_error_at := rfl, turn := rfl, deferred_at := Or.inr hnow.symm, cleared := (fun _ hne => absurd hnow hne), idem := (fun u hr' ht' hd' => ?_), found := ?_, kept := Or.inl ⟨rfl, rfl⟩, fresh := ?_ }⟩
      · simp only [hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hbne, hnsd s rfl rfl]
      · simp only [hd', hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hd', hbne, hnsd u hr' ht']
      · rcases r with _ | at'
        · intro i sock hi hsi
          rcases hm i sock hi hsi with h0 | hd
          · exact Or.inl h0
          · exact Or.inr ⟨hnow.symm, hdef, hd⟩
        · exact ⟨hm.1, let ⟨sock, hsock, hne, _⟩ := hm.2; ⟨sock, hsock, hne⟩⟩
      · intro at' hr' sock hsock hd
        subst hr'
        obtain ⟨-, sock', hsock', -, hfalse⟩ := hm
        rw [hsock, Result.ok.injEq, Option.some.injEq] at hsock'
        subst hsock'
        rw [hd] at hfalse
        cases hfalse
    · obtain ⟨s1, hcd⟩ :=
        clear_deferred_spec mem hRows hs
      have hclr := hcd.clear
      have hsim1 := hcd.sim
      have hd1 := hcd.deferred_at
      have ht1 := hcd.turn
      have hse1 := hcd.send_error
      have hsea1 := hcd.send_error_at
      obtain ⟨r, hno⟩ := hnext_of s1 hsim1.count
      have hns := hno.answer
      have hns' := hno.stable
      have hm := hno.found
      have hbne : (now != s.deferred_at) = true := by simp [hnow]
      refine ⟨s1, r, { sel := ?_, sim := hsim1, send_error := hse1, send_error_at := hsea1, turn := ht1, deferred_at := Or.inl hd1, cleared := (fun _ _ => hd1), idem := (fun u hr' ht' hd' => by simp [hd', hd1, hns' u hr' ht']), found := ?_, kept := Or.inr ⟨hdef, hnow, hd1, hcd.rows⟩, fresh := fun _ _ _ _ _ => hd1 }⟩
      · simp only [hdef, ↓reduceIte]
        unfold Udp.next_sender_maybe_deferred
        simp [hbne, hclr, hns]
      · rcases r with _ | at'
        · intro i sock hi hsi; exact Or.inl (hm i sock hi hsi)
        · exact hm

/-- What `Udp.wake_deferred_loop` from `at'` answers (`w`): the loop answers
`w`; `U64.MAX` only when no deferral was seen and every queue from `at'` on is
empty, and then always; `U64.MAX - 1` when every queue from `at'` on is empty or
deferred and `w` is not `U64.MAX`. -/
structure WakeDeferredLoopOut (t : R) (count : Usize) (anyDef : Bool) (at' : Usize) (w : U64) :
    Prop where
  /-- The loop answers `w`. -/
  loop : Udp.wake_deferred_loop mem t count anyDef at' = ok w
  /-- `U64.MAX` only when idle. -/
  idle : w = core.num.U64.MAX →
    anyDef = false ∧
    ∀ i sock, at'.val ≤ i.val → i.val < count.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
      sock.tx.len = 0#usize
  /-- `U64.MAX` when idle. -/
  idle_of : (∀ i sock, at'.val ≤ i.val → i.val < count.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
      sock.tx.len = 0#usize) → anyDef = false → w = core.num.U64.MAX
  /-- `U64.MAX - 1` when only deferred queues hold sends. -/
  deferred : (∀ i sock, at'.val ≤ i.val → i.val < count.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
      sock.tx.len = 0#usize ∨ sock.deferred = true) →
    w ≠ core.num.U64.MAX → w.val = U64.max - 1

/-- `Udp.wake_deferred_loop` returns `0` if any non-deferred socket in `[at', count)`
has a queued datagram, `U64.MAX - 1` if only deferred sockets (or `anyDef`) do,
and `U64.MAX` otherwise. -/
theorem wake_deferred_loop_spec
    (t : R) (count : Usize) (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' : Usize) (anyDef : Bool), count.val - at'.val = k → at'.val ≤ count.val →
      ∃ w : U64, WakeDeferredLoopOut mem t count anyDef at' w := by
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
      refine ⟨core.num.U64.MAX, { loop := (by rw [Udp.wake_deferred_loop]; simp [hlt]), idle := (fun _ => ⟨rfl, fun i _ h1 h2 => by omega⟩), idle_of := (fun _ _ => rfl), deferred := (fun _ hne => absurd rfl hne) }⟩
    | true =>
      obtain ⟨u, hu, huv⟩ := hmax_sub
      have hune : u ≠ core.num.U64.MAX := fun e => by
        have := congrArg UScalar.val e
        rw [huv] at this
        simp [core.num.U64.MAX, U64.max_eq, U64.rMax] at this
      refine ⟨u, { loop := (by rw [Udp.wake_deferred_loop]; simp [hlt, hu]), idle := (fun e => absurd e hune), idle_of := (fun _ h => by cases h), deferred := (fun _ _ => huv) }⟩
  | succ k ih =>
    intro at' anyDef hk hle
    have hlt : at' < count := by scalar_tac
    have hltv : at'.val < count.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at' count hltv
    obtain ⟨o, ho⟩ := hrow at'
    rcases o with _ | s
    · obtain ⟨w, hwd''⟩ := ih at1 anyDef (by omega) (by omega)
      have hw := hwd''.loop
      have h1 := hwd''.idle
      have h2 := hwd''.idle_of
      have h3 := hwd''.deferred
      refine ⟨w, { loop := (by rw [Udp.wake_deferred_loop]; simp only [hlt, ↓reduceIte, ho, bind_ok, hat1, hw]), idle := ?_, idle_of := ?_, deferred := ?_ }⟩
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
          refine ⟨0#u64, { loop := (by
              rw [Udp.wake_deferred_loop]
              simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, Bool.false_eq_true]), idle := (fun e => absurd e h0ne), idle_of := (fun hall _ => absurd (hall at' s (le_refl _) hltv ho) hne0), deferred := (fun hall _ => by
              rcases hall at' s (le_refl _) hltv ho with h0 | hd
              · exact absurd h0 hne0
              · rw [hdef] at hd; cases hd) }⟩
        | true =>
          obtain ⟨w, hwd'⟩ := ih at1 true (by omega) (by omega)
          have hw := hwd'.loop
          have h1 := hwd'.idle
          have h2 := hwd'.idle_of
          have h3 := hwd'.deferred
          refine ⟨w, { loop := (by
              rw [Udp.wake_deferred_loop]
              simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hdef, hat1, hw]), idle := (fun hwm => by obtain ⟨htr, -⟩ := h1 hwm; cases htr), idle_of := (fun hall _ => absurd (hall at' s (le_refl _) hltv ho) hne0), deferred := (fun hall hne => h3 (fun i sock hi1 hi2 hsi => hall i sock (by omega) hi2 hsi) hne) }⟩
      · have hlen0 : s.tx.len = 0#usize := UScalar.eq_of_val_eq (by
          have : ¬ (0 < s.tx.len.val) := hlen; show s.tx.len.val = 0; omega)
        obtain ⟨w, hwd⟩ := ih at1 anyDef (by omega) (by omega)
        have hw := hwd.loop
        have h1 := hwd.idle
        have h2 := hwd.idle_of
        have h3 := hwd.deferred
        refine ⟨w, { loop := (by
            rw [Udp.wake_deferred_loop]
            simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hat1, hw]), idle := ?_, idle_of := ?_, deferred := ?_ }⟩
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

/-- `wake_deferred` answers the maximum exactly when every send queue is empty,
and one less when every queue that holds a send is deferred. -/
theorem wake_deferred_spec {s : Udp X M P R AD} {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (reads : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o) :
    ∃ w, Udp.wake_deferred mem s = ok w ∧
      (w = core.num.U64.MAX ↔ ∀ (i : Usize) sock, i.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → sock.tx.len = 0#usize) ∧
      ((∀ (i : Usize) sock, i.val < n.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
        sock.tx.len = 0#usize ∨ sock.deferred = true) →
        w ≠ core.num.U64.MAX → w.val = U64.max - 1) := by
  obtain ⟨w, out⟩ := wake_deferred_loop_spec mem s.rows n reads n.val 0#usize false (by simp) (by simp)
  refine ⟨w, ?_, ⟨fun top i sock inside read => (out.idle top).2 i sock (by simp) inside read,
    fun empty => out.idle_of (fun i sock _ inside read => empty i sock inside read) rfl⟩,
    fun marked => out.deferred fun i sock _ inside read => marked i sock inside read⟩
  unfold Udp.wake_deferred
  rw [count, bind_ok, out.loop]

/-- The loop answers `0` when a place from `at'` on holds a send and is not deferred. -/
theorem wake_deferred_loop_ready {t : R} {count i : Usize} {sock : Socket M P}
    (reads : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) (inside : i.val < count.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock)) (holds : sock.tx.len ≠ 0#usize)
    (free : sock.deferred = false) :
    ∀ (k : Nat) (at' : Usize) (anyDef : Bool), i.val - at'.val = k → at'.val ≤ i.val →
      Udp.wake_deferred_loop mem t count anyDef at' = ok 0#u64 := by
  have some_ : sock.tx.len > 0#usize := by
    have : sock.tx.len.val ≠ 0 := fun e => holds (UScalar.eq_of_val_eq e)
    scalar_tac
  intro k
  induction k with
  | zero =>
    intro at' anyDef hk le
    obtain rfl : at' = i := UScalar.eq_of_val_eq (by omega)
    have lt : at' < count := inside
    rw [Udp.wake_deferred_loop]
    simp only [lt, ↓reduceIte, read, bind_ok, some_, free, Bool.false_eq_true]
  | succ k ih =>
    intro at' anyDef hk le
    have lt : at' < count := by scalar_tac
    obtain ⟨at1, step, value⟩ := usize_succ at' count lt
    have rest := fun anyDef => ih at1 anyDef (by omega) (by omega)
    obtain ⟨o, here⟩ := reads at'
    rw [Udp.wake_deferred_loop]
    cases o with
    | none => simp only [lt, ↓reduceIte, here, bind_ok, step, rest]
    | some other =>
      by_cases waits : other.tx.len > 0#usize
      · cases marked : other.deferred <;>
          simp only [lt, ↓reduceIte, here, bind_ok, waits, marked, Bool.false_eq_true, step, rest]
      · simp only [lt, ↓reduceIte, here, bind_ok, waits, step, rest]

/-- `wake_deferred` answers `0` when a queue holds a send and is not deferred. -/
theorem wake_deferred_ready {s : Udp X M P R AD} {n i : Usize} {sock : Socket M P}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (reads : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o) (inside : i.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) (holds : sock.tx.len ≠ 0#usize)
    (free : sock.deferred = false) : Udp.wake_deferred mem s = ok 0#u64 := by
  unfold Udp.wake_deferred
  rw [count, bind_ok, wake_deferred_loop_ready mem reads inside read holds free _ 0#usize false rfl (by simp)]

/-- `clear_deferred` writes the rows and the time of the deferral alone. -/
theorem clear_deferred_writes {s s' : Udp X M P R AD} (run : Udp.clear_deferred mem s = ok s') :
    ∃ rows, s' = { s with rows, deferred_at := core.num.U64.MAX } := by
  unfold Udp.clear_deferred at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨rows, _, run⟩ := Library.bind_ok_inv run
  exact ⟨rows, (Library.ok_inj run).symm⟩

/-- The choice of a sender at the time of the deferral passes over the rows put off. At another time it first lets
them all go. -/
theorem next_sender_maybe_deferred_run {s s' : Udp X M P R AD} {now : U64} {o : Option Usize}
    (run : Udp.next_sender_maybe_deferred mem s now = ok (o, s')) :
    (s' = s ∧ now = s.deferred_at ∧ Udp.next_sender_deferred mem s = ok o) ∨ Udp.clear_deferred mem s = ok s' := by
  unfold Udp.next_sender_maybe_deferred at run
  split at run
  · obtain ⟨_, cleared, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    exact .inr cleared
  · next at_ =>
    obtain ⟨_, next, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact .inl ⟨rfl, UScalar.eq_of_val_eq (by simpa using at_), next⟩

/-- The choice of a sender writes no more than that. -/
theorem next_sender_maybe_deferred_writes {s s' : Udp X M P R AD} {now : U64} {o : Option Usize}
    (run : Udp.next_sender_maybe_deferred mem s now = ok (o, s')) :
    ∃ rows deferred_at, s' = { s with rows, deferred_at } := by
  rcases next_sender_maybe_deferred_run mem run with ⟨rfl, _⟩ | cleared
  · exact ⟨_, _, rfl⟩
  · obtain ⟨rows, rfl⟩ := clear_deferred_writes mem cleared
    exact ⟨rows, _, rfl⟩

/-- `clear_deferred` lets every row go. -/
theorem clear_deferred_free (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s s' : Udp X M P R AD}
    (run : Udp.clear_deferred mem s = ok s') {i : Usize} {sock : Socket M P}
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some sock)) : sock.deferred = false := by
  unfold Udp.clear_deferred at run
  obtain ⟨n, count, run⟩ := Library.bind_ok_inv run
  obtain ⟨after, loop, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  obtain ⟨_, cleared⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize s.rows (by simp) (by simp) count
  obtain rfl := Library.ok_inj (cleared.loop.symm.trans loop)
  by_cases inside : i.val < n.val
  · obtain ⟨slot, _, before⟩ := rows.law.agree s.rows i
    cases slot with
    | none => cases Library.ok_inj (((cleared.after i (by simp) inside).1 before.row).symm.trans read)
    | some _ =>
      obtain rfl := Option.some.inj (Library.ok_inj (((cleared.after i (by simp) inside).2 _ before.row).symm.trans read))
      rfl
  · cases Library.ok_inj ((rows.past _ n i cleared.row_count (by omega)).symm.trans read)

end UdpLayerSim
