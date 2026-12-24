import UdpLayer.Lemmas.Rfc.Find
import UdpLayer.Lemmas.Rfc.ReceiveQueue
import UdpLayer.Effect.QueuePop
import UdpLayer.Effect.QueueFront

/-! # Sending: the send queue

`front_spec`, `front_data_spec` and `pop_spec` read a send queue's oldest
entry; `next_sender_loop_spec` finds the next socket with one, round robin
from `turn`; `TxInv` is what `send_rfc` assumes of each queued entry, and
`total`, `total_drop` and `pop_spec2` follow the send queues across
`prepare`'s drops. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P))

theorem front_spec
    (q : Queue M P) (met : Slice Meta)
    (hm : refM.as_ref q.meta = ok met) (hne : q.len ≠ 0#usize) (hst : q.start.val < met.length) :
    Queue.front refM mutM refP mutP q = ok (some (met.val[q.start.val]'hst)) := by
  obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
  subst hmeq
  exact (UdpQueue.front_effect refM mutM refP mutP q _).mpr (.entry hne hm hmv)

theorem front_data_spec
    (q : Queue M P) (met : Slice Meta) (pay : Slice U8)
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hne : q.len ≠ 0#usize) (hst : q.start.val < met.length)
    (hfit : (met.val[q.start.val]'hst).offset.val + (met.val[q.start.val]'hst).len.val ≤ pay.length)
    (hout : Meta.options (met.val[q.start.val]'hst) = ok 0#usize) :
    ∃ d, Queue.front_data refM mutM refP mutP q = ok d ∧
      d.val = (pay.val.drop (met.val[q.start.val]'hst).offset.val).take
        (met.val[q.start.val]'hst).len.val := by
  unfold Queue.front_data
  obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
  have hmeq' : m = met.val[q.start.val]'hst := hmeq
  subst hmeq'
  obtain ⟨i0, hi0, hi0v⟩ := ok_of_spec (Usize.add_spec (x := (met.val[q.start.val]'hst).offset)
    (y := 0#usize) (by have := pay.property; scalar_tac))
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := (met.val[q.start.val]'hst).offset)
    (y := (met.val[q.start.val]'hst).len) (by have := pay.property; scalar_tac))
  have hi0' : i0 = (met.val[q.start.val]'hst).offset := UScalar.eq_of_val_eq (by rw [hi0v]; rfl)
  subst hi0'
  obtain ⟨d, hd, hdv, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := (met.val[q.start.val]'hst).offset, «end» := i } : core.ops.range.Range Usize) pay
    (by show (met.val[q.start.val]'hst).offset.val ≤ i.val; omega)
    (by show i.val ≤ pay.length; omega))
  have hgt : ¬ (0#usize > (met.val[q.start.val]'hst).len) := by
    intro h; have : (met.val[q.start.val]'hst).len.val < (0#usize).val := h; simp at this
  refine ⟨d, ?_, ?_⟩
  · simp [hne, hm, hmv, hp, hi, hd, hout, hi0]
  · rw [hdv]
    simp only [List.slice, hiv]
    congr 1
    omega

theorem pop_spec
    (q : Queue M P) (met : Slice Meta)
    (hm : refM.as_ref q.meta = ok met) (hne : q.len ≠ 0#usize) (hst : q.start.val < met.length) :
    ∃ q', Queue.pop refM mutM refP mutP q = ok q' := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 1#usize) (by
    have := met.property; scalar_tac))
  obtain ⟨i1, hi1, -⟩ := wrap_slot_spec i (Slice.len met)
    (by rw [slice_len_val]; omega)
  have hlen : 1 ≤ q.len.val := by
    have : q.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    omega
  obtain ⟨i2, hi2, -⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  by_cases h0 : i2 = 0#usize
  · exact ⟨_, (UdpQueue.pop_effect refM mutM refP mutP _ _).mpr (.last hne hi2 h0)⟩
  · exact ⟨_, (UdpQueue.pop_effect refM mutM refP mutP _ _).mpr (.next hne hi2 h0 hm hi hi1)⟩

/-- Every row is reached from `turn` within `count` steps. -/
theorem reach (turn n i : Nat) (hi : i < n) : ∃ k, k < n ∧ (turn + k) % n = i := by
  refine ⟨(i + n - turn % n) % n, Nat.mod_lt _ (by omega), ?_⟩
  have h1 : turn % n < n := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod_mod]
  have h2 := Nat.mod_add_div turn n
  have : turn + (i + n - turn % n) = i + n * (turn / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- Row `j` of `t`, below `count`, holds a socket with a queued datagram. -/
structure QueuedAt (t : R) (count j : Usize) : Prop where
  /-- Below the count. -/
  below : j.val < count.val
  /-- Its socket's send queue is not empty. -/
  queued : ∃ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) ∧
    s.tx.len ≠ 0#usize

theorem next_sender_loop_spec
    (t : R) (count : Usize) (a0 : Nat) (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' seen : Usize), count.val - seen.val = k → seen.val ≤ count.val →
      (seen.val < count.val → at'.val = (a0 + seen.val) % count.val) →
      ∃ r, Udp.next_sender_loop mem t count at' seen = ok r ∧
        match r with
        | some j => QueuedAt mem t count j
        | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
            j.val = (a0 + k') % count.val → ∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) →
            s.tx.len = 0#usize := by
  intro k
  induction k with
  | zero =>
    intro at' seen hk _ _
    refine ⟨none, ?_, ?_⟩
    · rw [Udp.next_sender_loop]
      have : ¬ seen < count := by scalar_tac
      simp only [this, ↓reduceIte]
    · intro k' hk1 hk2
      omega
  | succ k ih =>
    intro at' seen hk hle hat
    have hlt : seen < count := by scalar_tac
    have hatv := hat (by scalar_tac)
    have hc0 : 0 < count.val := by scalar_tac
    have hatlt : at'.val < count.val := by rw [hatv]; exact Nat.mod_lt _ hc0
    obtain ⟨seen1, hs1, hs1v⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize) (by
      scalar_tac))
    obtain ⟨at1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
      scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at hs1v ha1v
    have hnext : ∃ nx : Usize, (if at1 = count then Udp.next_sender_loop mem t count 0#usize seen1
        else Udp.next_sender_loop mem t count at1 seen1) =
          Udp.next_sender_loop mem t count nx seen1 ∧
        (seen1.val < count.val → nx.val = (a0 + seen1.val) % count.val) := by
      by_cases he : at1 = count
      · refine ⟨0#usize, by simp [he], fun _ => ?_⟩
        have hv : at1.val = count.val := by rw [he]
        have : (a0 + seen.val) % count.val + 1 = count.val := by rw [← hatv]; omega
        have hd := Nat.div_add_mod (a0 + seen.val) count.val
        have e : a0 + seen.val + 1 = count.val * ((a0 + seen.val) / count.val + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        show (0#usize).val = _
        rw [hs1v, ← Nat.add_assoc, e, Nat.mul_mod_right]
        rfl
      · refine ⟨at1, by simp [he], fun _ => ?_⟩
        have hv : at1.val ≠ count.val := fun e => he (UScalar.eq_of_val_eq e)
        rw [ha1v, hatv, hs1v, ← Nat.add_assoc]
        have h1 : (a0 + seen.val) % count.val + 1 < count.val := by rw [← hatv]; omega
        rw [Nat.add_mod (a0 + seen.val) 1, Nat.mod_eq_of_lt (a := 1) (by omega)]
        exact (Nat.mod_eq_of_lt h1).symm
    obtain ⟨nx, hnx, hnxv⟩ := hnext
    obtain ⟨r, hr, hm⟩ := ih nx seen1 (by omega) (by omega) hnxv
    obtain ⟨o, ho⟩ := hrow at'
    have rest : (∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at' = ok (some s) → s.tx.len = 0#usize) →
        (match (generalizing := false) r with
          | some j => QueuedAt mem t count j
          | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
              j.val = (a0 + k') % count.val → ∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) →
              s.tx.len = 0#usize) := by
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
      rw [Udp.next_sender_loop]
      simp only [hlt, ↓reduceIte, ho, bind_ok, hs1, ha1]
      rw [hnx, hr]
    · by_cases hlen : s.tx.len > 0#usize
      · have hne : s.tx.len ≠ 0#usize := by
          intro e; have : 0 < s.tx.len.val := hlen; rw [e] at this; simp at this
        refine ⟨some at', ?_, ?_⟩
        · rw [Udp.next_sender_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen]
        · exact { below := hatlt, queued := ⟨s, ho, hne⟩ }
      · have hlenv : s.tx.len.val = 0 := by
          have : ¬ (0 < s.tx.len.val) := hlen
          omega
        refine ⟨r, ?_, rest (fun s' hs' => ?_)⟩
        · rw [Udp.next_sender_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hs1, ha1]
          rw [hnx, hr]
        · rw [ho, Result.ok.injEq, Option.some.injEq] at hs'
          subst hs'
          apply UScalar.eq_of_val_eq
          rw [hlenv]
          rfl

/-- `next_sender` answers a row with a queued datagram, or none when every send
queue is empty. -/
theorem next_sender_spec (s : Udp X M P R AD) (n : Usize)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o) :
    ∃ r, Udp.next_sender mem s = ok r ∧
      match r with
      | some j => QueuedAt mem s.rows n j
      | none => ∀ (i : Usize) sock, i.val < n.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
          sock.tx.len = 0#usize := by
  set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
  obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := X) mem s.rows n a0.val hrow n.val a0 0#usize
    (by simp) (by simp) (fun h => by
      simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
      rw [Nat.mod_eq_of_lt]
      rw [ha0]; split
      · scalar_tac
      · simp only [show (0#usize).val = 0 from rfl]; simpa using h)
  refine ⟨r, ?_, ?_⟩
  · unfold Udp.next_sender
    simp only [count, bind_ok]
    rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by
      rw [ha0]; split <;> rfl, bind_ok, hr]
  · rcases r with _ | j
    · intro i sock hi hsi
      obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
      exact hm k (by simp) hk i hkv.symm sock hsi
    · exact hm

/-- The one row is chosen when it has a queued datagram. -/
theorem next_sender_single {s : Udp X M P R AD} {sock : Socket M P}
    (single : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok 1#usize)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows 0#usize = ok (some sock))
    (queued : sock.tx.len ≠ 0#usize) : Udp.next_sender mem s = ok (some 0#usize) := by
  have start : (if s.turn < 1#usize then ok s.turn else ok 0#usize) = ok 0#usize := by
    split
    · congr 1
      scalar_tac
    · rfl
  unfold Udp.next_sender
  simp only [single, bind_ok, start]
  rw [Udp.next_sender_loop, ite_eq_left (show (0#usize) < 1#usize by decide)]
  simp only [row, bind_ok, ite_eq_left (show sock.tx.len > 0#usize by scalar_tac)]

/-- `next_sender` reads the rows and the turn alone. -/
theorem next_sender_congr {s u : Udp X M P R AD} (rows : u.rows = s.rows) (turn : u.turn = s.turn) :
    Udp.next_sender mem u = Udp.next_sender mem s := by
  unfold Udp.next_sender
  rw [rows, turn]

/-- A send queue's integrity: its positions lie in its entries, and every
queued entry lies inside its octets. -/
def TxInv
    (q : Queue M P) : Prop :=
  ∀ met pay, refM.as_ref q.meta = ok met → refP.as_ref q.payload = ok pay →
    q.len.val ≤ met.length ∧ (q.len.val ≠ 0 → q.start.val < met.length) ∧
    ∀ k, k < q.len.val → ∀ m ∈ met.val[(q.start.val + k) % met.length]?,
      m.offset.val + m.len.val ≤ pay.length ∧ ∃ sp sc t hl df, m.entry = .Outbound sp sc t hl df

/-- What `pop` leaves of a send queue: the same entries and octets, one
datagram fewer, still `TxInv`, the start one slot on. -/
structure PopOut (q q' : Queue M P) : Prop where
  /-- The call. -/
  call : Queue.pop refM mutM refP mutP q = ok q'
  /-- The entries are the same. -/
  metas : q'.meta = q.meta
  /-- The octets are the same. -/
  payload : q'.payload = q.payload
  /-- One datagram fewer. -/
  len : q'.len.val + 1 = q.len.val
  /-- The queue keeps its integrity. -/
  inv : TxInv refM refP q'
  /-- The start moves one slot on. -/
  start : q'.len.val ≠ 0 → ∀ met', refM.as_ref q.meta = ok met' →
    q'.start.val = (q.start.val + 1) % met'.length

theorem pop_spec2
    (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    (q : Queue M P) (hinv : TxInv refM refP q) (hne : q.len ≠ 0#usize) :
    ∃ q', PopOut refM mutM refP mutP q q' := by
  obtain ⟨met, hm⟩ := lawful_ref hM q.meta
  obtain ⟨pay, hp⟩ := lawful_ref hP q.payload
  have hlen : 1 ≤ q.len.val := by
    have : q.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    omega
  obtain ⟨hl, hs, hk⟩ := hinv met pay hm hp
  have hst := hs (by omega)
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 1#usize) (by
    have := met.property; scalar_tac))
  obtain ⟨i1, hi1, hi1v⟩ := wrap_slot_spec i (Slice.len met)
    (by rw [slice_len_val]; omega)
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.sub_spec (x := q.len) (y := 1#usize) (by scalar_tac))
  have one : (1#usize).val = 1 := rfl
  rw [one] at hiv hi2v
  rw [slice_len_val] at hi1v
  by_cases h0 : i2 = 0#usize
  · refine ⟨{ q with start := 0#usize, len := i2, tail := 0#usize },
      { call := (UdpQueue.pop_effect refM mutM refP mutP _ _).mpr (.last hne hi2 h0), metas := rfl, payload := rfl, len := by simp only; omega,
        inv := ?_, start := ?_ }⟩
    · intro met' pay' hm' hp'
      have : i2.val = 0 := by rw [h0]; rfl
      refine ⟨by simp only; omega, fun h => absurd this h, fun k hk' => by simp only at hk'; omega⟩
    · intro h; exfalso; apply h; show i2.val = 0; rw [h0]; rfl
  · have hi2n : i2.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    refine ⟨{ q with start := i1, len := i2 }, {
      call := (UdpQueue.pop_effect refM mutM refP mutP _ _).mpr (.next hne hi2 h0 hm hi hi1),
      metas := rfl, payload := rfl, len := by simp only; omega, inv := ?_, start := fun _ met' hm' => by
        rw [hm, Result.ok.injEq] at hm'; subst hm'; simp only; rw [hi1v, hiv] }⟩
    intro met' pay' hm' hp'
    rw [hm, Result.ok.injEq] at hm'
    rw [hp, Result.ok.injEq] at hp'
    subst hm' hp'
    refine ⟨by simp only; omega, fun _ => by simp only; rw [hi1v]; exact Nat.mod_lt _ (by omega),
      fun k hk' m hmm => ?_⟩
    simp only at hk' hmm
    apply hk (k + 1) (by omega) m
    rw [hi1v, hiv, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k] at hmm
    exact hmm

/-- Row `i` of `t` is `o` for `row`, and `o` with the write-back `back` for
`row_mut`. -/
structure RowAt (t : R) (i : Usize) (o : Option (Socket M P)) (back : Option (Socket M P) → R) :
    Prop where
  /-- What `row` gives. -/
  row : rowsI.row t i = ok o
  /-- What `row_mut` gives. -/
  row_mut : rowsI.row_mut t i = ok (o, back)

/-- Writing `s'` back at row `i` of `t` through `back`: the count is
unchanged, row `i` is `s'` and every other row is unchanged. -/
structure WrittenBack (t : R) (i : Usize) (back : Option (Socket M P) → R) (s' : Socket M P) :
    Prop where
  /-- The count is unchanged. -/
  count : rowsI.count (back (some s')) = rowsI.count t
  /-- Row `i` is `s'`, the others unchanged. -/
  rows : ∀ j, rowsI.row (back (some s')) j = if j = i then ok (some s') else rowsI.row t j

/-- The rows read back what is written back: `row` and `row_mut` see one
row, and a row written back through `row_mut` is what `row` then gives, the
others and the count unchanged. -/
structure RowsLaw : Prop where
  /-- `row` and `row_mut` see one row. -/
  agree : ∀ t i, ∃ o back, RowAt rowsI t i o back
  /-- A row written back through `row_mut` is what `row` then gives, the
  others and the count unchanged. -/
  write : ∀ t i s back, rowsI.row_mut t i = ok (some s, back) → ∀ s', WrittenBack rowsI t i back s'

/-- `RowsLaw` from the same facts written as one chain (as the pinned
statements and core's `RowsLawful` write them). -/
theorem RowsLaw.of_chain
    (h : (∀ t i, ∃ o back, rowsI.row t i = ok o ∧ rowsI.row_mut t i = ok (o, back)) ∧
      ∀ t i s back, rowsI.row_mut t i = ok (some s, back) → ∀ s',
        rowsI.count (back (some s')) = rowsI.count t ∧
        ∀ j, rowsI.row (back (some s')) j = if j = i then ok (some s') else rowsI.row t j) :
    RowsLaw rowsI where
  agree t i := let ⟨o, back, h1, h2⟩ := h.1 t i; ⟨o, back, { row := h1, row_mut := h2 }⟩
  write t i s back hm s' := let ⟨h1, h2⟩ := h.2 t i s back hm s'; { count := h1, rows := h2 }

/-- How many datagrams a row's send queue holds. -/
noncomputable def rowLen {M P : Type} (r : Result (Option (Socket M P))) : Nat :=
  open Classical in
  if h : ∃ s, r = ok (some s) then (Classical.choose h).tx.len.val else 0

theorem rowLen_some {M P : Type} (s : Socket M P) : rowLen (ok (some s)) = s.tx.len.val := by
  have h : ∃ s', (ok (some s) : Result (Option (Socket M P))) = ok (some s') := ⟨s, rfl⟩
  unfold rowLen
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have := Classical.choose_spec h
  rw [Result.ok.injEq, Option.some.injEq] at this
  rw [← this]

/-- The queued datagrams of the rows below `n`, counted. -/
noncomputable def txl (t : R)
    (j : Nat) : Nat :=
  if h : j < 2 ^ UScalarTy.Usize.numBits then rowLen (rowsI.row t (UScalar.ofNatCore j h)) else 0

noncomputable def total (t : R)
    (n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, txl rowsI t j

theorem ofNatCore_self (i : Usize) (h : i.val < 2 ^ UScalarTy.Usize.numBits) :
    UScalar.ofNatCore i.val h = i := UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq h)

theorem total_drop
    (hlaw : RowsLaw rowsI) (t : R) (i : Usize) (s : Socket M P) (back : Option (Socket M P) → R)
    (hrm : rowsI.row_mut t i = ok (some s, back)) (s' : Socket M P)
    (hl : s'.tx.len.val + 1 = s.tx.len.val) (n : Nat) (hi : i.val < n) :
    total rowsI (back (some s')) n + 1 = total rowsI t n := by
  have hwrit := hlaw.write t i s back hrm s'
  have hback := hwrit.rows
  obtain ⟨o, back', hrowAt⟩ := hlaw.agree t i
  have hr := hrowAt.row
  have hrm' := hrowAt.row_mut
  rw [hrm, Result.ok.injEq, Prod.mk.injEq] at hrm'
  obtain ⟨rfl, -⟩ := hrm'
  have hmem : i.val ∈ Finset.range n := Finset.mem_range.2 hi
  unfold total
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hb : i.val < 2 ^ UScalarTy.Usize.numBits := by have := i.hBounds; scalar_tac
  have e1 : txl rowsI (back (some s')) i.val = s'.tx.len.val := by
    simp only [txl, hb, ↓reduceDIte, ofNatCore_self, hback, ↓reduceIte, rowLen_some]
  have e2 : txl rowsI t i.val = s.tx.len.val := by
    simp only [txl, hb, ↓reduceDIte, ofNatCore_self, hr, rowLen_some]
  have e3 : ∑ j ∈ (Finset.range n).erase i.val, txl rowsI (back (some s')) j =
      ∑ j ∈ (Finset.range n).erase i.val, txl rowsI t j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i.val := Finset.ne_of_mem_erase hj
    unfold txl
    split
    · rename_i hjb
      have : UScalar.ofNatCore j hjb ≠ i := fun e => hji (by rw [← e, UScalar.ofNatCore_val_eq])
      rw [hback]; simp only [this, ↓reduceIte]
    · rfl
  rw [e1, e2, e3]
  omega

theorem from_to_u32 (x : U32) : core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u32_from_be_bytes, CodecMeaning.u32_to_be_bytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

theorem from_to_u128 (x : U128) : core.num.U128.from_be_bytes (core.num.U128.to_be_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u128_from_be_bytes, CodecMeaning.u128_to_be_bytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

end UdpLayerRfc
