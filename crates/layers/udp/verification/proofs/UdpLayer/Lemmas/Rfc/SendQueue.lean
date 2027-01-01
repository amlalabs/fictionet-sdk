import UdpLayer.Lemmas.Rfc.Find
import UdpLayer.Lemmas.Rfc.ReceiveQueue
import UdpLayer.Effect.MetaOptions
import UdpLayer.Effect.QueuePop
import UdpLayer.Effect.QueueFront
import FictionetLayerUdp.Groups.Queue_at
import FictionetLayerUdp.Groups.Queue_data
import FictionetLayerUdp.Groups.Queue_options
import UdpLayer.Top.QueuedAt

/-! # Sending: the send queue

`front_spec`, `at_zero_spec` and `pop_spec` read a queue's oldest entry and
`options_spec` and `data_spec` an entry's IP options and data; `next_sender_loop_spec` finds the next socket with a datagram that does
not wait, round robin from `turn`; `TxInv` is what `send_rfc` assumes of each queued entry. -/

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

/-- `at` with no older ones answers the oldest entry. -/
theorem at_zero_spec
    (q : Queue M P) (met : Slice Meta)
    (hm : refM.as_ref q.meta = ok met) (hne : q.len ≠ 0#usize) (hst : q.start.val < met.length) :
    Queue.at refM mutM refP mutP q 0#usize = ok (some (met.val[q.start.val]'hst)) := by
  have size := slice_len_val met
  obtain ⟨i, hi, iVal⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := 0#usize) (by
    have := met.property; scalar_tac))
  obtain rfl : i = q.start := UScalar.eq_of_val_eq (iVal.trans rfl)
  obtain ⟨slot, hslot, slotVal⟩ := wrap_slot_spec q.start (Slice.len met) (by omega)
  obtain rfl : slot = q.start := UScalar.eq_of_val_eq (by rw [slotVal, size, Nat.mod_eq_of_lt hst])
  obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
  have inQueue : ¬ (0#usize) ≥ q.len := fun none_ => hne (UScalar.eq_of_val_eq (Nat.le_zero.1 none_))
  simp only [Queue.at, inQueue, ↓reduceIte, hm, bind_ok, hi, hslot, hmv]
  exact congrArg (fun m => ok (some m)) hmeq

/-- `options` reads the IP options that an entry's octets start with. -/
theorem options_spec
    (q : Queue M P) (pay : Slice U8) (m : Meta) (hp : refP.as_ref q.payload = ok pay)
    (hfit : m.offset.val + m.len.val ≤ pay.length) (few : (UdpQueue.optionsOf m).val ≤ m.len.val) :
    ∃ front, Queue.options refM mutM refP mutP q m = ok front ∧
      front.val = ((pay.val.drop m.offset.val).take m.len.val).take (UdpQueue.optionsOf m).val := by
  obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := m.offset) (y := UdpQueue.optionsOf m) (by
    have := pay.property; scalar_tac))
  obtain ⟨front, read, is, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := m.offset, «end» := last } : core.ops.range.Range Usize) pay
    (by show m.offset.val ≤ last.val; omega) (by show last.val ≤ pay.length; omega))
  have inside : ¬ UdpQueue.optionsOf m > m.len := Nat.not_lt.2 few
  refine ⟨front, ?_, ?_⟩
  · simp only [Queue.options, UdpQueue.options_eq, bind_ok, inside, ↓reduceIte, hp, hlast]
    exact read
  · rw [is, List.slice, lastVal, List.take_take, Nat.add_sub_cancel_left, Nat.min_eq_left few]

/-- `data` reads the octets of an entry behind its IP options. -/
theorem data_spec
    (q : Queue M P) (pay : Slice U8) (m : Meta) (hp : refP.as_ref q.payload = ok pay)
    (hfit : m.offset.val + m.len.val ≤ pay.length) (few : (UdpQueue.optionsOf m).val ≤ m.len.val) :
    ∃ d, Queue.data refM mutM refP mutP q m = ok d ∧
      d.val = ((pay.val.drop m.offset.val).take m.len.val).drop (UdpQueue.optionsOf m).val := by
  obtain ⟨first, hfirst, firstVal⟩ := ok_of_spec (Usize.add_spec (x := m.offset) (y := UdpQueue.optionsOf m) (by
    have := pay.property; scalar_tac))
  obtain ⟨last, hlast, lastVal⟩ := ok_of_spec (Usize.add_spec (x := m.offset) (y := m.len) (hfit.trans pay.property))
  obtain ⟨d, read, dVal, -⟩ := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ({ start := first, «end» := last } : core.ops.range.Range Usize) pay
    (by show first.val ≤ last.val; omega) (by show last.val ≤ pay.length; omega))
  have few : ¬ UdpQueue.optionsOf m > m.len := Nat.not_lt.2 few
  refine ⟨d, ?_, ?_⟩
  · simp only [Queue.data, UdpQueue.options_eq, bind_ok, few, ↓reduceIte, hp, hfirst, hlast]
    exact read
  · rw [dVal, List.slice, lastVal, firstVal, List.drop_take, List.drop_drop]
    exact congrArg (fun n => List.take n _) (Nat.add_sub_add_left ..)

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

/-- Each datagram queued in the first `count` rows of `t` waits for the layer below. -/
def AllWait (t : R) (count : Usize) : Prop :=
  ∀ (i : Usize) sock, i.val < count.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) → sock.tx.len ≤ sock.waiting

theorem next_sender_loop_spec
    (t : R) (count : Usize) (a0 : Nat) (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok o) :
    ∀ (k : Nat) (at' seen : Usize), count.val - seen.val = k → seen.val ≤ count.val →
      (seen.val < count.val → at'.val = (a0 + seen.val) % count.val) →
      ∃ r, Udp.next_sender_loop mem t count at' seen = ok r ∧
        match r with
        | some j => QueuedAt mem t count j
        | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
            j.val = (a0 + k') % count.val → ∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) →
            s.tx.len ≤ s.waiting := by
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
    have rest : (∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at' = ok (some s) → s.tx.len ≤ s.waiting) →
        (match (generalizing := false) r with
          | some j => QueuedAt mem t count j
          | none => ∀ k' : Nat, seen.val ≤ k' → k' < count.val → ∀ j : Usize,
              j.val = (a0 + k') % count.val → ∀ s, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j = ok (some s) →
              s.tx.len ≤ s.waiting) := by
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
    · by_cases hlen : s.tx.len > s.waiting
      · refine ⟨some at', ?_, ?_⟩
        · rw [Udp.next_sender_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen]
        · exact { below := hatlt, queued := ⟨s, ho, hlen⟩ }
      · refine ⟨r, ?_, rest (fun s' hs' => ?_)⟩
        · rw [Udp.next_sender_loop]
          simp only [hlt, ↓reduceIte, ho, bind_ok, hlen, hs1, ha1]
          rw [hnx, hr]
        · rw [ho, Result.ok.injEq, Option.some.injEq] at hs'
          subst hs'
          scalar_tac

/-- `next_sender` answers a row with a queued datagram that does not wait, or
none when every queued datagram waits. -/
theorem next_sender_spec (s : Udp X M P R AD) (n : Usize)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o) :
    ∃ r, Udp.next_sender mem s = ok r ∧
      match r with
      | some j => QueuedAt mem s.rows n j
      | none => AllWait mem s.rows n := by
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

/-- The one row is chosen when it has a queued datagram that does not wait. -/
theorem next_sender_single {s : Udp X M P R AD} {sock : Socket M P}
    (single : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok 1#usize)
    (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows 0#usize = ok (some sock))
    (queued : sock.waiting < sock.tx.len) : Udp.next_sender mem s = ok (some 0#usize) := by
  have start : (if s.turn < 1#usize then ok s.turn else ok 0#usize) = ok 0#usize := by
    split
    · congr 1
      scalar_tac
    · rfl
  unfold Udp.next_sender
  simp only [single, bind_ok, start]
  rw [Udp.next_sender_loop, ite_eq_left (show (0#usize) < 1#usize by decide)]
  simp only [row, bind_ok, ite_eq_left (show sock.tx.len > sock.waiting from queued)]

/-- A send queue's integrity: its positions lie in its entries, and every
queued entry lies inside its octets and is no longer than the Length fields can say. -/
def TxInv
    (q : Queue M P) : Prop :=
  ∀ met pay, refM.as_ref q.meta = ok met → refP.as_ref q.payload = ok pay →
    q.len.val ≤ met.length ∧ (q.len.val ≠ 0 → q.start.val < met.length) ∧
    ∀ k, k < q.len.val → ∀ m ∈ met.val[(q.start.val + k) % met.length]?,
      m.offset.val + m.len.val ≤ pay.length ∧ LengthAllowed m.remote m.len ∧
        ∃ sp sc t hl df opts, m.entry = .Outbound sp sc t hl df opts ∧
        opts.len.val ≤ m.len.val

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

theorem from_to_u32 (x : U32) : core.num.U32.from_be_bytes (core.num.U32.to_be_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u32_from_be_bytes, CodecMeaning.u32_to_be_bytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

theorem from_to_u128 (x : U128) : core.num.U128.from_be_bytes (core.num.U128.to_be_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  rw [CodecMeaning.u128_from_be_bytes, CodecMeaning.u128_to_be_bytes, Wire.beNat_beBytes]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; scalar_tac)

end UdpLayerRfc
