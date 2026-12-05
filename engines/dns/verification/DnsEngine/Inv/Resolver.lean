import DnsEngine.Inv.Resolver.Frame
import DnsEngine.Effect.Dns.Enqueue

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResolverRecord

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-! ## Monotone in the draws -/

theorem inv_mono {cfg : Config P X} {d d' : List (U16 × U16)}
    {s : Dns L S A C Q P X} (h : ∀ x ∈ d, x ∈ d') (hi : Inv cfg d s) : Inv cfg d' s :=
  Inv.frame hi [] (by inv_same) (by intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads] at hf)

/-! ## The invariant across record updates -/

/-- A state that keeps the configuration, the queue, the rows and the draw
keeps the invariant. -/
theorem Inv.same {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} (h : Inv cfg d s) (hc : s'.config = s.config)
    (ho : s'.output = s.output) (hr : s'.lookups.rows = s.lookups.rows)
    (hd : s'.draw = s.draw) : Inv cfg d s' :=
  Inv.frame h InvPart.unread (by inv_same)
    (by intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads, InvPart.unread] at hf)

/-- A new queue that keeps `QGood`. -/
theorem Inv.output {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} (h : Inv cfg d s) (hc : s'.config = s.config)
    (ho : QGood cfg d s'.output) (hr : s'.lookups.rows = s.lookups.rows)
    (hd : s'.draw = s.draw) : Inv cfg d s' :=
  Inv.frame h (.dns .output :: InvPart.unread) (by inv_same)
    (by intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads, InvPart.unread] at hf; exact ho)

/-- Rows that keep `RowsOk`. -/
theorem Inv.rows' {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} (h : Inv cfg d s) (hc : s'.config = s.config)
    (ho : s'.output = s.output) (hr : RowsOk cfg s'.lookups.rows)
    (hd : s'.draw = s.draw) : Inv cfg d s' :=
  Inv.frame h (.rows :: InvPart.unread) (by inv_same)
    (by intro f hf; cases f <;> simp [InvFld.Touched, InvFld.reads, InvPart.unread] at hf; exact hr)

/-- `enqueue` of an output `RunOk` allows keeps the invariant. -/
theorem enqueue_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (x : Queued) (h : Inv cfg d s) (hx : QueuedOk cfg d x) :
    Ok (Dns.enqueue s x) (Inv cfg d) := by
  intro s' h'
  obtain ⟨res, q, hpush, rfl⟩ := (DnsEffect.Dns.enqueue_effect s s' x).mp h'
  exact h.output rfl (qgood_push h.queue hx _ hpush) rfl rfl

/-- The row in slot `slot` replaced by one that keeps `RowOk`. -/
theorem rowsOk_set {cfg : Config P X} {rows : Array (Pending S A) L}
    (h : RowsOk cfg rows) (slot : Usize) {p : Pending S A} (hp : RowOk cfg p) :
    RowsOk cfg (rows.set slot p) := by
  intro i hi
  have hlen : i < (rows.val.set slot.val p).length := by
    rw [List.length_set, rows.property]; exact hi
  simp only [Array.set_val_eq]
  rw [List.getElem_set]
  split
  · exact hp
  · exact h i hi

/-- A row's question, its name and its offer: what `RowOk` reads. -/
def SameKey (p p' : Pending S A) : Prop :=
  p'.request.question = p.request.question ∧ p'.current = p.current ∧ p'.udp_size = p.udp_size

/-- A row's record of transmissions and its counters, unchanged, with no more
work left than before: what `CountOk` reads. -/
structure SameCount (p p' : Pending S A) : Prop where
  sent : p'.sent = p.sent
  sent_count : p'.sent_count = p.sent_count
  udp_sends : p'.udp_sends = p.udp_sends
  tcp_sends : p'.tcp_sends = p.tcp_sends
  remaining_le : p'.remaining.val ≤ p.remaining.val

theorem SameCount.refl' {p p' : Pending S A} (h1 : p'.sent = p.sent)
    (h2 : p'.sent_count = p.sent_count) (h3 : p'.udp_sends = p.udp_sends)
    (h4 : p'.tcp_sends = p.tcp_sends) (h5 : p'.remaining = p.remaining) : SameCount p p' :=
  { sent := h1, sent_count := h2, udp_sends := h3, tcp_sends := h4, remaining_le := by rw [h5] }

theorem SameCount.trans {p q r : Pending S A} (h1 : SameCount p q)
    (h2 : SameCount q r) : SameCount p r :=
  { sent := h2.sent.trans h1.sent
    sent_count := h2.sent_count.trans h1.sent_count
    udp_sends := h2.udp_sends.trans h1.udp_sends
    tcp_sends := h2.tcp_sends.trans h1.tcp_sends
    remaining_le := Nat.le_trans h2.remaining_le h1.remaining_le }

theorem countOk_of_same {cfg : Config P X} {p p' : Pending S A}
    (h : CountOk cfg p) (hc : SameCount p p') : CountOk cfg p' := by
  have hr : recordOf p' = recordOf p := by unfold recordOf; rw [hc.sent, hc.sent_count]
  exact {
    work := by rw [hc.sent_count]; have := h.work; have := hc.remaining_le; omega
    udp_le := fun j => by rw [hr]; exact h.udp_le j
    tcp_le := fun j => by rw [hr]; exact h.tcp_le j
    udp_eq := fun j hj => by rw [hr, hc.udp_sends]; exact h.udp_eq j hj
    tcp_eq := fun j hj => by rw [hr, hc.tcp_sends]; exact h.tcp_eq j hj }

theorem rowOk_of_same {cfg : Config P X} {p p' : Pending S A}
    (h : RowOk cfg p) (hs : SameKey p p') (hc : SameCount p p') : RowOk cfg p' := by
  obtain ⟨hq, hcur, hu⟩ := hs
  exact {
    current := by rw [hcur, hq, h.current]
    name_ok := by rw [hq]; exact h.name_ok
    not_axfr := by rw [hq]; exact h.not_axfr
    udp_size_le := by rw [hu]; exact h.udp_size_le
    count_ok := countOk_of_same h.count_ok hc
  }

/-- The row in slot `slot` of the table (or any row, past the table). -/
theorem rowsOk_get {cfg : Config P X} {rows : Array (Pending S A) L}
    (h : RowsOk cfg rows) (slot : Usize) (hs : slot.val < L.val) :
    RowOk cfg (rows.val[slot.val]'(by rw [rows.property]; exact hs)) := h _ hs

/-- `index_usize` on the rows, in bounds. -/
theorem rows_index (rows : Array (Pending S A) L) (slot : Usize) (p : Pending S A)
    (h : Array.index_usize rows slot = ok p) :
    ∃ hs : slot.val < L.val, p = rows.val[slot.val]'(by rw [rows.property]; exact hs) := by
  by_cases hs : slot.val < L.val
  · have hl : slot.val < rows.val.length := by rw [rows.property]; exact hs
    have hidx : Array.index_usize rows slot = ok (rows.val[slot.val]'hl) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
    rw [hidx, ok_eq_ok] at h
    exact ⟨hs, h.symm⟩
  · have hl : ¬ slot.val < rows.val.length := by rw [rows.property]; exact hs
    have hidx : Array.index_usize rows slot = fail .arrayOutOfBounds := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_none (by omega : rows.val.length ≤ slot.val)]
    rw [hidx] at h
    exact absurd h fail_not_ok

/-- `index_mut_usize` on the rows, in bounds: the row and the setter. -/
theorem rows_index_mut (rows : Array (Pending S A) L) (slot : Usize)
    (p : Pending S A) (back : Pending S A → Array (Pending S A) L)
    (h : Array.index_mut_usize rows slot = ok (p, back)) :
    ∃ hs : slot.val < L.val, p = rows.val[slot.val]'(by rw [rows.property]; exact hs) ∧
      back = rows.set slot := by
  unfold Array.index_mut_usize at h
  ok_simp h
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨hs, rfl⟩ := rows_index rows slot x hx
  simp only [Prod.mk.injEq] at h
  exact ⟨hs, h.1.symm, h.2.symm⟩

/-- A row write through `index_mut_usize` that keeps `RowOk`. -/
theorem Inv.row {cfg : Config P X} {d : List (U16 × U16)}
    {s s' : Dns L S A C Q P X} (h : Inv cfg d s) (slot : Usize) (p : Pending S A)
    (hp : RowOk cfg p) (hc : s'.config = s.config) (ho : s'.output = s.output)
    (hr : s'.lookups.rows = s.lookups.rows.set slot p) (hd : s'.draw = s.draw) :
    Inv cfg d s' :=
  h.rows' hc ho (hr ▸ rowsOk_set h.rows slot hp) hd

end DnsResolverInv
