import UdpLayer.Effect.Deferred
import UdpLayer.Top.QueuesWithin
import UdpLayer.Lemmas.Sim.Deferred

/-! # The measures of UDP's no-hang proof

`udp_no_hangs` (`Top/NoHangs.lean`) counts, of a state `s` with `n` rows:

* `burst n s`: the datagrams queued to send, every row's send queue length;
  `burst_eq`: in a state that stands for the run `q` (`Sim`) it is the number
  of sends taken, `q.sending.length`.
* `free n now s`: those of them that do not wait at `now`; at most the arena's
  slot count times the most places of a send queue (`free_le_slots`).
  `free_le_of_retried`: trying deferred datagrams again at `now` does not raise
  it. `free_lt`: one more that waits at `now` lowers it.
* `errs s`: 1 while an IP SEND error waits for `pull`, else 0; `errs_eq`: it
  is `q.errors.length`.
* `lex_lt`: `(k + 1) * a + f` falls when `a` falls and `f` stays at most `k`.

`burst` and `free` are both sums over the rows (`rowsTotal`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerNoHangs

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The row index `j` below `n`, as a `Usize`. -/
def idx (n : Usize) (j : Nat) (hj : j < n.val) : Usize :=
  UScalar.ofNatCore j (Nat.lt_trans hj n.hBounds)

theorem idx_val (n : Usize) (j : Nat) (hj : j < n.val) : (idx n j hj).val = j :=
  UScalar.ofNatCore_val_eq _

theorem idx_of_val (n i : Usize) (hi : i.val < n.val) : idx n i.val hi = i :=
  UScalar.eq_of_val_eq (idx_val n i.val hi)

/-- The `size` of the socket in row `j`, or 0 when `j` is no row below `n` or
holds no socket. -/
noncomputable def rowSize (size : Socket M P → Nat) (n : Usize) (t : R) (j : Nat) : Nat :=
  if inside : j < n.val then
    Udp.Host.readOr ((·.elim 0 size) <$> mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t (idx n j inside)) 0
  else 0

/-- The sizes of the sockets in the first `n` rows, added up. -/
noncomputable def rowsTotal (size : Socket M P → Nat) (n : Usize) (t : R) : Nat :=
  ((List.range n.val).map (rowSize mem size n t)).sum

/-- The datagrams queued to send in the first `n` rows. -/
noncomputable def burst (n : Usize) (s : Udp X M P R AD) : Nat :=
  rowsTotal mem (fun sock => sock.tx.len.val) n s.rows

/-- The datagrams of a socket that do not wait at `now`, the last deferral
having been at `deferred_at`. -/
def ready (now deferred_at : U64) (sock : Socket M P) : Nat :=
  if deferred_at = now then sock.tx.len.val - sock.waiting.val else sock.tx.len.val

/-- The datagrams queued in the first `n` rows that do not wait at `now`. -/
noncomputable def free (n : Usize) (now : U64) (s : Udp X M P R AD) : Nat :=
  rowsTotal mem (ready now s.deferred_at) n s.rows

/-- 1 while an IP SEND error waits for `pull`, else 0. -/
def errs (s : Udp X M P R AD) : Nat :=
  match s.send_error with
  | none => 0
  | some _ => 1

theorem errs_le (s : Udp X M P R AD) : errs s ≤ 1 := by
  unfold errs; split <;> omega

section Counting

variable {mem} {size size' : Socket M P → Nat} {n i : Usize} {t t' : R}

theorem rowSize_of {slot : Option (Socket M P)} (inside : i.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok slot) :
    rowSize mem size n t i.val = slot.elim 0 size := by
  unfold rowSize
  rw [dite_eq_left inside, idx_of_val, read]
  exact Udp.Host.readOr_ok _ (map_pure _ slot)

/-- A row below `n`, by its number. -/
theorem row_of_mem {j : Nat} (below : j ∈ List.range n.val) : ∃ i : Usize, i.val = j ∧ i.val < n.val :=
  ⟨idx n j (List.mem_range.1 below), idx_val .., (idx_val ..).symm ▸ List.mem_range.1 below⟩

/-- A socket's size is part of the total. -/
theorem size_le_total {sock : Socket M P} (inside : i.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock)) : size sock ≤ rowsTotal mem size n t := by
  rw [show size sock = rowSize mem size n t i.val from (rowSize_of inside read).symm]
  exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_range.2 inside))

/-- A step that raises no socket's size does not raise the total. -/
theorem total_le {E : Socket M P → Socket M P → Prop} (each : EachSocket mem E t t' n)
    (le : ∀ new old, E new old → size' new ≤ size old) : rowsTotal mem size' n t' ≤ rowsTotal mem size n t := by
  refine List.sum_le_sum fun j below => ?_
  obtain ⟨i, rfl, inside⟩ := row_of_mem below
  rcases each.row i inside with ⟨was, now⟩ | ⟨old, new, was, now, edited⟩
  · rw [rowSize_of inside was, rowSize_of inside now]
    exact Nat.le_refl 0
  · rw [rowSize_of inside was, rowSize_of inside now]
    exact le new old edited

/-- One socket's size falls, the other rows stay and no size rises: the total
falls. -/
theorem total_lt (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {old new : Socket M P} (inside : i.val < n.val)
    (was : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some old))
    (now : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some new)) (less : size' new < size old)
    (others : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' j = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t j)
    (le : ∀ sock, size' sock ≤ size sock) : rowsTotal mem size' n t' < rowsTotal mem size n t := by
  have here : rowSize mem size' n t' i.val < rowSize mem size n t i.val := by
    rw [rowSize_of inside was, rowSize_of inside now]
    exact less
  refine List.sum_lt_sum _ _ (fun j below => ?_) ⟨i.val, List.mem_range.2 inside, here⟩
  obtain ⟨j, rfl, within⟩ := row_of_mem below
  by_cases same_ : j = i
  · exact same_ ▸ here.le
  · obtain ⟨slot, _, access⟩ := rows.law.agree t j
    rw [rowSize_of within access.row, rowSize_of within ((others j same_).trans access.row)]
    cases slot with
    | none => rfl
    | some sock => exact le sock

/-- Sizes of at most `most` add up to at most `most` for each socket. -/
theorem total_le_slots (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok n) {most : Nat}
    (each : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) → size sock ≤ most) :
    rowsTotal mem size n t ≤ Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst t * most := by
  have add (p : Nat → Bool) (f : Nat → Nat) : ∀ l : List Nat, (∀ j ∈ l, f j ≤ if p j then most else 0) →
      (l.map f).sum ≤ (l.filter p).length * most := by
    intro l
    induction l with
    | nil => simp
    | cons j rest ih =>
      intro le
      have here := le j List.mem_cons_self
      have rest := ih fun k later => le k (List.mem_cons_of_mem _ later)
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      split at here
      · next yes => rw [ite_eq_left yes, List.length_cons, Nat.succ_mul]; omega
      · next no => rw [ite_eq_right no]; omega
  rw [udpSlotCount_eq _ _ n count]
  refine add _ _ _ fun j below => ?_
  obtain ⟨i, rfl, inside⟩ := row_of_mem below
  obtain ⟨slot, _, access⟩ := rows.law.agree t i
  rw [rowSize_of inside access.row]
  cases slot with
  | none => exact Nat.zero_le _
  | some sock =>
    have is : UScalar.ofNatCore i.val i.hBounds = i := UScalar.eq_of_val_eq (UScalar.ofNatCore_val_eq _)
    rw [ite_eq_left (@decide_eq_true _ (Classical.propDecidable _) ⟨i.hBounds, sock, is.symm ▸ access.row⟩)]
    exact each i sock inside access.row

/-- A sum weighted by `k + 1` falls when its weighted part falls and the
rest is at most `k`. -/
theorem lex_lt {k a a' f f' : Nat} (ha : a' < a) (hf' : f' ≤ k) :
    (k + 1) * a' + f' < (k + 1) * a + f := by
  have h := Nat.mul_le_mul_left (k + 1) (show a' + 1 ≤ a from ha)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

end Counting

/-- An occupied row's send queue contributes its length to `burst`. -/
theorem tx_len_le_burst {n : Usize} {s : Udp X M P R AD} {i : Usize} {sock : Socket M P}
    (hi : i.val < n.val)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) :
    sock.tx.len.val ≤ burst mem n s :=
  size_le_total (size := fun sock => sock.tx.len.val) hi hrow

theorem ready_le (now deferred_at : U64) (sock : Socket M P) : ready now deferred_at sock ≤ sock.tx.len.val := by
  unfold ready
  split
  · exact Nat.sub_le ..
  · exact le_refl _

/-- In a state that stands for `q`, `burst` is the number of sends taken. -/
theorem burst_eq (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) : burst mem n s = q.sending.length := by
  obtain ⟨g, some_, none_, perm⟩ := hs.rows
  rw [← perm.length_eq, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun j below => ?_)
  obtain ⟨i, rfl, inside⟩ := row_of_mem below
  obtain ⟨slot, _, access⟩ := hRows.law.agree s.rows i
  rw [rowSize_of inside access.row]
  cases slot with
  | none => rw [(none_ i inside access.row).1]; rfl
  | some sock =>
    obtain ⟨_, _, _, tx⟩ := (some_ i sock inside access.row).tx
    exact tx.view.len.trans tx.sends.length_eq

/-- In a state that stands for `q`, `errs` is the number of errors waiting. -/
theorem errs_eq {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) : errs s = q.errors.length := by
  rw [hs.errs]
  unfold errs
  cases s.send_error <;> rfl

/-- No more datagrams are ready than the send queues have places, when none has more than `places`. -/
theorem free_le_slots (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : Udp X M P R AD} {n : Usize} (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) {places octets : Nat}
    (within : QueuesWithin mem places octets s) (now : U64) :
    free mem n now s ≤ Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows * places :=
  total_le_slots hRows count fun i sock _ read =>
    have ⟨_, _, _, view, most, _⟩ := within i sock read
    (ready_le ..).trans (view.room.trans most)

variable {mem}

/-- Trying the datagrams deferred at another time again readies none that was
not ready at `now`. -/
theorem free_le_of_retried {n : Usize} {now : U64} {s s1 : Udp X M P R AD} (h : Retried mem s n now s1) :
    free mem n now s1 ≤ free mem n now s := by
  cases h with
  | kept => exact le_refl _
  | cleared _ past none_waits =>
    refine total_le none_waits fun new old is => ?_
    rw [is, ready, ready, ite_eq_right (Ne.symm past)]
    split
    · exact Nat.sub_le ..
    · exact le_refl _

/-- One more datagram waits at `now`: one fewer is ready. -/
theorem free_lt (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n i : Usize} {now : U64} {s s' : Udp X M P R AD}
    {old new : Socket M P} (inside : i.val < n.val) (at_ : s'.deferred_at = now)
    (was : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old))
    (is : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i = ok (some new))
    (more : UdpEffect.OneMoreWaits new old) (one : old.waiting < old.tx.len)
    (others : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows j = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j) :
    free mem n now s' < free mem n now s := by
  have one : old.waiting.val < old.tx.len.val := one
  refine total_lt rows inside was is ?_ others fun sock => ?_
  · have waits := more.waiting
    rw [ite_eq_left ‹_›] at waits
    rw [ready, ready, ite_eq_left at_, more.others]
    split <;> simp only <;> omega
  · rw [ready, ready, ite_eq_left at_]
    split <;> omega

end UdpLayerNoHangs
