import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Sim.Deferred

/-! # The measures of UDP's no-hang proof

`udp_no_hangs` (`Top/NoHangs.lean`) counts, of a state `s` with `n` rows:

* `burst n s`: the datagrams queued to send, every row's send queue length;
  `burst_eq`: in a state that stands for the run `q` (`Sim`) it is the number
  of sends taken, `q.sending.length`.
* `errs s`: 1 while an IP SEND error waits for `pull`, else 0; `errs_eq`: it
  is `q.errors.length`.
* `free n now s`: the rows with a datagram queued that are not deferred at
  `now` (`Free`); at most `n` (`free_le`) and at most the arena's slot count
  (`free_le_slots`). `free_le_of_kept`: the sender selection at `now`
  (`SelectKept`) does not raise it. `free_lt`: a row free before and not
  after, and none free after that was not before, lowers it.
* `lex_lt`: `(k + 1) * a + f` falls when `a` falls and `f` stays at most `k`. -/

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

open Classical in
/-- The length of the send queue of row `j`, or 0 when `j` is no row below `n`
or holds no socket. -/
noncomputable def rowTxLen (n : Usize) (s : Udp X M P R AD) (j : Nat) : Nat :=
  if hj : j < n.val then
    if h : ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows (idx n j hj) =
        ok (some sock) then
      (Classical.choose h).tx.len.val
    else 0
  else 0

/-- The datagrams queued to send in the first `n` rows. -/
noncomputable def burst (n : Usize) (s : Udp X M P R AD) : Nat :=
  ((List.range n.val).map (rowTxLen mem n s)).sum

/-- An occupied row's send queue contributes its length to `burst`. -/
theorem tx_len_le_burst {n : Usize} {s : Udp X M P R AD} {i : Usize} {sock : Socket M P}
    (hi : i.val < n.val)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) :
    sock.tx.len.val ≤ burst mem n s := by
  have len : rowTxLen mem n s i.val = sock.tx.len.val := by
    classical
    unfold rowTxLen
    simp only [hi, ↓reduceDIte, idx_of_val]
    split
    · rename_i occupied
      have sameRow := (Classical.choose_spec occupied).symm.trans hrow
      rw [Result.ok.injEq, Option.some.injEq] at sameRow
      rw [sameRow]
    · rename_i empty
      exact False.elim (empty ⟨sock, hrow⟩)
  rw [← len]
  exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_range.mpr hi))

/-- 1 while an IP SEND error waits for `pull`, else 0. -/
def errs (s : Udp X M P R AD) : Nat :=
  match s.send_error with
  | none => 0
  | some _ => 1

theorem errs_le (s : Udp X M P R AD) : errs s ≤ 1 := by
  unfold errs; split <;> omega

/-- Row `j` holds a socket with a datagram queued that is not deferred at `now`. -/
def Free (n : Usize) (now : U64) (s : Udp X M P R AD) (j : Nat) : Prop :=
  ∃ (hj : j < n.val) (sock : Socket M P),
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows (idx n j hj) = ok (some sock) ∧
    sock.tx.len ≠ 0#usize ∧ ¬ (sock.deferred = true ∧ s.deferred_at = now)

open Classical in
/-- The rows with a datagram queued that are not deferred at `now`. -/
noncomputable def free (n : Usize) (now : U64) (s : Udp X M P R AD) : Nat :=
  ((List.range n.val).filter (fun j => decide (Free mem n now s j))).length

section Counting

/-- A filter that keeps fewer of the same list, one of them less, is shorter. -/
theorem filter_length_lt {l : List Nat} {p q : Nat → Bool}
    (himp : ∀ x ∈ l, q x = true → p x = true)
    {x : Nat} (hx : x ∈ l) (hp : p x = true) (hq : q x = false) :
    (l.filter q).length < (l.filter p).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    have himp' : ∀ z ∈ ys, q z = true → p z = true :=
      fun z hz => himp z (List.mem_cons_of_mem _ hz)
    have hle : ys.countP q ≤ ys.countP p := List.countP_mono_left himp'
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hlt := ih himp' hx'
      by_cases hqy : q y = true
      · have hpy := himp y List.mem_cons_self hqy
        simp only [hqy, hpy, ↓reduceIte]
        omega
      · simp only [hqy, Bool.false_eq_true, ↓reduceIte]
        split <;> omega

/-- A sum weighted by `k + 1` falls when its weighted part falls and the
rest is at most `k`. -/
theorem lex_lt {k a a' f f' : Nat} (ha : a' < a) (hf' : f' ≤ k) :
    (k + 1) * a' + f' < (k + 1) * a + f := by
  have h := Nat.mul_le_mul_left (k + 1) (show a' + 1 ≤ a from ha)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

end Counting

theorem free_le (n : Usize) (now : U64) (s : Udp X M P R AD) : free mem n now s ≤ n.val := by
  unfold free
  exact (List.length_filter_le _ _).trans (by simp)

open Classical in
/-- A filter of `List.range n` by a predicate that implies another keeps no
more. -/
theorem free_le_of_imp {n : Usize} {now : U64} {s s' : Udp X M P R AD}
    (himp : ∀ j, Free mem n now s' j → Free mem n now s j) :
    free mem n now s' ≤ free mem n now s := by
  unfold free
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left (fun j _ h => by simpa using himp j (by simpa using h))

open Classical in
/-- A row free before and not after, and no row free after that was not
before, lower `free`. -/
theorem free_lt {n : Usize} {now : U64} {s s' : Udp X M P R AD}
    (himp : ∀ j, Free mem n now s' j → Free mem n now s j)
    {j : Nat} (hj : Free mem n now s j) (hj' : ¬ Free mem n now s' j) :
    free mem n now s' < free mem n now s := by
  unfold free
  have hjn : j < n.val := by obtain ⟨h, -⟩ := hj; exact h
  exact filter_length_lt (fun x _ h => by simpa using himp x (by simpa using h))
    (List.mem_range.mpr hjn) (by simpa using hj) (by simpa using hj')

open Classical in
/-- `free` counts some of the populated rows, so no more than the arena's
slot count. -/
theorem free_le_slots {n : Usize} {now : U64} {s : Udp X M P R AD}
    (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) :
    free mem n now s ≤ Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows := by
  have hex : ∃ n', mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n' := ⟨n, hn⟩
  have hch : Classical.choose hex = n := by
    have h2 := hn.symm.trans (Classical.choose_spec hex)
    rw [Result.ok.injEq] at h2
    exact h2.symm
  unfold free Udp.Host.udpSlotCount
  split
  · dsimp only
    rw [hch]
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left (fun j _ h => ?_)
    obtain ⟨hjn, sock, hrow, -⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨Nat.lt_trans hjn n.hBounds, sock, hrow⟩
  · rename_i hno
    exact absurd hex hno

/-- In a state that stands for `q`, `burst` is the number of sends taken. -/
theorem burst_eq (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) : burst mem n s = q.sending.length := by
  obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
  have hlen : q.sending.length = ((List.range n.val).flatMap g).length :=
    hperm.length_eq.symm
  rw [hlen, List.length_flatMap]
  unfold burst
  congr 1
  apply List.map_congr_left
  intro j hj
  have hjlt : j < n.val := List.mem_range.mp hj
  have hjiv : (idx n j hjlt).val = j := idx_val n j hjlt
  obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows (idx n j hjlt)
  have hro := hrowAt.row
  unfold rowTxLen
  simp only [hjlt, ↓reduceDIte]
  cases o with
  | none =>
    split
    · rename_i hex
      exfalso
      obtain ⟨sock, hsock⟩ := hex
      rw [hro] at hsock
      simp at hsock
    · have hnil := (hgn (idx n j hjlt) (by omega) hro).1
      rw [hjiv] at hnil
      simp [hnil]
  | some sock =>
    split
    · rename_i hex
      have hspec := Classical.choose_spec hex
      have hchoose : Classical.choose hex = sock :=
        Option.some.inj ((Result.ok.injEq ..).mp (hspec.symm.trans hro))
      rw [hchoose]
      obtain ⟨es, met, pay, htq⟩ := (hg (idx n j hjlt) sock (by omega) hro).tx
      have hv := htq.view
      have hfa := htq.sends
      rw [hjiv] at hfa
      exact hv.len.trans hfa.length_eq
    · rename_i hno
      exact absurd ⟨sock, hro⟩ hno

/-- In a state that stands for `q`, `errs` is the number of errors waiting. -/
theorem errs_eq {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (hs : Sim mem c s q ups n) : errs s = q.errors.length := by
  rw [hs.errs]
  unfold errs
  cases s.send_error <;> rfl

/-- The sender selection at `now` (`SelectKept`) frees no row. -/
theorem free_le_of_kept (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {n : Usize} {now : U64} {s s1 : Udp X M P R AD}
    (hk : SelectKept mem s s1 n now) : free mem n now s1 ≤ free mem n now s := by
  apply free_le_of_imp
  rintro j ⟨hjn, sock, hrow, hne, hnd⟩
  rcases hk with ⟨hrows, hda⟩ | ⟨-, hnow', -, hrel⟩
  · rw [hrows] at hrow
    exact ⟨hjn, sock, hrow, hne, by rwa [hda] at hnd⟩
  · obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows (idx n j hjn)
    have hro := hrowAt.row
    have hi : (idx n j hjn).val < n.val := by rw [idx_val]; exact hjn
    cases o with
    | none =>
      rw [(hrel _ hi).1 hro] at hrow
      simp at hrow
    | some sock0 =>
      rw [(hrel _ hi).2 sock0 hro, Result.ok.injEq, Option.some.injEq] at hrow
      subst hrow
      exact ⟨hjn, sock0, hro, hne, fun h => hnow' h.2.symm⟩

end UdpLayerNoHangs
