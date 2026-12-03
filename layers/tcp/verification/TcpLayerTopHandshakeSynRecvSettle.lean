import TcpLayerTier1
import TcpLayerTopInv
import TcpLayerDispatch

/-! # `Tcp.settle_listen` and `Tcp.has_listen_conflict`: `*_spec` lemmas

A passive SYN-RECEIVED row that returns to LISTEN (RFC 9293 §3.10.7.4) stays
in LISTEN when no other row listens on an overlapping, different bound of its
port, and is closed otherwise (`Tcp.settle_listen`). A listener on exactly the
same bound does not conflict (`row_listen_conflicts`: the passive OPEN joins it
as another accept slot). The lemmas here say what the two functions return,
read off the rows of the table.

* `bounds_overlap_symm`, `bounds_equal_symm`: neither depends on the order.
* `row_listen_conflicts_same_bound`: a row never conflicts with its own bound.
* `has_listen_conflict_spec`: `true` exactly when another slot holds a row in
  LISTEN on the port whose bound overlaps and is not the same bound.
* `settle_listen_keep_spec` / `settle_listen_close_spec`: the row stays as it
  is with no conflict; with one it is closed in place (`close_row`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvSettle

private theorem ok_inj {α : Type} {a b : α} (h : (Result.ok a : Result α) = Result.ok b) :
    a = b := by
  have := congrArg Result.match h
  simpa using this

private theorem ok_ne_vis {α : Type} (y : α) (e) (k) :
    (Result.ok y : Result α) ≠ Result.vis e k := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem ok_ne_div {α : Type} (y : α) :
    (Result.ok y : Result α) ≠ Result.div := by
  intro h
  have := congrArg Result.match h
  simp at this

private theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (do let a ← x; f a) = Result.ok b) : ∃ a, x = Result.ok a ∧ f a = Result.ok b := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k =>
    have h' : Std.bind (Result.vis e k) f = Result.ok b := h
    rw [bind_vis] at h'; exact absurd h'.symm (ok_ne_vis _ _ _)
  | div =>
    have h' : Std.bind Result.div f = Result.ok b := h
    rw [bind_div] at h'; exact absurd h'.symm (ok_ne_div _)

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = Result.ok v ∧ P v := by
  cases m <;> simp_all

private theorem succ_usize (i : Usize) (count : Usize) (h : i.val < count.val) :
    ∃ i1 : Usize, i + 1#usize = ok i1 ∧ i1.val = i.val + 1 := by
  obtain ⟨i1, hi1, hi1_v⟩ := ok_of_spec
    (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨i1, hi1, by simpa using hi1_v⟩

private theorem usize_eq_of_val {i j : Usize} (h : j.val = i.val) : j = i :=
  (Usize.eq_equiv_bv_eq j i).mpr (BitVec.eq_of_toNat_eq h)

/-- Whether two bounds overlap does not depend on their order. -/
theorem bounds_overlap_symm (a b : conn.Bound) : bounds_overlap a b = bounds_overlap b a := by
  cases a <;> cases b <;> simp [bounds_overlap, eq_comm]

/-- `bounds_overlap` always answers. -/
theorem bounds_overlap_ok (a b : conn.Bound) : ∃ v, bounds_overlap a b = ok v := by
  cases a <;> cases b <;> simp [bounds_overlap]

/-- An answer of `bounds_overlap` that is not `true` is `false`. -/
theorem bounds_overlap_false (a b : conn.Bound) (h : bounds_overlap a b ≠ ok true) :
    bounds_overlap a b = ok false := by
  obtain ⟨v, hv⟩ := bounds_overlap_ok a b
  cases v with
  | false => exact hv
  | true => exact absurd hv h

/-- Whether two bounds are equal does not depend on their order. -/
theorem bounds_equal_symm (a b : conn.Bound) : bounds_equal a b = bounds_equal b a := by
  cases a <;> cases b <;> simp [bounds_equal, eq_comm]

/-- `bounds_equal` always answers. -/
theorem bounds_equal_ok (a b : conn.Bound) : ∃ v, bounds_equal a b = ok v := by
  cases a <;> cases b <;> simp [bounds_equal]

/-- A bound equals itself. -/
theorem bounds_equal_self (a : conn.Bound) : bounds_equal a a = ok true := by
  cases a <;> simp [bounds_equal]

/-- A listener on exactly the same bound does not conflict with a passive
OPEN: it joins the listener as another accept slot. -/
theorem row_listen_conflicts_same_bound {B E : Type} (row : conn.Conn B E) (port : U16) :
    row_listen_conflicts row port row.bound = ok false := by
  have hr := TcpLayerTier1.row_listen_conflicts_rfc row port row.bound
  by_cases hst : row.incarnation.state = .Listen
  · by_cases hp : row.incarnation.ends.local_port = port
    · rw [hr.2.1 hst hp]
      obtain ⟨ov, hov⟩ := bounds_overlap_ok row.bound row.bound
      simp only [hov, bounds_equal_self, bind_ok]
      simp
    · exact hr.2.2 hp
  · exact hr.1 hst

/-- The rows from `i` on that `has_listen_conflict_loop` finds. -/
def ConflictFrom {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls) (t : Rw)
    (at_ : Usize) (port : U16) (bound : conn.Bound) (count : Usize) (i : Nat) : Prop :=
  ∃ j : Usize, i ≤ j.val ∧ j.val < count.val ∧ j ≠ at_ ∧
    ∃ r : conn.Conn Bf Rn,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) ∧
      r.state = .Listen ∧ r.ends.local_port = port ∧ bounds_overlap r.bound bound = ok true ∧
      bounds_equal r.bound bound = ok false

/-- `has_listen_conflict_loop` from `i`, every row of the table readable:
`true` exactly when a row from `i` on (not `at_`) listens on the port with an
overlapping bound that is not the same bound. -/
theorem has_listen_conflict_loop_spec {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (t : Rw) (at_ : Usize) (port : U16)
    (bound : conn.Bound) (count : Usize)
    (hrows : ∀ j : Usize, ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok o)
    (k : Nat) :
    ∀ i : Usize, count.val - i.val ≤ k →
      ∃ b, Tcp.has_listen_conflict_loop mem t at_ port bound count i = ok b ∧
        (b = true ↔ ConflictFrom mem t at_ port bound count i.val) := by
  induction k with
  | zero =>
    intro i hk
    have hnot : ¬ (i < count) := by
      intro hlt; have : i.val < count.val := hlt; omega
    refine ⟨false, ?_, ?_⟩
    · unfold Tcp.has_listen_conflict_loop
      rw [ite_eq_right hnot]
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨j, hij, hjc, -⟩
      have : i.val < count.val := Nat.lt_of_le_of_lt hij hjc
      exact hnot this
  | succ k ih =>
    intro i hk
    by_cases hlt : i < count
    · have hlt_v : i.val < count.val := hlt
      obtain ⟨i1, hi1, hi1_v⟩ := succ_usize i count hlt_v
      obtain ⟨b1, hb1, hiff⟩ := ih i1 (by omega)
      -- the rows from `i + 1` on, and the row at `i`
      have hstep : ∀ (here : Prop),
          (here ↔ (i ≠ at_ ∧ ∃ r : conn.Conn Bf Rn,
            mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok (some r) ∧
            r.state = .Listen ∧ r.ends.local_port = port ∧
            bounds_overlap r.bound bound = ok true ∧ bounds_equal r.bound bound = ok false)) →
          (here ∨ ConflictFrom mem t at_ port bound count i1.val ↔
            ConflictFrom mem t at_ port bound count i.val) := by
        intro here hh
        rw [hh]
        constructor
        · rintro (⟨hne, r, hr, hst, hp, hov, heq⟩ | ⟨j, hij, hjc, hja, r, hr, hst, hp, hov, heq⟩)
          · exact ⟨i, Nat.le_refl _, hlt_v, hne, r, hr, hst, hp, hov, heq⟩
          · exact ⟨j, by omega, hjc, hja, r, hr, hst, hp, hov, heq⟩
        · rintro ⟨j, hij, hjc, hja, r, hr, hst, hp, hov, heq⟩
          by_cases hji : j.val = i.val
          · have hj : j = i := usize_eq_of_val hji
            subst hj
            exact Or.inl ⟨hja, r, hr, hst, hp, hov, heq⟩
          · exact Or.inr ⟨j, by omega, hjc, hja, r, hr, hst, hp, hov, heq⟩
      by_cases hne : i != at_
      · have hne' : i ≠ at_ := by
          intro heq; subst heq; simp at hne
        obtain ⟨o, ho⟩ := hrows i
        cases o with
        | none =>
          refine ⟨b1, ?_, ?_⟩
          · unfold Tcp.has_listen_conflict_loop
            rw [ite_eq_left hlt, ite_eq_left hne, ho, bind_ok]
            try dsimp only
            rw [hi1, bind_ok]
            exact hb1
          · rw [hiff, ← hstep False (by simp [ho])]
            simp
        | some r =>
          have hr_f := TcpLayerTier1.row_listen_conflicts_rfc r port bound
          by_cases hcf : r.state = .Listen ∧ r.ends.local_port = port ∧
              bounds_overlap r.bound bound = ok true ∧ bounds_equal r.bound bound = ok false
          · obtain ⟨hst, hp, hov, heq⟩ := hcf
            have hrl : row_listen_conflicts r port bound = ok true := by
              rw [hr_f.2.1 hst hp]
              simp only [hov, heq, bind_ok]
              simp
            refine ⟨true, ?_, ?_⟩
            · unfold Tcp.has_listen_conflict_loop
              rw [ite_eq_left hlt, ite_eq_left hne, ho, bind_ok]
              try dsimp only
              rw [hrl, bind_ok]
              simp
            · simp only [true_iff]
              exact ⟨i, Nat.le_refl _, hlt_v, hne', r, ho, hst, hp, hov, heq⟩
          · have hrl : row_listen_conflicts r port bound = ok false := by
              by_cases hst : r.state = .Listen
              · by_cases hp : r.ends.local_port = port
                · rw [hr_f.2.1 hst hp]
                  obtain ⟨ov, hov⟩ := bounds_overlap_ok r.bound bound
                  obtain ⟨eq, heq⟩ := bounds_equal_ok r.bound bound
                  simp only [hov, heq, bind_ok]
                  cases ov <;> cases eq <;> simp_all
                · exact hr_f.2.2 hp
              · exact hr_f.1 hst
            refine ⟨b1, ?_, ?_⟩
            · unfold Tcp.has_listen_conflict_loop
              rw [ite_eq_left hlt, ite_eq_left hne, ho, bind_ok]
              try dsimp only
              rw [hrl, bind_ok]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hi1, bind_ok]
              exact hb1
            · rw [hiff, ← hstep False (by
                simp only [false_iff, not_and, not_exists]
                intro _ r' hr' hst hp hov heq
                rw [ho] at hr'
                cases ok_inj hr'
                exact hcf ⟨hst, hp, hov, heq⟩)]
              simp
      · have hat : i = at_ := by
          by_contra hne'
          apply hne
          simpa using hne'
        refine ⟨b1, ?_, ?_⟩
        · unfold Tcp.has_listen_conflict_loop
          rw [ite_eq_left hlt, ite_eq_right hne, hi1, bind_ok]
          exact hb1
        · rw [hiff, ← hstep False (by simp [hat])]
          simp
    · refine ⟨false, ?_, ?_⟩
      · unfold Tcp.has_listen_conflict_loop
        rw [ite_eq_right hlt]
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨j, hij, hjc, -⟩
        exact hlt (show i.val < count.val by omega)

/-- Another slot holds a row in LISTEN on `port` whose bound overlaps `bound`
and is not `bound` itself. -/
def ListenConflict {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (s : Tcp M Bf Rn Rw Ow Ls) (at_ : Usize) (port : U16) (bound : conn.Bound) : Prop :=
  ∃ j r, j ≠ at_ ∧ SlotSome mem s j r ∧ r.state = .Listen ∧
    r.ends.local_port = port ∧ bounds_overlap r.bound bound = ok true ∧
    bounds_equal r.bound bound = ok false

/-- `has_listen_conflict` on a lawful table whose count reads: `true` exactly
when `ListenConflict`. -/
theorem has_listen_conflict_spec {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow Ls) (at_ : Usize) (port : U16)
    (bound : conn.Bound) (n : Usize)
    (hn : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n) :
    ∃ b, Tcp.has_listen_conflict mem s at_ port bound = ok b ∧
      (b = true ↔ ListenConflict mem s at_ port bound) := by
  have hrows : ∀ j : Usize, ∃ o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok o :=
    fun j => by
      obtain ⟨o, _, h, _⟩ := laws.rows.1 s.rows j
      exact ⟨o, h⟩
  obtain ⟨b, hb, hiff⟩ := has_listen_conflict_loop_spec mem s.rows at_ port bound n hrows n.val
    0#usize (by simp)
  refine ⟨b, ?_, ?_⟩
  · unfold Tcp.has_listen_conflict
    rw [hn, bind_ok]
    exact hb
  · rw [hiff]
    constructor
    · rintro ⟨j, -, hjc, hja, r, hr, hst, hp, hov, heq⟩
      exact ⟨j, r, hja, ⟨n, hn, hjc, hr⟩, hst, hp, hov, heq⟩
    · rintro ⟨j, r, hja, ⟨n', hn', hjc, hr⟩, hst, hp, hov, heq⟩
      rw [hn] at hn'
      cases ok_inj hn'
      exact ⟨j, Nat.zero_le _, hjc, hja, r, hr, hst, hp, hov, heq⟩

/-- `settle_listen` on a slot whose row has no conflicting listener changes
nothing. -/
theorem settle_listen_keep_spec {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow Ls) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hslot : SlotSome mem s at_ row)
    (hno : ¬ ListenConflict mem s at_ row.ends.local_port row.bound) :
    Tcp.settle_listen mem s at_ = ok (false, s) := by
  obtain ⟨n, hn, -, hrow⟩ := hslot
  obtain ⟨b, hb, hiff⟩ := has_listen_conflict_spec laws s at_ row.ends.local_port row.bound n hn
  have hbf : b = false := by
    cases b with
    | false => rfl
    | true => exact absurd (hiff.mp rfl) hno
  subst hbf
  unfold Tcp.settle_listen
  rw [hrow, bind_ok]
  try dsimp only
  rw [hb, bind_ok]
  simp

/-- `settle_listen` on a slot whose row has a conflicting listener closes the
row in place: `row2` is what `close_row` returns on the row. -/
theorem settle_listen_close_spec {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow Ls) (at_ : Usize) (row row2 : conn.Conn Bf Rn)
    (hslot : SlotSome mem s at_ row)
    (hyes : ListenConflict mem s at_ row.ends.local_port row.bound)
    (hcl : arrive.Conn.close_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok row2) :
    ∃ back,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back) ∧
      Tcp.settle_listen mem s at_ = ok (true, { s with rows := back (some row2) }) := by
  obtain ⟨n, hn, -, hrow⟩ := hslot
  obtain ⟨b, hb, hiff⟩ := has_listen_conflict_spec laws s at_ row.ends.local_port row.bound n hn
  have hbt : b = true := hiff.mpr hyes
  subst hbt
  obtain ⟨o, back, hr, hrm⟩ := laws.rows.1 s.rows at_
  rw [hrow] at hr
  cases ok_inj hr
  refine ⟨back, hrm, ?_⟩
  unfold Tcp.settle_listen
  rw [hrow, bind_ok]
  try dsimp only
  rw [hb, bind_ok]
  simp only [↓reduceIte]
  rw [hrm, bind_ok]
  simp only [uncurry_apply_pair, hcl, bind_ok]

/-- The listen conflict scan and closing writeback depend only on the rows.
The host can raise its report and advice flags before or after settling. -/
theorem settle_listen_report_advice {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {s s' : Tcp M Bf Rn Rw Ow Ls}
    {at_ : Usize} {closed reports advice : Bool}
    (settled : Tcp.settle_listen mem s at_ = ok (closed, s')) :
    Tcp.settle_listen mem { s with reports_owed := reports, advice_owed := advice } at_ =
      ok (closed, { s' with reports_owed := reports, advice_owed := advice }) := by
  unfold Tcp.settle_listen at settled ⊢
  obtain ⟨o, read, settled⟩ := bind_ok_inv settled
  rw [read, bind_ok]
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj settled)
    rfl
  | some row =>
    dsimp only at settled ⊢
    obtain ⟨conflict, called, settled⟩ := bind_ok_inv settled
    have unchanged :
        Tcp.has_listen_conflict mem { s with reports_owed := reports, advice_owed := advice }
          at_ row.ends.local_port row.bound =
        Tcp.has_listen_conflict mem s at_ row.ends.local_port row.bound := rfl
    rw [unchanged, called, bind_ok]
    cases conflict with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj settled)
      rfl
    | true =>
      simp only [↓reduceIte] at settled ⊢
      obtain ⟨⟨present, back⟩, mutable, settled⟩ := bind_ok_inv settled
      rw [mutable, bind_ok]
      simp only [uncurry_apply_pair] at settled ⊢
      cases present with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj settled)
        rfl
      | some live =>
        dsimp only at settled ⊢
        obtain ⟨closedRow, closedRun, settled⟩ := bind_ok_inv settled
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj settled)
        rw [closedRun, bind_ok]

#print axioms settle_listen_report_advice

/-- No conflicting listener, in both orders: every other LISTEN row on the
port has a bound that does not overlap or is the same bound. The form the
LISTEN step takes. -/
theorem no_conflict_both {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
    (s : Tcp M Bf Rn Rw Ow Ls) (at_ : Usize) (row : conn.Conn Bf Rn)
    (hno : ¬ ListenConflict mem s at_ row.ends.local_port row.bound) :
    ∀ j r2, j ≠ at_ → SlotSome mem s j r2 →
      r2.state = .Listen → row.ends.local_port = r2.ends.local_port →
      (bounds_overlap row.bound r2.bound = ok false ∨ bounds_equal row.bound r2.bound = ok true) ∧
      (bounds_overlap r2.bound row.bound = ok false ∨ bounds_equal r2.bound row.bound = ok true) := by
  intro j r2 hj hs hst hp
  have h : bounds_overlap r2.bound row.bound = ok false ∨
      bounds_equal r2.bound row.bound = ok true := by
    obtain ⟨ov, hov⟩ := bounds_overlap_ok r2.bound row.bound
    obtain ⟨eq, heq⟩ := bounds_equal_ok r2.bound row.bound
    cases ov with
    | false => exact Or.inl hov
    | true =>
      cases eq with
      | true => exact Or.inr heq
      | false => exact absurd ⟨j, r2, hj, hs, hst, hp.symm, hov, heq⟩ hno
  exact ⟨by rw [bounds_overlap_symm, bounds_equal_symm]; exact h, h⟩

/-- Two LISTEN rows' passive OPEN bindings overlap (`awaitsOverlap`, the host
rule) only on the same port with overlapping bounds (`bounds_overlap`, the
row rule). -/
theorem awaitsOverlap_rows (b1 b2 : conn.Bound) (p1 p2 : U16)
    (h : TcpProtoSpec.HostForm.awaitsOverlap
      (⟨boundToAddr b1, UInt16.ofNat p1.val, none⟩ : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)
      ⟨boundToAddr b2, UInt16.ofNat p2.val, none⟩ = true) :
    p1 = p2 ∧ bounds_overlap b1 b2 = ok true := by
  unfold TcpProtoSpec.HostForm.awaitsOverlap at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, ha⟩ := h
  refine ⟨(TcpLayerDispatch.u16_ofNat_inj p1 p2).mp hp, ?_⟩
  cases b1 <;> cases b2 <;> simp only [boundToAddr, bounds_overlap, beq_iff_eq] at ha ⊢
  all_goals first
    | (injection ha with hbv
       rw [(UScalar.eq_equiv_bv_eq _ _).mpr hbv]
       simp)
    | (cases ha)

end TcpLayerTopHandshakeSynRecvSettle
