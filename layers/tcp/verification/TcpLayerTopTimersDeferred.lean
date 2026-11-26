import TcpLayerTopInv

/-! # Phase 4: clearing Form 2 deferrals (`Layer.unblocked`)

`Tcp::clear_deferred` (layers/tcp/src/lib.rs) clears the host's deferral
mask, sets `deferred_at` to `FAR`, and, when rows were deferred
(`DEFERRED_ROWS`), walks every row: a row marked `COLD_DEFERRED` loses the
mark and owes again. `Layer::unblocked` calls it when any deferral is set.

Proves, per function:
* `clear_deferred_loop_spec`: the walk over rows `at..count`.
* `clear_deferred_spec`: what `clear_deferred` leaves, read through
  `SlotSome` (every row is the old one, cleared when rows were deferred).
* `unblocked_spec`: `Layer::unblocked`.
* `unblocked_step`: the `unblocked_step` field of
  `TcpLayerTopAssembly.Phase4Timers`: `unblocked` keeps `TcpTopRel` with the
  same log and history.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersDeferred

/-! ## One row as `clear_deferred` leaves it -/

/-- The row `clear_deferred`'s walk writes back: the `COLD_DEFERRED` mark
cleared and `owes` set when the mark was on, else the row as it was. -/
def clrRow {Bf Rn : Type} (r : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  if (r.cold_mask &&& conn.COLD_DEFERRED) != 0#u8 then
    { r with owes := true, cold_mask := r.cold_mask &&& ~~~conn.COLD_DEFERRED }
  else r

/-- The row as the host's walk leaves it: cleared when rows were deferred. -/
def walkRow {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  if b then clrRow r else r

theorem u8_bne_zero_iff (x : U8) : (x != 0#u8) = true ↔ x.val ≠ 0 := by
  rw [bne_iff_ne]
  constructor
  · intro h hv
    exact h (UScalar.eq_of_val_eq (by rw [hv]; rfl))
  · intro h heq
    exact h (by rw [heq]; rfl)

theorem deferred_bit_iff (c : U8) :
    ((c &&& conn.COLD_DEFERRED) != 0#u8) = true ↔
      (c.val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  rw [u8_bne_zero_iff, UScalar.val_and]

theorem cleared_bit_zero (c : U8) :
    ((c &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 := by
  rw [← UScalar.val_and]
  have hbv : ((c &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).bv = 0#8 := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc,
      BitVec.not_and_self]
    simp
  have hv : ((c &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).val =
      ((c &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).bv.toNat := rfl
  rw [hv, hbv]
  rfl

private theorem cleared_preserves_cold_tx (c : U8) :
    ((c &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) = (c.val &&& conn.COLD_TX.val) := by
  rw [← UScalar.val_and, ← UScalar.val_and]
  have hbv : ((c &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_TX).bv = (c &&& conn.COLD_TX).bv := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
    have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_TX.bv = conn.COLD_TX.bv := by
      unfold conn.COLD_DEFERRED conn.COLD_TX; decide
    rw [h1]
  exact congrArg BitVec.toNat hbv

private theorem cleared_preserves_cold_rx (c : U8) :
    ((c &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) = (c.val &&& conn.COLD_RX.val) := by
  rw [← UScalar.val_and, ← UScalar.val_and]
  have hbv : ((c &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX).bv = (c &&& conn.COLD_RX).bv := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
    have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      unfold conn.COLD_DEFERRED conn.COLD_RX; decide
    rw [h1]
  exact congrArg BitVec.toNat hbv

private theorem walkRow_cold_mask_sound {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn)
    (h : ColdMaskSound r) : ColdMaskSound (walkRow b r) := by
  unfold walkRow
  split
  · unfold clrRow
    split
    · refine ⟨fun htx => ?_, fun hrx => ?_⟩
      · change ((r.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
        rw [cleared_preserves_cold_tx]; exact h.1 htx
      · change ((r.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
        rw [cleared_preserves_cold_rx]; exact h.2 hrx
    · exact h
  · exact h

/-- `clrRow` changes only `owes` and `cold_mask`. -/
theorem clrRow_eq {Bf Rn : Type} (r : conn.Conn Bf Rn) :
    ∃ o c, clrRow r = { r with owes := o, cold_mask := c } := by
  unfold clrRow
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨r.owes, r.cold_mask, rfl⟩

theorem walkRow_eq {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn) :
    ∃ o c, walkRow b r = { r with owes := o, cold_mask := c } := by
  unfold walkRow
  split
  · exact clrRow_eq r
  · exact ⟨r.owes, r.cold_mask, rfl⟩

/-- `RowMatchesInc` reads neither `owes` nor `cold_mask`. -/
theorem rmi_with {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) (o : Bool) (c : U8) (inc : Inc Msg) :
    RowMatchesInc lwB lwE l nm { row with owes := o, cold_mask := c } inc ↔
      RowMatchesInc lwB lwE l nm row inc :=
  ⟨fun h => { h with }, fun h => { h with }⟩

/-- A row without the mark is left as it is. -/
theorem clrRow_of_clear {Bf Rn : Type} (r : conn.Conn Bf Rn)
    (h : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) : clrRow r = r := by
  unfold clrRow
  have : ¬ (((r.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true) := by
    rw [deferred_bit_iff]; exact fun h' => h' h
  simp only [this, Bool.false_eq_true, ↓reduceIte]

theorem walkRow_of_clear {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn)
    (h : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) : walkRow b r = r := by
  unfold walkRow
  split
  · exact clrRow_of_clear r h
  · rfl

/-- After `clrRow` no row carries the mark. -/
theorem clrRow_bit_zero {Bf Rn : Type} (r : conn.Conn Bf Rn) :
    ((clrRow r).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold clrRow
  split
  · exact cleared_bit_zero r.cold_mask
  · rename_i hc
    rw [deferred_bit_iff] at hc
    exact Classical.byContradiction hc

/-- A row ready or deferred is ready or deferred after the walk. -/
theorem walkRow_ready {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn)
    (h : RowReadyOrDeferred r) : RowReadyOrDeferred (walkRow b r) := by
  unfold walkRow
  split
  · unfold clrRow
    split
    · exact Or.inl rfl
    · exact h
  · exact h

/-! ## `Tcp::clear_deferred` -/

section Walk

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The host after `clear_deferred`, with the walked rows `t'`. -/
abbrev cleared (s : Tcp M Bf Rn Rw Ow) (t' : Rw) : Tcp M Bf Rn Rw Ow :=
  { s with rows := t', deferred_mask := 0#u8, deferred_at := seq.FAR }

/-- One turn of the walk: the row at `at_` written back cleared. -/
theorem clear_deferred_loop_step (t : Rw) (count at_ at1 : Usize)
    (o0 : Option (conn.Conn Bf Rn)) (back0 : Option (conn.Conn Bf Rn) → Rw)
    (hlt : at_ < count)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut t at_ = ok (o0, back0))
    (hat1 : at_ + 1#usize = ok at1) :
    Tcp.clear_deferred_loop mem t count at_ =
      Tcp.clear_deferred_loop mem (back0 (o0.map clrRow)) count at1 := by
  cases o0 with
  | none =>
    conv_lhs => rw [Tcp.clear_deferred_loop]
    simp only [hlt, ↓reduceIte, hmut, bind_ok]
    simp [hat1]
  | some row =>
    conv_lhs => rw [Tcp.clear_deferred_loop]
    simp only [hlt, ↓reduceIte, hmut, bind_ok]
    by_cases hc : ((row.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true
    · have hcv := (deferred_bit_iff row.cold_mask).1 hc
      simp [hc, hcv, hat1, clrRow, lift]
    · have hcv : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
        rw [deferred_bit_iff] at hc; exact Classical.byContradiction hc
      simp [hc, hcv, hat1, clrRow, lift]

theorem clear_deferred_loop_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst) :
    ∀ (fuel : Nat) (t : Rw) (count at_ : Usize), count.val - at_.val ≤ fuel →
      ∃ t', Tcp.clear_deferred_loop mem t count at_ = ok t' ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count t ∧
        ∀ (i : Usize) o, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok o →
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' i =
            ok (if at_.val ≤ i.val ∧ i.val < count.val then o.map clrRow else o) := by
  intro fuel
  induction fuel with
  | zero =>
    intro t count at_ hfuel
    refine ⟨t, ?_, rfl, ?_⟩
    · unfold Tcp.clear_deferred_loop
      have hge : ¬ (at_ < count) := fun hlt => by
        have : at_.val < count.val := hlt; omega
      simp only [hge, ↓reduceIte]
    · intro i o hio
      have : ¬ (at_.val ≤ i.val ∧ i.val < count.val) := fun ⟨h1, h2⟩ => by omega
      simp only [this, ↓reduceIte]
      exact hio
  | succ fuel ih =>
    intro t count at_ hfuel
    by_cases hlt : at_.val < count.val
    · have hlt' : at_ < count := hlt
      obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 t at_
      obtain ⟨at1, hat1, hat1v⟩ :=
        ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
      have hcnt1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back0 (o0.map clrRow)) =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count t := by
        cases o0 with
        | none => exact congrArg _ (hRows.2.2.2 t at_ back0 hmut0)
        | some row => exact (hRows.2.1 t at_ row back0 hmut0 (clrRow row)).1
      have hread1 : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 (o0.map clrRow)) j =
          if j = at_ then ok (o0.map clrRow)
          else mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j := by
        intro j
        cases o0 with
        | none =>
          show mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back0 none) j = _
          rw [hRows.2.2.2 t at_ back0 hmut0]
          split
          · rename_i hj; subst hj; rw [hrow0]; rfl
          · rfl
        | some row =>
          exact (hRows.2.1 t at_ row back0 hmut0 (clrRow row)).2 j
      have hstep := clear_deferred_loop_step mem t count at_ at1 o0 back0 hlt' hmut0 hat1
      obtain ⟨t', hloop, hcnt', hrd'⟩ := ih (back0 (o0.map clrRow)) count at1 (by omega)
      refine ⟨t', hstep.trans hloop, hcnt'.trans hcnt1, ?_⟩
      intro i o hio
      by_cases heq : i = at_
      · subst heq
        have h1 := hread1 i
        simp only [↓reduceIte] at h1
        rw [hrd' i _ h1]
        rw [hrow0] at hio
        obtain rfl := ok_inj hio
        have hn1 : ¬ (at1.val ≤ i.val) := by omega
        have hy : (i.val ≤ i.val ∧ i.val < count.val) := ⟨Nat.le_refl _, hlt⟩
        simp only [hn1, false_and, hy, and_self, ↓reduceIte, ite_true]
      · have hne : i.val ≠ at_.val := fun h0 => heq (UScalar.eq_of_val_eq h0)
        have h1 := hread1 i
        simp only [heq, ↓reduceIte] at h1
        rw [hio] at h1
        rw [hrd' i o h1]
        have hiff : (at1.val ≤ i.val ∧ i.val < count.val) ↔
            (at_.val ≤ i.val ∧ i.val < count.val) := by omega
        simp only [hiff]
    · refine ⟨t, ?_, rfl, ?_⟩
      · unfold Tcp.clear_deferred_loop
        have hge : ¬ (at_ < count) := fun h0 => hlt h0
        simp only [hge, ↓reduceIte]
      · intro i o hio
        have : ¬ (at_.val ≤ i.val ∧ i.val < count.val) := fun ⟨_, h2⟩ => by omega
        simp only [this, ↓reduceIte]
        exact hio

/-- `clear_deferred`: the mask is cleared, `deferred_at` is `FAR`, and every
present row is the old one, cleared when rows were deferred. -/
theorem clear_deferred_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow)
    (hcnt : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true →
      ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n) :
    ∃ t', Tcp.clear_deferred mem s = ok (cleared s t') ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      ∀ i row', SlotSome mem (cleared s t') i row' ↔
        ∃ row, SlotSome mem s i row ∧
          row' = walkRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := by
  by_cases hb : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
  · obtain ⟨n, hn⟩ := hcnt hb
    obtain ⟨t', hloop, hcnt', hrd'⟩ :=
      clear_deferred_loop_spec mem hRows n.val s.rows n 0#usize (by simp)
    refine ⟨t', ?_, hcnt', ?_⟩
    · unfold Tcp.clear_deferred
      simp only [lift, bind_ok, hb, ↓reduceIte, hn, hloop]
    · intro i row'
      simp only [hb, walkRow, ↓reduceIte]
      constructor
      · rintro ⟨n', hn0, hi, hrow0⟩
        have hn' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n' := hn0
        have hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' i =
            ok (some row') := hrow0
        rw [hcnt', hn] at hn'
        have hnn : n = n' := ok_inj hn'
        subst hnn
        obtain ⟨o', back', ho', -⟩ := hRows.1 s.rows i
        rw [hrd' i o' ho'] at hrow
        have hc : ((0#usize).val ≤ i.val ∧ i.val < n.val) := ⟨by simp, hi⟩
        simp only [hc, and_self, ↓reduceIte, ite_true] at hrow
        cases o' with
        | none => cases ok_inj hrow
        | some r =>
          obtain rfl := Option.some.inj (ok_inj hrow)
          exact ⟨r, ⟨n, hn, hi, ho'⟩, rfl⟩
      · rintro ⟨r, ⟨n', hn', hi, hrow⟩, rfl⟩
        rw [hn] at hn'
        have hnn : n = n' := ok_inj hn'
        subst hnn
        refine ⟨n, by rw [hcnt', hn], hi, ?_⟩
        rw [hrd' i _ hrow]
        have hc : ((0#usize).val ≤ i.val ∧ i.val < n.val) := ⟨by simp, hi⟩
        simp only [hc, and_self, ↓reduceIte, ite_true]
        rfl
  · refine ⟨s.rows, ?_, rfl, ?_⟩
    · unfold Tcp.clear_deferred
      simp only [lift, bind_ok, hb, Bool.false_eq_true, ↓reduceIte]
    · intro i row'
      have hb' : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = false := by
        rwa [Bool.not_eq_true] at hb
      simp only [hb', walkRow, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact ⟨row', h, rfl⟩
      · rintro ⟨r, h, rfl⟩; exact h

end Walk

/-! ## `unblocked` keeps `TcpTopRel` -/

section Keep

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

theorem zero_and_u8 (x : U8) : (0#u8 &&& x) = 0#u8 :=
  UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.zero_and _)

theorem zero_and_ne (x : U8) : ¬ ((0#u8 &&& x) ≠ 0#u8) := fun h => h (zero_and_u8 x)

/-! ### Fields the walk keeps -/

section Fields

variable {Bf' Rn' : Type} (b : Bool) (r : conn.Conn Bf' Rn')

theorem walkRow_state : (walkRow b r).state = r.state := by
  obtain ⟨o, c, h⟩ := walkRow_eq b r; rw [h]

theorem walkRow_reset : (walkRow b r).reset = r.reset := by
  obtain ⟨o, c, h⟩ := walkRow_eq b r; rw [h]

theorem walkRow_reports : (walkRow b r).reports = r.reports := by
  obtain ⟨o, c, h⟩ := walkRow_eq b r; rw [h]

theorem walkRow_generation : (walkRow b r).generation = r.generation := by
  obtain ⟨o, c, h⟩ := walkRow_eq b r; rw [h]

theorem walkRow_now : (walkRow b r).now = r.now := by
  obtain ⟨o, c, h⟩ := walkRow_eq b r; rw [h]

theorem walkRow_id (i : Usize) : slotRecordId i (walkRow b r) = slotRecordId i r := by
  unfold slotRecordId; rw [walkRow_generation]

/-- A row that owes still owes after the walk. -/
theorem walkRow_owes (h : r.owes = true) : (walkRow b r).owes = true := by
  unfold walkRow clrRow
  split
  · split
    · rfl
    · exact h
  · exact h

/-- A deferred row walked with the rows' mask set owes after the walk. -/
theorem walkRow_owes_of_deferred (hb : b = true)
    (h : (r.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0) : (walkRow b r).owes = true := by
  unfold walkRow clrRow
  have hc : ((r.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true := (deferred_bit_iff _).2 h
  simp only [hb, hc, ↓reduceIte]

/-- Without the rows' mask the walk leaves a row as it was. -/
theorem walkRow_false : walkRow false r = r := by
  unfold walkRow; rfl

end Fields

section Rows

variable {s : Tcp M Bf Rn Rw Ow} {t' : Rw} {b : Bool}
  (hiff : ∀ i row', SlotSome mem (cleared s t') i row' ↔
    ∃ row, SlotSome mem s i row ∧ row' = walkRow b row)

include hiff

theorem slot_back {i : Usize} {row' : conn.Conn Bf Rn}
    (h : SlotSome mem (cleared s t') i row') :
    ∃ row, SlotSome mem s i row ∧ row' = walkRow b row :=
  (hiff i row').1 h

theorem slot_fwd {i : Usize} {row : conn.Conn Bf Rn} (h : SlotSome mem s i row) :
    SlotSome mem (cleared s t') i (walkRow b row) :=
  (hiff i _).2 ⟨row, h, rfl⟩

omit hiff in
theorem rmi_walk {l : List (CallsEv Msg)} {nm : Nat} (row : conn.Conn Bf Rn) (inc : Inc Msg) :
    RowMatchesInc (bufLaw laws) (runsLaw laws) l nm (walkRow b row) inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc := by
  obtain ⟨o, c, heq⟩ := walkRow_eq b row
  rw [heq]
  exact rmi_with _ _ l nm row o c inc

theorem active_back {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}
    {row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ActiveRowInc mem laws (cleared s t') cs l i row' inc) :
    ∃ row, ActiveRowInc mem laws s cs l i row inc ∧ row' = walkRow b row := by
  obtain ⟨hs, hst, hlast, hm⟩ := h
  obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
  rw [walkRow_state] at hst
  rw [walkRow_id] at hlast hm
  exact ⟨row, ⟨hrow, hst, hlast, (rmi_walk (b := b) (laws := laws) row inc).1 hm⟩, rfl⟩

theorem owns_fwd {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (h : ActiveRowOwns mem laws s l nm inc) :
    ActiveRowOwns mem laws (cleared s t') l nm inc := by
  obtain ⟨i, row, hs, hst, hid, hm⟩ := h
  refine ⟨i, walkRow b row, slot_fwd hiff hs, ?_, ?_, ?_⟩
  · rw [walkRow_state]; exact hst
  · rw [walkRow_id]; exact hid
  · exact (rmi_walk (b := b) (laws := laws) row inc).2 hm

end Rows

/-- `clear_deferred` keeps `TcpTopRel`, with the same log and history. -/
theorem clear_deferred_keeps {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} (hRel : TcpTopRel mem laws config key s l h) :
    ∃ s', Tcp.clear_deferred mem s = ok s' ∧ TcpTopRel mem laws config key s' l h := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hcnt : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true →
      ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n := by
    intro _
    obtain ⟨n, hn, -⟩ := hrows.count_ok
    exact ⟨n, hn⟩
  obtain ⟨t', hcd, hcnt', hiff⟩ := clear_deferred_spec mem laws.rows s hcnt
  refine ⟨cleared s t', hcd, ?_⟩
  set b := ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) with hbdef
  have hcntEq : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count (cleared s t').rows = ok n →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n := by
    intro n hn
    have hn' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n := hn
    rwa [hcnt'] at hn'
  have hci := hRel.clock_inv
  have hq := hRel.host_queue
  refine
    { kept := hRel.kept
      clock_inv := ?_
      host_queue := ?_
      witness := ⟨cs, hreads, ?_, ?_, ?_⟩
      no_wire_close := hRel.no_wire_close }
  · -- ClockInv
    exact
      { key_eq := hci.key_eq
        non_decreasing := hci.non_decreasing
        clock_eq := hci.clock_eq
        host_time_le := hci.host_time_le
        owed_cap_pos := hci.owed_cap_pos
        owed_cap_ok := hci.owed_cap_ok
        owed_len_le := hci.owed_len_le
        owed_start_lt := hci.owed_start_lt
        turn_bound := fun n hn hpos => hci.turn_bound n (hcntEq n hn) hpos
        deferred_clock := fun hne => (hne rfl).elim
        row_now_le := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_now]
          exact hci.row_now_le i row hrow }
  · -- HostQueueInv
    obtain ⟨ost, ho1, ho2, ho3, ho4, ho5, ho6⟩ := hq.owed_match
    obtain ⟨prs, hp1, hnd, hp2, hp3⟩ := hq.pending_reports_match
    exact
      { owed_match := ⟨ost, ho1, ho2, ho3, ho4,
          fun nm entry hmem => by
            obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hid, hrs, hm⟩ := ho5 nm entry hmem
            refine ⟨i, walkRow b row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, slot_fwd hiff hs, ?_, ?_, hm⟩
            · rw [walkRow_id]; exact hid
            · rw [walkRow_reset]; exact hrs,
          fun i row' ends seqNo tos hop ts_p ts_v ts_e hs hrs => by
            obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
            rw [walkRow_reset] at hrs
            rw [walkRow_id]
            exact ho6 i row ends seqNo tos hop ts_p ts_v ts_e hrow hrs⟩
        deferred_rows_sync := by
          rintro ⟨i, row', hs, hst, hbit⟩
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_state] at hst
          by_cases hb : b = true
          · have hz := clrRow_bit_zero row
            simp only [walkRow, hb, ↓reduceIte] at hbit
            exact absurd hz hbit
          · have hb' : b = false := by rwa [Bool.not_eq_true] at hb
            simp only [walkRow, hb', Bool.false_eq_true, ↓reduceIte] at hbit
            have hz : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
              have : ¬ (((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true) := by
                rw [← hbdef]; exact hb
              rw [bne_iff_ne] at this
              exact Classical.byContradiction this
            exact absurd hz (hq.deferred_rows_sync ⟨i, row, hrow, hst, hbit⟩)
        deferred_row_logged := fun i row' hs hst hbit => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_state] at hst
          by_cases hb : b = true
          · have hz := clrRow_bit_zero row
            simp only [walkRow, hb, ↓reduceIte] at hbit
            exact absurd hz hbit
          · have hb' : b = false := by rwa [Bool.not_eq_true] at hb
            simp only [walkRow, hb', Bool.false_eq_true, ↓reduceIte] at hbit
            have hz : (s.deferred_mask &&& DEFERRED_ROWS) = 0#u8 := by
              have : ¬ (((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true) := by
                rw [← hbdef]; exact hb
              rw [bne_iff_ne] at this
              exact Classical.byContradiction this
            exact absurd hz (hq.deferred_rows_sync ⟨i, row, hrow, hst, hbit⟩)
        deferred_owed_imp := fun hne => absurd hne (zero_and_ne _)
        deferred_mask_bits := zero_and_u8 _
        deferred_at_far := fun _ => rfl
        reports_owed_sound := fun hr i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_reports]
          exact hq.reports_owed_sound hr i row hrow
        advice_owed_sound := fun ha i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hq.advice_owed_sound ha i row hrow
        pending_reports_match := ⟨prs, hp1, hnd,
          fun i row' hs => by
            obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
            unfold rowPendingReports
            rw [walkRow_reports]
            exact hp2 i row hrow,
          fun nm r => by
            rw [hp3 nm r]
            constructor
            · rintro ⟨i, row, hs, hid, hr⟩
              refine ⟨i, walkRow b row, slot_fwd hiff hs, ?_, ?_⟩
              · rw [walkRow_id]; exact hid
              · unfold rowPendingReports at hr ⊢
                rw [walkRow_reports]; exact hr
            · rintro ⟨i, row', hs, hid, hr⟩
              obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
              rw [walkRow_id] at hid
              unfold rowPendingReports at hr
              rw [walkRow_reports] at hr
              exact ⟨i, row, hrow, hid, hr⟩⟩ }
  · -- RowsInv
    obtain ⟨n0, hn0, hcfg⟩ := hrows.count_ok
    exact
      { count_ok := ⟨n0, by
            show mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n0
            rw [hcnt', hn0], hcfg⟩
        gen_mono := fun i row' g hs hg => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_generation]
          exact hrows.gen_mono i row g hrow hg
        cold_mask_sound := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          exact walkRow_cold_mask_sound b row (hrows.cold_mask_sound i row hrow)
        live_no_reset := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_state] at hne
          rw [walkRow_reset]
          exact hrows.live_no_reset i row hrow hne
        live_no_close_report := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hrows.live_no_close_report i row hrow hne
        est_fin_none := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.est_fin_none i row hrow
        echo_negotiated := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.echo_negotiated i row hrow
        rx_shift_eq := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.rx_shift_eq i row hrow
        retrans_limits_wf := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.retrans_limits_wf i row hrow
        syn_una_iss_sync := fun i row' hs hft => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hft ⊢
          exact hrows.syn_una_iss_sync i row hrow hft
        ts_offset_sync := fun i row' hs hft => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hft ⊢
          exact hrows.ts_offset_sync i row hrow hft
        receive_shift_sync := fun i row' hs hft => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hft ⊢
          exact hrows.receive_shift_sync i row hrow hft
        pre_sync_clean := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hrows.pre_sync_clean i row hrow
        send_max_le_buf := fun i row' hs hft => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hft ⊢
          exact hrows.send_max_le_buf i row hrow hft
        reopen_no_syn_data := hrows.reopen_no_syn_data
        listen_start_clean := hrows.listen_start_clean
        all_syns_ws := hrows.all_syns_ws
        slot_wf := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          have hw := hrows.slot_wf i row hrow
          by_cases hclr : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
          · rw [walkRow_of_clear b row hclr]
            exact hw
          · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hcl, hli, hft⟩ := hw
            have hncl : row.state ≠ .Closed := fun hc => hclr (hcl hc).2.2
            obtain ⟨o, c, heq⟩ := walkRow_eq b row
            rw [heq]
            refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
              fun hc => absurd hc hncl, fun hl => ?_, fun hf => ?_⟩
            · obtain ⟨hw', inc, hl1, hm, hg⟩ := hli hl
              exact ⟨hw', inc, hl1, (rmi_with _ _ _ _ row o c inc).2 hm, hg⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, inc, hl1, hm, hg⟩ := hft hf
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                inc, hl1, (rmi_with _ _ _ _ row o c inc).2 hm, hg⟩
        closed_inc_ended := fun nm hnm inc hinc hno =>
          hrows.closed_inc_ended nm hnm inc hinc (fun ho => hno (owns_fwd (b := b) hiff ho))
        unique_tcb := fun i j r1' r2' hij hs1 hs2 hf1 hf2 => by
          obtain ⟨r1, hr1, rfl⟩ := slot_back (b := b) hiff hs1
          obtain ⟨r2, hr2, rfl⟩ := slot_back (b := b) hiff hs2
          obtain ⟨o1, c1, he1⟩ := walkRow_eq b r1
          obtain ⟨o2, c2, he2⟩ := walkRow_eq b r2
          rw [he1] at hf1
          rw [he2] at hf2
          rw [he1, he2]
          exact hrows.unique_tcb i j r1 r2 hij hr1 hr2 hf1 hf2
        unique_listen := fun i j r1' r2' hij hs1 hs2 hl1 hl2 hp => by
          obtain ⟨r1, hr1, rfl⟩ := slot_back (b := b) hiff hs1
          obtain ⟨r2, hr2, rfl⟩ := slot_back (b := b) hiff hs2
          obtain ⟨o1, c1, he1⟩ := walkRow_eq b r1
          obtain ⟨o2, c2, he2⟩ := walkRow_eq b r2
          rw [he1] at hl1
          rw [he2] at hl2
          rw [he1, he2] at hp
          rw [he1, he2]
          exact hrows.unique_listen i j r1 r2 hij hr1 hr2 hl1 hl2 hp
        reopen_saved_sync := fun i row' inc ha hftw => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [walkRow_id]
          rw [heq] at hftw ⊢
          exact hrows.reopen_saved_sync i row inc hrow hftw }
  · -- NotBeforeInv
    exact
      { rto_floor := fun i row' inc ha hne => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.rto_floor i row inc hrow hne
        persist_floor := fun i row' inc ha hne => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.persist_floor i row inc hrow hne
        persist_at_una := fun i row' inc ha hne => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.persist_at_una i row inc hrow hne
        time_wait_exact := fun i row' inc ha htw => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at htw ⊢
          exact hnb.time_wait_exact i row inc hrow htw
        time_wait_only := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.time_wait_only i row hrow hne
        user_timeout_valid := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.user_timeout_valid i row hrow hne
        idle_positive_and_eligible := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hne ⊢
          exact hnb.idle_positive_and_eligible i row hrow hne
        idle_deadlines_exact := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hnb.idle_deadlines_exact i row hrow
        rtt_min_floor := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hnb.rtt_min_floor i row hrow
        timers_wake_eq := fun i row' hs => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq]
          exact hnb.timers_wake_eq i row hrow }
  · -- DueInv
    exact
      { owed_conn_replies := fun i row' inc ha hne => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          exact walkRow_ready b row (hdue.owed_conn_replies i row inc hrow hne)
        active_open_syn_due := fun i row' inc ha hst hnx => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          have hready := walkRow_ready b row
          rw [heq] at hst hnx hready ⊢
          exact hready (hdue.active_open_syn_due i row inc hrow hst hnx)
        unsent_progress := fun i row' inc ha h4 hns hbuf hum => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          have hready := walkRow_ready b row
          rw [heq] at h4 hns hbuf hum hready ⊢
          rcases hdue.unsent_progress i row inc hrow h4 hns hbuf hum with hr | hp | hfar
          · exact Or.inl (hready hr)
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr hfar)
        ack_deadline_armed := fun i row' inc idx rx ha hrx hneed hnot => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨hs1, hs2, hs3, hr⟩ := hdue.ack_deadline_armed i row inc idx rx hrow hrx hneed hnot
          have howes := walkRow_owes b row
          have hdef := walkRow_owes_of_deferred b row
          rw [walkRow_id]
          by_cases hb : b = true
          · obtain ⟨o, c, heq⟩ := walkRow_eq b row
            rw [heq] at howes hdef ⊢
            refine ⟨hs1, hs2, hs3, ?_⟩
            rcases hr with ⟨ha1, ha2⟩ | ⟨ha1, ha2, -⟩ | ha3
            · exact Or.inl ⟨ha1, howes ha2⟩
            · exact Or.inl ⟨ha1, hdef hb ha2⟩
            · exact Or.inr (Or.inr ha3)
          · have hb' : b = false := by rwa [Bool.not_eq_true] at hb
            rw [hb', walkRow_false]
            exact ⟨hs1, hs2, hs3, hr⟩
        unacked_rto_armed := fun i row' inc t0 ha ht0 => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          obtain ⟨hlt, hr⟩ := hdue.unacked_rto_armed i row inc t0 hrow ht0
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hready ⊢
          rcases hr with hr | hr | hr
          · exact ⟨hlt, Or.inl (hready hr)⟩
          · exact ⟨hlt, Or.inr (Or.inl hr)⟩
          · exact ⟨hlt, Or.inr (Or.inr hr)⟩
        zwp_armed := fun i row' inc bb ha hpw hlen => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hlen hready ⊢
          obtain ⟨hz1, hz2⟩ := hdue.zwp_armed i row inc bb hrow hpw hlen
          exact ⟨fun he => (hz1 he).imp_left hready, fun hl => (hz2 hl).imp_left hready⟩
        fin_queued_progress := fun i row' inc ha hfin => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hfin hready ⊢
          exact (hdue.fin_queued_progress i row inc hrow hfin).imp_left hready
        fin_queued_ready := fun i row' inc ha hfin hum hlen => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          have hready := walkRow_ready b row
          obtain ⟨o, c, heq⟩ := walkRow_eq b row
          rw [heq] at hfin hum hlen hready ⊢
          exact hready (hdue.fin_queued_ready i row inc hrow hfin hum hlen)
        pending_reset_tracked := fun i row' hs hne => by
          obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
          rw [walkRow_reset] at hne
          exact walkRow_owes b row (hdue.pending_reset_tracked i row hrow hne)
        pending_report_pullable := fun i row' inc ha hnp => by
          obtain ⟨row, hrow, rfl⟩ := active_back (b := b) hiff ha
          rw [walkRow_reports]
          exact hdue.pending_report_pullable i row inc hrow hnp }

/-- `Layer::unblocked`: `clear_deferred` when any deferral is set. -/
theorem unblocked_spec (s : Tcp M Bf Rn Rw Ow) :
    (tcpTakes mem).LayerInst.unblocked s =
      (if s.deferred_mask != 0#u8 then Tcp.clear_deferred mem s else ok s) := rfl

/-- The `unblocked_step` field of `TcpLayerTopAssembly.Phase4Timers`. -/
theorem unblocked_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hRel : TcpTopRel mem laws config key s l h) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopRel mem laws config key s' l h := by
  rw [unblocked_spec]
  split
  · exact clear_deferred_keeps hRel
  · exact ⟨s, rfl, hRel⟩

#print axioms unblocked_step

end Keep

end TcpLayerTopTimersDeferred
