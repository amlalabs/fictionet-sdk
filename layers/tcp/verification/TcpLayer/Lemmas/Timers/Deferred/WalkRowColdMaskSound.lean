import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Tcp.ClearDeferred
import TcpLayer.Effect.Tcp.ClearDeferredLoop

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersDeferred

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
  `MeetsRfc`: `unblocked` keeps `TcpTopRel` with the
  same log and history.
-/

/-! ## One row as `clear_deferred` leaves it -/

/-- The row `clear_deferred`'s walk writes back: the `COLD_DEFERRED` mark
cleared and `owes` set when the mark was on, else the row as it was. -/
def clrRow {Bf Rn : Type} (r : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  if (r.cold_mask &&& conn.COLD_DEFERRED) != 0#u8 then
    { TcpEffect.putOff false r with owes := true }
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
      rewrite [conn.COLD_DEFERRED_eq, conn.COLD_TX_eq]; decide
    rw [h1]
  exact congrArg BitVec.toNat hbv

private theorem cleared_preserves_cold_rx (c : U8) :
    ((c &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) = (c.val &&& conn.COLD_RX.val) := by
  rw [← UScalar.val_and, ← UScalar.val_and]
  have hbv : ((c &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_RX).bv = (c &&& conn.COLD_RX).bv := by
    rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
    have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_RX.bv = conn.COLD_RX.bv := by
      rewrite [conn.COLD_DEFERRED_eq, conn.COLD_RX_eq]; decide
    rw [h1]
  exact congrArg BitVec.toNat hbv

theorem walkRow_cold_mask_sound {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn)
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

/-- `clrRow` changes only `owes` and what `put_off` writes. -/
theorem clrRow_eq {Bf Rn : Type} (r : conn.Conn Bf Rn) :
    ∃ o c, clrRow r = { TcpEffect.withMark r c with owes := o } := by
  unfold clrRow
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨r.owes, ⟨r.incarnation.cold_mask, r.incarnation.keep_alive_at, r.incarnation.user_timeout_at,
      r.incarnation.timers.idle, r.incarnation.timers.wake⟩, rfl⟩

theorem walkRow_eq {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn) :
    ∃ o c, walkRow b r = { TcpEffect.withMark r c with owes := o } := by
  unfold walkRow
  split
  · exact clrRow_eq r
  · exact ⟨r.owes, ⟨r.incarnation.cold_mask, r.incarnation.keep_alive_at, r.incarnation.user_timeout_at,
      r.incarnation.timers.idle, r.incarnation.timers.wake⟩, rfl⟩

/-- The host's walk keeps the `COLD_LIMITED` bit: it clears only `COLD_DEFERRED`. -/
theorem walkRow_limited {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn) :
    ((walkRow b r).cold_mask.val &&& conn.COLD_LIMITED.val) =
      (r.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  unfold walkRow TcpLayerTopTimersDeferred.clrRow
  split
  · split
    · change ((r.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_LIMITED.val) =
        (r.cold_mask.val &&& conn.COLD_LIMITED.val)
      rw [← UScalar.val_and, ← UScalar.val_and]
      have hbv : ((r.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_LIMITED).bv =
          (r.cold_mask &&& conn.COLD_LIMITED).bv := by
        rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
        have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_LIMITED.bv = conn.COLD_LIMITED.bv := by
          rewrite [conn.COLD_DEFERRED_eq, conn.COLD_LIMITED_eq]; decide
        rw [h1]
      exact congrArg BitVec.toNat hbv
    · rfl
  · rfl

/-- The host's walk keeps the `COLD_IW` bit: it clears only `COLD_DEFERRED`. -/
theorem walkRow_iw {Bf Rn : Type} (b : Bool) (r : conn.Conn Bf Rn) :
    ((walkRow b r).cold_mask.val &&& conn.COLD_IW.val) =
      (r.cold_mask.val &&& conn.COLD_IW.val) := by
  unfold walkRow TcpLayerTopTimersDeferred.clrRow
  split
  · split
    · change ((r.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_IW.val) =
        (r.cold_mask.val &&& conn.COLD_IW.val)
      rw [← UScalar.val_and, ← UScalar.val_and]
      have hbv : ((r.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_IW).bv =
          (r.cold_mask &&& conn.COLD_IW).bv := by
        rw [UScalar.bv_and, UScalar.bv_and, UScalar.bv_and, UScalar.bv_not, BitVec.and_assoc]
        have h1 : (~~~conn.COLD_DEFERRED.bv) &&& conn.COLD_IW.bv = conn.COLD_IW.bv := by
          rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq]; decide
        rw [h1]
      exact congrArg BitVec.toNat hbv
    · rfl
  · rfl

/-- `RowMatchesInc` reads neither `owes` nor what `put_off` writes. -/
theorem rmi_with {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) (o : Bool) (c : TcpEffect.MarkParts) (inc : Inc Msg) :
    RowMatchesInc deviceMtu lwB lwE l nm { TcpEffect.withMark row c with owes := o } inc ↔
      RowMatchesInc deviceMtu lwB lwE l nm row inc :=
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

section Walk

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-! ## `Tcp::clear_deferred` -/

/-- The host after `clear_deferred`, with the walked rows `t'`. -/
abbrev cleared (s : Tcp M Bf Rn Rw Ow) (t' : Rw) : Tcp M Bf Rn Rw Ow :=
  { s with rows := t', deferred_mask := 0#u8, deferred_at := seq.FAR }

/-- One turn of the walk: the row at `at_` written back cleared. -/
theorem clear_deferred_loop_step (t : Rw) (count at_ at1 : Usize)
    (o0 : Option (conn.Conn Bf Rn)) (back0 : Option (conn.Conn Bf Rn) → Rw)
    (hlt : at_ < count)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut t at_ = ok (o0, back0))
    (hat1 : at_ + 1#usize = ok at1) :
    Tcp.clear_deferred_loop mem t count at_ =
      Tcp.clear_deferred_loop mem (back0 (o0.map clrRow)) count at1 := by
  cases o0 with
  | none =>
    conv_lhs => rw [TcpEffect.Tcp.clear_deferred_loop_eq]
    simp only [hlt, ↓reduceIte, hmut, bind_ok]
    simp [hat1]
  | some row =>
    conv_lhs => rw [TcpEffect.Tcp.clear_deferred_loop_eq]
    simp only [hlt, ↓reduceIte, hmut, bind_ok]
    by_cases hc : ((row.cold_mask &&& conn.COLD_DEFERRED) != 0#u8) = true
    · have hcv := (deferred_bit_iff row.cold_mask).1 hc
      simp [hc, hcv, hat1, clrRow, lift, TcpEffect.put_off_eq]
    · have hcv : (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
        rw [deferred_bit_iff] at hc; exact Classical.byContradiction hc
      simp [hc, hcv, hat1, clrRow, lift, TcpEffect.put_off_eq]

theorem clear_deferred_loop_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (t : Rw) (count at_ : Usize), count.val - at_.val ≤ fuel →
      ∃ t', Tcp.clear_deferred_loop mem t count at_ = ok t' ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t ∧
        ∀ (i : Usize) o, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok o →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' i =
            ok (if at_.val ≤ i.val ∧ i.val < count.val then o.map clrRow else o) := by
  intro _ t count start _
  obtain ⟨get, write, _, leave⟩ := hRows
  let rows := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  let Inv (i : Usize) (current : Rw) :=
    start.val ≤ i.val ∧ i.val ≤ max start.val count.val ∧
    rows.count current = rows.count t ∧
    ∀ j o, rows.row t j = ok o →
      rows.row current j = ok (if start.val ≤ j.val ∧ j.val < i.val then o.map clrRow else o)
  let Post (current : Rw) :=
    rows.count current = rows.count t ∧
    ∀ j o, rows.row t j = ok o →
      rows.row current j = ok (if start.val ≤ j.val ∧ j.val < count.val then o.map clrRow else o)
  have initial : Inv start t := by
    refine ⟨Nat.le_refl _, Nat.le_max_left _ _, rfl, ?_⟩
    intro j o read
    have outside : ¬ (start.val ≤ j.val ∧ j.val < start.val) := by omega
    simpa only [outside, ↓reduceIte] using read
  have advance : ∀ i next current, i.val < count.val → i + 1#usize = ok next →
      Inv i current → ∃ changed, TcpEffect.ClearDeferredStep mem i current changed ∧ Inv next changed := by
    intro i next current below inc inv
    obtain ⟨lower, _, countEq, readEq⟩ := inv
    have nextValue : next.val = i.val + 1 := by simpa using Library.add_val inc
    obtain ⟨slot, back, atRow, atMut⟩ := get current i
    have mapEq : slot.map TcpEffect.clearDeferredRow = slot.map clrRow := by
      cases slot with
      | none => rfl
      | some _ => rfl
    let changed := back (slot.map clrRow)
    have countChange : rows.count changed = rows.count current := by
      cases slot with
      | none => exact congrArg rows.count (leave current i back atMut)
      | some row => exact (write current i row back atMut (clrRow row)).left
    have rowChange (j : Usize) : rows.row changed j =
        if j = i then ok (slot.map clrRow) else rows.row current j := by
      cases slot with
      | none =>
        change rows.row (back none) j = _
        rw [leave current i back atMut]
        by_cases same : j = i
        · subst j
          simpa only [↓reduceIte, Option.map_none] using atRow
        · simp only [same, ↓reduceIte]
      | some row => exact (write current i row back atMut (clrRow row)).right j
    refine ⟨changed, ?_, ⟨by omega, Nat.le_trans (by omega) (Nat.le_max_right _ _),
      countChange.trans countEq, ?_⟩⟩
    · dsimp only [changed]
      rw [← mapEq]
      exact .read (read := atMut)
    · intro j o originalRead
      rw [rowChange]
      by_cases same : j = i
      · subst j
        have previous : ¬ (start.val ≤ i.val ∧ i.val < i.val) := by omega
        have currentRead := readEq i o originalRead
        simp only [previous, ↓reduceIte] at currentRead
        rw [atRow] at currentRead
        obtain rfl := Library.ok_inj currentRead
        have now : start.val ≤ i.val ∧ i.val < next.val := ⟨lower, by omega⟩
        simp [now]
      · have different : j.val ≠ i.val := fun equal => same (UScalar.eq_of_val_eq equal)
        have beforeNext : (start.val ≤ j.val ∧ j.val < next.val) ↔
            (start.val ≤ j.val ∧ j.val < i.val) := by omega
        simpa only [same, ↓reduceIte, beforeNext] using readEq j o originalRead
  have done : ∀ i current, ¬ i.val < count.val → Inv i current → Post current := by
    intro i current past inv
    obtain ⟨_, upper, countEq, readEq⟩ := inv
    refine ⟨countEq, ?_⟩
    intro j o read
    have doneRange : (start.val ≤ j.val ∧ j.val < i.val) ↔
        (start.val ≤ j.val ∧ j.val < count.val) := by omega
    simpa only [doneRange] using readEq j o read
  obtain ⟨out, fold, post⟩ := Loop.LoopFold.exists_of_invariant
    (Step := TcpEffect.ClearDeferredStep mem) (n := count) Inv Post initial advance done
  exact ⟨out, (TcpEffect.clear_deferred_loop_effect mem count start t out).mpr fold,
    post.left, post.right⟩

/-- `clear_deferred`: the mask is cleared, `deferred_at` is `FAR`, and every
present row is the old one, cleared when rows were deferred. -/
theorem clear_deferred_spec
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow)
    (hcnt : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true →
      ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    ∃ t', Tcp.clear_deferred mem s = ok (cleared s t') ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ i row', SlotSome mem (cleared s t') i row' ↔
        ∃ row, SlotSome mem s i row ∧
          row' = walkRow ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row := by
  by_cases hb : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = true
  · obtain ⟨n, hn⟩ := hcnt hb
    obtain ⟨t', hloop, hcnt', hrd'⟩ :=
      clear_deferred_loop_spec mem hRows n.val s.rows n 0#usize (by simp)
    refine ⟨t', ?_, hcnt', ?_⟩
    · simp only [TcpEffect.Tcp.clear_deferred_eq]
      simp only [lift, bind_ok, hb, ↓reduceIte, hn, hloop]
    · intro i row'
      simp only [hb, walkRow, ↓reduceIte]
      constructor
      · rintro ⟨n', hn0, hi, hrow0⟩
        have hn' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' = ok n' := hn0
        have hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' i =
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
    · simp only [TcpEffect.Tcp.clear_deferred_eq]
      simp only [lift, bind_ok, hb, Bool.false_eq_true, ↓reduceIte]
    · intro i row'
      have hb' : ((s.deferred_mask &&& DEFERRED_ROWS) != 0#u8) = false := by
        rwa [Bool.not_eq_true] at hb
      simp only [hb', walkRow, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact ⟨row', h, rfl⟩
      · rintro ⟨r, h, rfl⟩; exact h

end Walk

section Keep

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## `unblocked` keeps `TcpTopRel` -/

theorem zero_and_u8 (x : U8) : (0#u8 &&& x) = 0#u8 :=
  UScalar.eq_of_val_eq (by rw [UScalar.val_and]; exact Nat.zero_and _)

theorem zero_and_ne (x : U8) : ¬ ((0#u8 &&& x) ≠ 0#u8) := fun h => h (zero_and_u8 x)

section Fields

variable {Bf' Rn' : Type} (b : Bool) (r : conn.Conn Bf' Rn')

/-! ### Fields the walk keeps -/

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
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm (walkRow b row) inc ↔
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := by
  obtain ⟨o, c, heq⟩ := walkRow_eq b row
  rw [heq]
  exact rmi_with _ _ l nm row o c inc

theorem active_back {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize}
    {row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ActiveRowInc deviceMtu mem laws (cleared s t') cs l i row' inc) :
    ∃ row, ActiveRowInc deviceMtu mem laws s cs l i row inc ∧ row' = walkRow b row := by
  obtain ⟨hs, hst, hlast, hm⟩ := h
  obtain ⟨row, hrow, rfl⟩ := slot_back (b := b) hiff hs
  rw [walkRow_state] at hst
  rw [walkRow_id] at hlast hm
  exact ⟨row, ⟨hrow, hst, hlast, (rmi_walk (b := b) (laws := laws) row inc).1 hm⟩, rfl⟩

theorem owns_fwd {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    (h : ActiveRowOwns deviceMtu mem laws s l nm inc) :
    ActiveRowOwns deviceMtu mem laws (cleared s t') l nm inc := by
  obtain ⟨i, row, hs, hst, hid, hm⟩ := h
  refine ⟨i, walkRow b row, slot_fwd hiff hs, ?_, ?_, ?_⟩
  · rw [walkRow_state]; exact hst
  · rw [walkRow_id]; exact hid
  · exact (rmi_walk (b := b) (laws := laws) row inc).2 hm

end Rows

/-- `Layer::unblocked`: `clear_deferred` when any deferral is set. -/
theorem unblocked_spec (s : Tcp M Bf Rn Rw Ow) :
    (tcpTakes mem).LayerInst.unblocked s =
      (if s.deferred_mask != 0#u8 then Tcp.clear_deferred mem s else ok s) := rfl

end Keep

end TcpLayerTopTimersDeferred

namespace TcpLayerTopTimersBurstRows

abbrev kaDeadline {B E : Type} (row : conn.Conn B E) : Nat := keepAliveDeadline row

open Classical in
/-- Exact user-timeout deadline computed by `alive.Conn.user_timeout_deadline` (via `rto_ms`). -/
noncomputable def utDeadline {B E : Type} (row : conn.Conn B E) : Nat :=
  if row.settings.user_timeout_ms = seq.FAR then seq.FAR.val
  else match row.incarnation.state with
  | .Closed | .Listen | .TimeWait => seq.FAR.val
  | _ =>
    if row.incarnation.send.window = 0#u64 ∧ row.incarnation.probe_answered = conn.Answered.Yes ∧
        row.incarnation.send.iss.val < row.incarnation.send.una.val then seq.FAR.val
    else if row.incarnation.send.una.val < row.incarnation.send.max.val then
      if TcpEffect.halfOpenPassive row = true then
        if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR.val
        else if TcpEffect.resendLeft row then min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
          else max (min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val)
            (TcpEffect.resendUntil row).val
      else min (row.incarnation.outstanding_since.val + row.settings.user_timeout_ms.val) seq.FAR.val
    else if row.settings.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.incarnation.probes_unanswered.val then
      max (min (row.incarnation.last_heard.val + row.settings.user_timeout_ms.val) seq.FAR.val)
        (min (row.incarnation.keep_alive_from.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val)
    else seq.FAR.val

/-- Idle-timer deadline consistency invariant matching `alive.Conn.arm_idle`. -/
def IdleDeadlineOk {B E : Type} (row : conn.Conn B E) : Prop :=
  row.incarnation.timers.idle.val = min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
  row.incarnation.keep_alive_at.val ≤ kaDeadline row ∧
  row.incarnation.user_timeout_at.val ≤ utDeadline row ∧
  (row.incarnation.state ≠ .TimeWait → row.incarnation.keep_alive_owed = conn.KeepAlive.Owed → row.incarnation.idle = conn.Idle.On)

/-- Replacing the RTO with a larger estimate only postpones these deadlines. -/
theorem idleDeadlines_mono_rto {B E : Type} (row : conn.Conn B E)
    (rtt : fictionet_core.rtt.Tcp) (retransmit : U64)
    (grows : row.incarnation.rtt.rto.val ≤ rtt.rto.val)
    (hwait : row.incarnation.send.max = row.incarnation.send.una ∨
      row.incarnation.timers.retransmit.val ≤ retransmit.val := by left; assumption) :
    let backoff := { row with incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit }
    kaDeadline row ≤ kaDeadline backoff ∧ utDeadline row ≤ utDeadline backoff := by
  dsimp only
  have rto : min row.incarnation.rtt.rto.val seq.FAR.val ≤ min rtt.rto.val seq.FAR.val :=
    min_le_min grows (le_refl _)
  have wait2 : min (row.incarnation.last_keep_alive.val + min row.incarnation.rtt.rto.val seq.FAR.val) seq.FAR.val ≤
      min (row.incarnation.last_keep_alive.val + min rtt.rto.val seq.FAR.val) seq.FAR.val :=
    min_le_min (Nat.add_le_add_left rto _) (le_refl _)
  have probeWait :
      min (row.keep_alive_from.val + max row.settings.keep_alive_intvl_ms.val
        (min row.incarnation.rtt.rto.val seq.FAR.val)) seq.FAR.val ≤
      min (row.keep_alive_from.val + max row.settings.keep_alive_intvl_ms.val
        (min rtt.rto.val seq.FAR.val)) seq.FAR.val :=
    min_le_min (Nat.add_le_add_left (max_le_max (le_refl _) rto) _) (le_refl _)
  constructor
  · unfold kaDeadline keepAliveDeadline
    dsimp only [conn.Conn.state, conn.Conn.keep_alive_ms, conn.Conn.send, conn.Conn.keep_alive_owed,
      conn.Conn.keep_alive_from, conn.Conn.last_heard, conn.Conn.probes_unanswered,
      conn.Conn.last_keep_alive, conn.Conn.rtt]
    split_ifs <;> omega
  · unfold utDeadline
    dsimp only
    have hho_eq : TcpEffect.halfOpenPassive
        ({ row with incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit } : conn.Conn B E) =
        TcpEffect.halfOpenPassive row := rfl
    have hleft_eq : TcpEffect.resendLeft
        ({ row with incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit } : conn.Conn B E) =
        TcpEffect.resendLeft row := rfl
    have until_ := fun later : row.incarnation.timers.retransmit.val ≤ retransmit.val =>
      TcpEffect.resendUntil_mono (a := row)
        (b := { row with incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit }) later rfl
    rw [hho_eq, hleft_eq]
    cases row.incarnation.state <;> dsimp only <;>
      split_ifs <;> rcases hwait with hwait | hwait <;>
      (try (have hmv := congrArg UScalar.val hwait; omega)) <;> (try omega) <;>
      exact max_le_max (le_refl _) (until_ hwait)

end TcpLayerTopTimersBurstRows

namespace TcpLayerTopTimersBurstHost

open TcpLayerTopTimersBurstRows

/-- One-way soundness of the `COLD_TX` summary bit. -/
def ColdTxSound {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  coldTx row = true → (row.cold_mask.val &&& conn.COLD_TX.val) ≠ 0

theorem rto_le_standard_cap (cfg : fictionet_core.rtt.TcpConfig) (value : Nat)
    (standard : cfg =
      { granularity := 1#u64
        initial_rto := 1000#u64
        minimum := 1000#u64
        maximum := some 60000#u64 })
    (bounded : value ≤ 60000) :
    ∀ cap, (RttProofs.config cfg).maximum = some cap → value ≤ cap := by
  intro cap maximum
  rw [standard] at maximum
  change some (60000 : Nat) = some cap at maximum
  rw [← Option.some.inj maximum]
  exact bounded

theorem kaDeadline_eq_keepAliveDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn) :
    kaDeadline row = keepAliveDeadline row := rfl

theorem utDeadline_eq_userTimeoutDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn)
    (hiss_una : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) :
    utDeadline row = userTimeoutDeadline row := by
  unfold utDeadline userTimeoutDeadline
  simp only [conn.Conn.state, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms,
    conn.Conn.send, conn.Conn.probe_answered, conn.Conn.probes_unanswered,
    conn.Conn.outstanding_since, conn.Conn.last_heard, conn.Conn.keep_alive_from, conn.Conn.rtt]
  cases hs : row.incarnation.state with
  | Closed | Listen | TimeWait => simp
  | _ =>
    have hle : row.send.iss.val ≤ row.send.una.val := hiss_una (by simp [HasFourTuple, hs])
    have hiff : (row.send.iss.val < row.send.una.val) ↔ (row.send.una == row.send.iss) = false := by
      simp only [beq_eq_false_iff_ne]
      constructor
      · intro hlt heq; rw [heq] at hlt; exact lt_irrefl _ hlt
      · intro hne
        have hnv : row.send.una.val ≠ row.send.iss.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        omega
    cases row.incarnation.probe_answered <;>
      by_cases hms : row.settings.user_timeout_ms = seq.FAR <;>
      by_cases hwin : row.incarnation.send.window = 0#u64 <;>
      by_cases hlt : row.incarnation.send.iss.val < row.incarnation.send.una.val <;>
      simp [hms, hwin, hlt, hiff.mp, mt hiff.mpr]

/-- The rearm of `backoff_waiting_first` with the keep-alive owed exactly when its deadline, with
nothing owed, is reached: the idle timer stays past a clock it was past. -/
theorem waiting_idle_rearm_owed {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (rtt : fictionet_core.rtt.Tcp) (retransmit now : U64)
    (ko : conn.KeepAlive)
    (sender : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (cached : row.timers.idle.val ≤ min (kaDeadline row) (utDeadline row))
    (grows : row.rtt.rto.val ≤ rtt.rto.val)
    (hwait : row.incarnation.send.max = row.incarnation.send.una ∨
      row.incarnation.timers.retransmit.val ≤ retransmit.val := by left; assumption)
    (hko : ko = conn.KeepAlive.Owed ↔
      (keepAliveDeadline ({ row with
          incarnation.rtt := rtt,
          incarnation.timers.retransmit := retransmit,
          incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) ≤ now.val ∧
        keepAliveDeadline ({ row with
          incarnation.rtt := rtt,
          incarnation.timers.retransmit := retransmit,
          incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) < seq.FAR.val))
    (run : alive.Conn.arm_idle iR iM eR eM
      { row with
        incarnation.rtt := rtt, incarnation.timers.retransmit := retransmit,
        incarnation.keep_alive_owed := ko } = ok after) :
    now.val < seq.FAR.val → now.val < row.timers.idle.val → now.val < after.timers.idle.val := by
  intro nonFar before
  let backed : conn.Conn B E := { row with
    incarnation.rtt := rtt,
    incarnation.timers.retransmit := retransmit, incarnation.keep_alive_owed := ko }
  obtain ⟨ka, ut, idle, _, actual, kaRead, utRead, idleRead, _⟩ :=
    TcpLayerTopTimersTickRow.arm_idle_spec iR iM eR eM backed sender
  have same := ok_inj (run.symm.trans actual)
  have utLater := (idleDeadlines_mono_rto row rtt retransmit grows hwait).2
  change utDeadline row ≤ utDeadline backed at utLater
  rw [← utDeadline_eq_userTimeoutDeadline backed sender] at utRead
  have kaCases : keepAliveDeadline backed = seq.FAR.val ∨
      ¬ (keepAliveDeadline backed ≤ now.val ∧ keepAliveDeadline backed < seq.FAR.val) := by
    cases ko with
    | Owed =>
      left
      unfold keepAliveDeadline
      simp [backed]
    | No =>
      right
      intro h
      have := hko.mpr h
      cases this
  have rowUt : row.timers.idle.val ≤ utDeadline row := le_trans cached (min_le_right _ _)
  rw [same]
  change now.val < idle.val
  rw [idleRead, kaRead, utRead]
  rcases kaCases with h | h <;> omega

/-- The nonclosing idle handler leaves a cached deadline no later than its current clocks. -/
theorem idle_due_cached_deadline {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (now : U64)
    (sender : HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val)
    (before : IdleDeadlineOk row)
    (idleExact : row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = .Off → row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = .On →
        row.keep_alive_at.val = keepAliveDeadline row ∧ row.user_timeout_at.val = userTimeoutDeadline row))
    (run : alive.Conn.idle_due iR iM eR eM row now = ok (false, after)) :
    after.timers.idle.val ≤ min (kaDeadline after) (utDeadline after) := by
  obtain ⟨_, _, exactRun, _, nonclosing⟩ :=
    TcpLayerTopTimersTickRow.idle_due_spec iR iM eR eM row now sender idleExact
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (exactRun.symm.trans run))
  obtain ⟨_, state⟩ := nonclosing rfl
  rcases state with ⟨_, rfl⟩ | ⟨watched, deadlines, shape, rearmed⟩
  · rw [before.1]
    exact min_le_min before.2.1 before.2.2.1
  · subst shape
    let armed : conn.Conn B E :=
      { watched with
        incarnation.timers := { watched.incarnation.timers with idle := deadlines.idle_at, wake := deadlines.wake_at }
        incarnation.keep_alive_at := deadlines.keep_alive_at
        incarnation.user_timeout_at := deadlines.user_timeout_at }
    have stable : watched.incarnation.state = row.incarnation.state ∧
        watched.incarnation.send = row.incarnation.send := by
      rcases rearmed.row_change with rfl | ⟨_, _, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> exact ⟨rfl, rfl⟩
    have hsender : HasFourTuple armed.state → armed.send.iss.val ≤ armed.send.una.val := by
      intro tuple
      change HasFourTuple watched.incarnation.state at tuple
      rw [stable.1] at tuple
      change watched.incarnation.send.iss.val ≤ watched.incarnation.send.una.val
      rw [stable.2]
      exact sender tuple
    change deadlines.idle_at.val ≤ min (kaDeadline armed) (utDeadline armed)
    rw [kaDeadline_eq_keepAliveDeadline, utDeadline_eq_userTimeoutDeadline armed hsender]
    exact le_of_eq (rearmed.idle_val.trans (congrArg₂ min rearmed.keep_alive_val rearmed.user_timeout_val))

end TcpLayerTopTimersBurstHost
