import TcpLayer.Inv.FreeToAnswer
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Cookie.SlotCongr
import TcpLayer.Top.Join.RowsKeptHost

/-! # The clock and a due tick leave a host free to answer -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopJoin (RowsKept RowsRel)
open TcpLayerTopCloseArriveUntaken (SameRows)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s t : Tcp M Bf Rn Rw Ow} {now : U64} {b : Bl}

theorem OrphansShut.of_kept {opens : conn.Ends → Prop} (shut : OrphansShut mem s) (kept : RowsKept mem s t opens) :
    OrphansShut mem t :=
  fun i row slot released =>
    have ⟨old, before, same⟩ := kept.back i row slot
    same.shut (shut i old before (same.orphaned.symm.trans released))

theorem FreeToTick.of_same_rows (free : FreeToTick mem s now b) (same : SameRows mem t.rows s.rows)
    (cookies : t.cookies = s.cookies := by rfl) (sent : t.cookieSentAt = s.cookieSentAt := by rfl) :
    FreeToTick mem t now b := by
  have back {i row} : SlotSome mem t i row → SlotSome mem s i row := fun ⟨count, counted, inside, read⟩ =>
    ⟨count, same.1.symm.trans counted, inside, (same.2 i).symm.trans read⟩
  refine ⟨⟨fun i row slot => free.shut i row (back slot), fun ends asks i row slot => free.gone ends asks i row (back slot)⟩,
    fun ends opens i row next slot => free.ticked ends (opens.imp_right fun confirms => ?_) i row next (back slot)⟩
  match b, confirms with
  | .Upward (.Transport ..), ⟨bytes, decoded, seg, i, token, data, decode, read, named, find, confirmed⟩ =>
    exact ⟨bytes, decoded, seg, i, token, data, decode, read, named,
      TcpLayerFindFor.find_for_congr_rows same.1.symm (fun j => (same.2 j).symm) find,
      TcpLayerCookieCongr.cookie_of_congr cookies.symm sent.symm confirmed⟩

/-- `tick_row_for_take` ticks one row and leaves the others. -/
private theorem ticked_rows (laws : TcpStorageLaws mem) {i : Usize} {closed : Bool}
    (tick : Tcp.tick_row_for_take mem s i now = ok (closed, t)) :
    RowsRel mem (fun _ old row => old = row ∨ TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst old now row) s t := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s i now closed t).mp tick with
  | vacant slot => exact .of_rows (fun _ _ => .inl rfl) (laws.rows.2.2.2 _ _ _ slot)
  | live slot run => exact .of_write laws slot rfl (fun _ _ => .inl rfl) (.inr run)

/-- The timers of a row leave the cookies. -/
theorem cookie_of_ticked {i : Usize} {closed : Bool} {ends : conn.Ends} {seg : arrive.Seg}
    (tick : Tcp.tick_row_for_take mem s i now = ok (closed, t)) :
    cookie.Tcp.cookie_of mem t ends seg now = cookie.Tcp.cookie_of mem s ends seg now := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s i now closed t).mp tick with
  | vacant => rfl
  | live => rfl

/-- After a tick no row owes a reset for the pair that a segment opens. -/
theorem FreeToTick.gone_after (free : FreeToTick mem s now b) (laws : TcpStorageLaws mem) {i : Usize} {closed : Bool}
    (tick : Tcp.tick_row_for_take mem s i now = ok (closed, t)) {ends : conn.Ends}
    (opens : AsksFor b ends ∨ ConfirmsFor mem s now b ends) {j : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem t j row) :
    TcpEffect.resetEnds row.reset ≠ some ends :=
  have ⟨_, before, same⟩ := (ticked_rows laws tick).back j row slot
  free.ticked ends opens j _ _ before (same.imp_left Eq.symm)

theorem FreeToTick.after_tick (free : FreeToTick mem s now b) (laws : TcpStorageLaws mem) {i : Usize}
    {closed : Bool} (tick : Tcp.tick_row_for_take mem s i now = ok (closed, t)) : FreeToAnswer mem t b :=
  ⟨free.shut.of_kept ((RowsKept.refl s (opens := fun _ => False)).of_tick_row laws tick), fun _ asks _ _ =>
    free.gone_after laws tick (.inl asks)⟩

/-- `after_tick` of a host that stepped its clock first. -/
theorem FreeToTick.after_step (free : FreeToTick mem s now b) (laws : TcpStorageLaws mem) {asked : U64}
    {i : Usize} {closed : Bool}
    (tick : Tcp.tick_row_for_take mem (TcpLayerStepClock.stepped s asked) i now = ok (closed, t)) : FreeToAnswer mem t b :=
  (free.of_same_rows (by rw [TcpLayerStepClock.stepped_eq]; exact ⟨rfl, fun _ => rfl⟩)
    (by rw [TcpLayerStepClock.stepped_eq]) (by rw [TcpLayerStepClock.stepped_eq])).after_tick laws tick

end TcpLayerTopInv
