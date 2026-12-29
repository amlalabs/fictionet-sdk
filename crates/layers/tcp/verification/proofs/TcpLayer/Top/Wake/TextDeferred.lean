import TcpLayer.Lemmas.Timers.DeferRowWindow
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Wake.TextQuiet

/-! # Text that the layer below puts off keeps the time it waits from -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {now : U64} {nm since : Nat}

/-- `deferred`, on a host with no row ahead of its clock. -/
theorem deferred_rows (laws : TcpStorageLaws mem) (behind : ∀ i row, SlotSome mem s i row → row.now.val ≤ s.clock.val)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s') : RowsRel mem (fun _ => Resting) s s' := by
  have rows := RowsRel.of_deferred laws run
  have one {i : Usize} {old row : conn.Conn Bf Rn} (slot : SlotSome mem s i old)
      (shape : row = old ∨ s.prepared = .Row i ∧ ∃ armed,
        output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst old s.built.plan (TcpLayerStepClock.effNow s now) = ok armed ∧
        row = TcpLayerTopTimersChosen.deferRow armed) : Resting old row := by
    rcases shape with rfl | ⟨-, _, arm, rfl⟩
    · exact .refl _
    have clock : old.now.val ≤ (TcpLayerStepClock.effNow s now).val :=
      (behind i old slot).trans (by rw [TcpLayerStepClock.effNow_val]; omega)
    rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨-, rfl⟩ <;>
      exact fun rests => SameSend.resting { kept := fun _ from_ => ⟨from_.una_since,
        TcpLayerTopTimersChosen.deferRow_textWaitsFrom arm clock (fun _ => rests.window) from_.waits⟩ } rests
  exact ⟨fun i row slot => (rows.back i row slot).imp fun _ prior => ⟨prior.1, one prior.1 prior.2⟩,
    fun i old slot => (rows.forth i old slot).imp fun _ next => ⟨next.1, one slot next.2⟩, rows.count⟩

/-- `deferred`, by which the layer below puts the segment off. -/
theorem TextSince.of_deferred (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since :=
  have ⟨_, _, inv, _⟩ := rel
  from_.of_resting rel' waited (deferred_rows laws inv.toRel.clock_inv.row_now_le run)

theorem TextTimed.of_deferred (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (run : (tcpTakes mem).LayerInst.deferred s now = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  have ⟨_, _, inv, _⟩ := rel
  timed.of_resting rel rel' (congrArg Prod.snd (TcpEffect.PathLesson.deferred_keeps_aside mem run))
    (deferred_rows laws inv.toRel.clock_inv.row_now_le run)

/-- `waiting_for_v6` and then `deferred`: the segment waits for a lookup. -/
private theorem waiting_rows (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {marked : Tcp M Bf Rn Rw Ow}
    {token : U128} (waits : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok marked)
    (defers : (tcpTakes mem).LayerInst.deferred marked now = ok s') : RowsRel mem (fun _ => Resting) s s' := by
  obtain ⟨_, _, inv, _⟩ := rel
  have clock : marked.clock = s.clock := by
    rcases TcpEffect.waiting_v6_effect mem waits with rfl | ⟨_, _, _, -, rfl⟩ <;> rfl
  refine ((marked_rows laws waits).mono fun _ _ _ => SameSend.resting).comp
    (deferred_rows laws (fun i row slot => ?_) defers) fun _ _ _ _ => .trans
  obtain ⟨old, prior, same⟩ := (RowsRel.of_marked laws (R := fun old row => row.now = old.now) (fun _ => rfl)
    (fun _ => rfl) waits).back i row slot
  rw [same, clock]
  exact inv.toRel.clock_inv.row_now_le i old prior

theorem TextSince.of_waiting (from_ : TextSince mem s nm since)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {marked : Tcp M Bf Rn Rw Ow} {token : U128}
    (waits : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok marked)
    (defers : (tcpTakes mem).LayerInst.deferred marked now = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (waited : WaitedOn config key cookieKey deviceMtu l es nm) : TextSince mem s' nm since :=
  from_.of_resting rel' waited (waiting_rows rel waits defers)

theorem TextTimed.of_waiting (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {marked : Tcp M Bf Rn Rw Ow} {token : U128}
    (waits : (tcpTakes mem).LayerInst.waiting_for_v6 s token = ok marked)
    (defers : (tcpTakes mem).LayerInst.deferred marked now = ok s')
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : TextTimed mem s' :=
  timed.of_resting rel rel' ((congrArg Prod.snd (TcpEffect.PathLesson.deferred_keeps_aside mem defers)).trans
    (marked_keeps_mark waits)) (waiting_rows rel waits defers)

end TcpTop
