import TcpLayer.Lemmas.Data.Arrive.Prep.TcpTopRelClockStepCore
import TcpLayer.Lemmas.RowsInvPlus.Prepare.HeldRow
import TcpLayer.Top.Join.RowsKept

/-! # The walk of `Tcp::held_text_waits` keeps the relation

The history reads the walk as the clock's step to the time of the call. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusPrepare
open TcpLayerStepClock (stepped effNow stepped_eq)

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

/-- The relation does not read the mark of text that no poll has seen. -/
private theorem with_text_untimed {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) (untimed : Bool) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with text_untimed := untimed } l h := by
  obtain ⟨cs, reads, ⟨rows, records⟩, notBefore, due⟩ := H.witness
  exact { H with
    clock_inv := { H.clock_inv with }
    host_queue := { H.host_queue with }
    witness := ⟨cs, reads, ⟨{ rows with }, recordsInv_of_rows_eq records rfl⟩, { notBefore with }, { due with }⟩ }

/-- The row the walk leaves is held as before. -/
private theorem heldRow_holder (clock : U64) (row : conn.Conn Bf Rn) : SameHolder row (TcpEffect.heldRow clock row) := by
  obtain ⟨_, _, _, -, shape, -⟩ := TcpEffect.heldRow_shape clock row
  rw [shape]
  exact ⟨⟨rfl, rfl, id, id, fun _ => id, id⟩, .inr rfl⟩

/-- The walk of the rows at the time `now`. -/
theorem held_text_waits_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (untimed : s.text_untimed = true) (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ s', Tcp.held_text_waits mem s now = ok s' ∧ RowsKept mem s s' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ [.clockTick (r.clock l now)]) (h ++ []) ∧
      r.At (r.clock l now) [.clockTick (r.clock l now)] ∧
      OnTime r l [.clockTick (r.clock l now)] (r.clock l now) (r.clock l now) := by
  intro r
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  obtain ⟨count, counted, -⟩ := rows.count_ok
  obtain ⟨ticked, timed, onTime, reads', rows', notBefore', due'⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now [] (by simp [tookBelow]) (by simp [tookAbove]) rfl rfl
      H.toRel reads rows notBefore due
  have start := TcpTopInvPlus.of_step ticked
    ⟨cs, reads', rows', notBefore', due', fun old => recordsInv_of_rows_eq old (by rw [stepped_eq])⟩ records
  rw [stepped_eq] at start
  let at_ (rows : Rw) : Tcp M Bf Rn Rw Ow := { s with clock := effNow s now, rows }
  obtain ⟨last, walk, kept, after⟩ := Loop.LoopFold.exists_of_invariant (n := count) (i := 0#usize)
    (Step := TcpEffect.HeldTextStep mem (effNow s now))
    (Inv := fun _ rows => RowsKept mem s (at_ rows) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu (at_ rows) (l ++ [.clockTick (r.clock l now)]) (h ++ []))
    (Post := fun rows => RowsKept mem s (at_ rows) ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu (at_ rows) (l ++ [.clockTick (r.clock l now)]) (h ++ []))
    ⟨.of_rows rfl, start⟩
    (fun i _ rows inside _ ⟨kept, inv⟩ => by
      obtain ⟨slot, back, _, read⟩ := laws.rows.1 rows i
      refine ⟨back (slot.map (TcpEffect.heldRow (effNow s now))), .read read, kept.trans ?_,
        held_row (s := at_ rows) inv (kept.count.trans counted) inside read⟩
      cases slot with
      | none => exact .of_vacant laws read rfl
      | some row => exact .of_write laws read rfl (heldRow_holder _ row))
    fun _ _ _ inv => inv
  exact ⟨_, (TcpEffect.held_text_waits_effect mem).mpr (.walk untimed counted walk), kept.trans (.of_rows rfl),
    with_text_untimed after false, timed, onTime⟩

end TcpLayerTopJoin
