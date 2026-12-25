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
theorem heldRow_holder (clock : U64) (row : conn.Conn Bf Rn) : SameHolder row (TcpEffect.heldRow clock row) := by
  obtain ⟨_, _, _, -, shape, -⟩ := TcpEffect.heldRow_shape clock row
  rw [shape]
  exact ⟨⟨rfl, rfl, id, id, fun _ => id, id⟩, .inr rfl⟩

/-- After the call each place holds the row it held, or that row as one turn of the walk leaves it: `R` says how. -/
theorem held_text_waits_rows (laws : TcpStorageLaws mem) {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    (refl : ∀ i row, R i row row) (trans : ∀ i old mid row, R i old mid → R i mid row → R i old row)
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} (turn : ∀ i row, R i row (TcpEffect.heldRow (effNow s now) row))
    (run : Tcp.held_text_waits mem s now = ok s') : RowsRel mem R s s' := by
  cases (TcpEffect.held_text_waits_effect mem).mp run with
  | timed => exact .of_rows refl rfl
  | walk _ _ walk =>
    suffices ∀ {n at_ : Usize} {rows last : Rw},
        Loop.LoopFold n (TcpEffect.HeldTextStep mem (effNow s now)) at_ rows last →
        RowsRel mem R { s with rows } { s with rows := last } from (this walk).comp (.of_rows refl rfl) trans
    intro n at_ rows last walk
    induction walk with
    | done => exact .of_rows refl rfl
    | step _ one _ _ rest =>
      obtain @⟨slot, back, read⟩ := one
      refine RowsRel.comp ?_ rest trans
      cases slot with
      | none => exact .of_rows refl (laws.rows.2.2.2 _ _ _ read)
      | some row => exact .of_write laws read rfl refl (turn _ row)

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
  let Inv (rows : Rw) : Prop :=
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok count ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with clock := effNow s now, rows }
        (l ++ [.clockTick (r.clock l now)]) (h ++ [])
  obtain ⟨last, walk, -, after⟩ := Loop.LoopFold.exists_of_invariant (n := count) (i := 0#usize)
    (Step := TcpEffect.HeldTextStep mem (effNow s now)) (Inv := fun _ => Inv) (Post := Inv) ⟨counted, start⟩
    (fun i _ rows inside _ ⟨counted, inv⟩ => by
      obtain ⟨slot, back, _, read⟩ := laws.rows.1 rows i
      have after := held_row (s := { s with clock := effNow s now, rows }) inv counted inside read
      refine ⟨_, .read read, ?_, after⟩
      cases slot with
      | none => rwa [Option.map_none, laws.rows.2.2.2 _ _ _ read]
      | some row => exact (laws.rows.2.1 _ _ _ _ read _).1.trans counted)
    fun _ _ _ inv => inv
  have run := (TcpEffect.held_text_waits_effect mem).mpr (.walk untimed counted walk)
  exact ⟨_, run, held_text_waits_rows laws (fun _ => .refl) (fun _ _ _ _ => .trans) (fun _ => heldRow_holder _) run,
    with_text_untimed after false, timed, onTime⟩

end TcpLayerTopJoin
