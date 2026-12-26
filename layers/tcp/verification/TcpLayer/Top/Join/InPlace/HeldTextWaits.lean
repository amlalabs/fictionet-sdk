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
  exact .of_waiter (by keeps_row)

/-- One turn of the walk, at the place `at_`. -/
private theorem held_turn (laws : TcpStorageLaws mem) {clock : U64} {at_ : Usize} {s : Tcp M Bf Rn Rw Ow} {rows : Rw}
    (turn : TcpEffect.HeldTextStep mem clock at_ s.rows rows) :
    RowsRel mem (fun i old row => row = if i = at_ then TcpEffect.heldRow clock old else old) s { s with rows } := by
  obtain @⟨slot, back, read⟩ := turn
  cases slot with
  | none =>
    have same : back none = s.rows := laws.rows.2.2.2 _ _ _ read
    obtain ⟨_, _, seen, edit⟩ := laws.rows.1 s.rows at_
    obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans read))
    have slots i row : SlotSome mem { s with rows := back none } i row ↔ SlotSome mem s i row := by
      simp only [SlotSome, same]
    have other {i row} (slot : SlotSome mem s i row) : row = if i = at_ then TcpEffect.heldRow clock row else row := by
      refine (ite_eq_right ?_).symm
      rintro rfl
      obtain ⟨_, _, _, found⟩ := slot
      exact nomatch Library.ok_inj (found.symm.trans seen)
    exact ⟨fun i row slot => ⟨row, (slots i row).mp slot, other ((slots i row).mp slot)⟩,
      fun i row slot => ⟨row, (slots i row).mpr slot, other slot⟩, congrArg _ same⟩
  | some row =>
    obtain ⟨elsewhere, fromAt, toAt⟩ :=
      slot_write laws (after := { s with rows := back (some (TcpEffect.heldRow clock row)) }) read rfl
    refine ⟨fun i found slot => ?_, fun i found slot => ?_, (laws.rows.2.1 _ _ _ _ read _).1⟩ <;> by_cases here : i = at_
    · subst here
      obtain ⟨rfl, prior⟩ := fromAt found slot
      exact ⟨row, prior, (ite_eq_left rfl).symm⟩
    · exact ⟨found, (elsewhere i found here).mp slot, (ite_eq_right here).symm⟩
    · subst here
      obtain ⟨rfl, next⟩ := toAt found slot
      exact ⟨_, next, (ite_eq_left rfl).symm⟩
    · exact ⟨found, (elsewhere i found here).mpr slot, (ite_eq_right here).symm⟩

/-- The walk leaves each row as one turn does. -/
theorem held_text_waits_walked (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (untimed : s.text_untimed = true) (run : Tcp.held_text_waits mem s now = ok s') :
    RowsRel mem (fun _ old row => row = TcpEffect.heldRow (effNow s now) old) s s' := by
  cases (TcpEffect.held_text_waits_effect mem).mp run with
  | timed timed => exact nomatch untimed.symm.trans timed
  | @walk _ count counted _ walk =>
    suffices ∀ {at_ : Usize} {rows last : Rw},
        Loop.LoopFold count (TcpEffect.HeldTextStep mem (effNow s now)) at_ rows last →
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok count →
        RowsRel mem (fun i old row => row = if at_.val ≤ i.val then TcpEffect.heldRow (effNow s now) old else old)
          { s with rows } { s with rows := last } from
      (this walk counted).comp (.of_rows (R := fun _ => Eq) (fun _ _ => rfl) rfl) fun _ _ _ _ first second => by
        subst second; simpa using first
    intro at_ rows last walk counted
    induction walk with
    | @done at_ rows past =>
      have over {i row} (slot : SlotSome mem { s with rows } i row) :
          row = if at_.val ≤ i.val then TcpEffect.heldRow (effNow s now) row else row := by
        obtain ⟨_, seen, inside, _⟩ := slot
        obtain rfl := Library.ok_inj (seen.symm.trans counted)
        exact (ite_eq_right fun late => past (late.trans_lt inside)).symm
      exact ⟨fun _ row slot => ⟨row, slot, over slot⟩, fun _ row slot => ⟨row, slot, over slot⟩, rfl⟩
    | @step at_ next _ _ _ _ turn inc _ ih =>
      have first := held_turn (s := { s with rows := _ }) laws turn
      have after : next.val = at_.val + 1 := by
        have := TcpLayerScoreboard.add_ok _ _ _ inc
        simpa using this
      refine first.comp (ih (first.count.trans counted)) fun i old mid row one rest => ?_
      rw [rest, one, after]
      by_cases here : i = at_
      · subst here; simp
      · have : i.val ≠ at_.val := fun same => here (UScalar.eq_of_val_eq same)
        rw [ite_eq_right here]
        exact if_congr (by omega) rfl rfl

/-- After the call each place holds the row it held, or that row as one turn of the walk leaves it: `R` says how. -/
theorem held_text_waits_rows (laws : TcpStorageLaws mem) {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    (refl : ∀ i row, R i row row) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    (turn : ∀ i row, R i row (TcpEffect.heldRow (effNow s now) row))
    (run : Tcp.held_text_waits mem s now = ok s') : RowsRel mem R s s' := by
  cases untimed : s.text_untimed with
  | false =>
    obtain rfl := Library.ok_inj (((TcpEffect.held_text_waits_effect mem).mpr (.timed untimed)).symm.trans run)
    exact .of_rows refl rfl
  | true => exact (held_text_waits_walked laws untimed run).mono fun i old _ same => same ▸ turn i old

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
  exact ⟨_, run, held_text_waits_rows laws (fun _ => .refl) (fun _ => heldRow_holder _) run,
    with_text_untimed after false, timed, onTime⟩

end TcpLayerTopJoin
