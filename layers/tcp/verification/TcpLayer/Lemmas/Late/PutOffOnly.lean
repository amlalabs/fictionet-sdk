import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.NoHangs.Fixed.Answer
import TcpLayer.Top.Wake.PutOffOnly
import TcpLayer.Effect.Tcp.DeferredChosen
import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.RowKept.Output.ArmDeferredFirst

/-! # `Tcp::deferred_chosen` puts off the segment that was offered -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerNoHangs TcpRowKept TcpTop

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {t : Nat}
  {Q : Bool → fictionet_proto_tcp.segment.Network → U8 → Prop} {s s' : Tcp M Bf Rn Rw Ow}

/-- A row put off leaves the flag of the reset. -/
private theorem owed_after_row (mask : U8) : ((mask ||| DEFERRED_ROWS) &&& DEFERRED_OWED) = mask &&& DEFERRED_OWED := by
  rw [UScalar.eq_equiv_bv_eq, DEFERRED_ROWS_eq, DEFERRED_OWED_eq]
  simp only [UScalar.bv_and, UScalar.bv_or]
  exact (by decide : ∀ bits : BitVec 8, ((bits ||| 1#8) &&& 2#8) = bits &&& 2#8) mask.bv

private theorem armed_path {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {plan : output.Plan} {now : U64}
    (run : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok out) :
    out.incarnation.ends = row.incarnation.ends ∧ out.settings.tos = row.settings.tos ∧
      out.incarnation.state = row.incarnation.state := by
  cases TcpEffect.arm_deferred_first_to_run iR iM eR eM run with
  | unchanged _ => exact ⟨rfl, rfl, rfl⟩
  | armed _ _ set_ok =>
    rw [conn.Conn.set_retransmit_eq] at set_ok
    obtain rfl := Library.ok_inj set_ok
    exact ⟨rfl, rfl, rfl⟩

/-- What TCP offered is put off, at `now` or later. `Q` holds of it, if that can be at `t`. -/
theorem deferred_chosen_put_off (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s) {network tos}
    {now : U64} (offers : Offers mem now network tos s)
    (holds : callTime now ≤ t → ∀ reset, (reset = true → s.prepared = .Reset) → Q reset network tos)
    (run : Tcp.deferred_chosen mem s now = ok s') :
    PutOffOnly mem t Q s' := by
  have time (on : s.deferred_mask ≠ 0#u8) : TcpLayerStepClock.effNow s now = s.deferred_at := by
    have ⟨late, at_⟩ := offers.fresh on
    exact at_ ▸ UScalar.eq_of_val_eq (by rw [TcpLayerStepClock.effNow_val]; omega)
  have still {i row} (now_ : (TcpLayerStepClock.effNow s now).val = t)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
      (marked : Marked row) :
      row.incarnation.state ≠ .Listen ∧ Q false row.incarnation.ends.network (rowTos row) :=
    have on := offers.known read marked
    put.rows ⟨on, time on ▸ now_, now_ ▸ TcpLayerStepClock.clock_le_effNow s now⟩ read marked
  have holds (now_ : (TcpLayerStepClock.effNow s now).val = t) :=
    holds (by rw [TcpLayerStepClock.effNow_val] at now_; omega)
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok, TcpLayerStepClock.stepped_eq] at run
  simp only [Aeneas.Std.uncurry_apply_pair] at run
  have asks := offers.asks
  split at run <;> rename_i prepared <;> rw [prepared] at asks
  · exact asks.elim
  · obtain ⟨far, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, or_, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj or_
      obtain rfl := Library.ok_inj run
      obtain ⟨owed, first, rfl, rfl⟩ := asks
      exact ⟨put.counted, fun now_ _ _ => still now_.2.1, fun _ now_ => ⟨owed, first, holds now_.2.1 _ fun _ => prepared⟩,
        ⟨put.plain.rows, put.plain.owed⟩⟩
    · obtain ⟨⟨_, taken⟩, take, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have stepped : HostKept mem s { s with clock := TcpLayerStepClock.effNow s now } :=
        (HostKept.refl s).of_frame (.refl _)
      exact put.kept ((take_owed_kept stepped take).of_frame (.refl _))
  · next at_ =>
    obtain ⟨row, read, connects, rfl, rfl⟩ := asks
    obtain ⟨⟨slot, back⟩, edit, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, read', edit'⟩ := laws.rows.1 s.rows at_
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (edit'.symm.trans edit)
    obtain rfl := Library.ok_inj (read.symm.trans read')
    obtain ⟨⟨table, built⟩, wrote, run⟩ := Library.bind_ok_inv run
    obtain ⟨armed, arm, wrote⟩ := Library.bind_ok_inv wrote
    obtain ⟨_, wait, wrote⟩ := Library.bind_ok_inv wrote
    obtain rfl := (TcpEffect.start_wait_effect _ _ _ _ _ _).mp wait
    obtain ⟨_, put_, wrote⟩ := Library.bind_ok_inv wrote
    rw [TcpEffect.put_off_eq] at put_
    obtain rfl := Library.ok_inj put_
    obtain ⟨tables, rfl⟩ := Library.ok_pair_inj wrote
    have rows (now_ : (TcpLayerStepClock.effNow s now).val = t) : ∀ {i row'},
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i = ok (some row') →
        Marked row' → row'.incarnation.state ≠ .Listen ∧ Q false row'.incarnation.ends.network (rowTos row') := by
      intro i row' read' marked
      rw [← tables, (laws.rows.2.1 s.rows at_ row _ edit _).2 i] at read'
      split at read'
      · obtain rfl := Option.some.inj (Library.ok_inj read')
        have ⟨ends, tos, state⟩ := armed_path arm
        unfold rowTos at holds ⊢
        exact ⟨state ▸ connects, ends ▸ tos ▸ holds now_ _ nofun⟩
      · exact still now_ read' marked
    have plain (i row') (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i = ok (some row')) :
        PlainRow row' := by
      rw [← tables, (laws.rows.2.1 s.rows at_ row _ edit _).2 i] at read'
      split at read'
      · obtain rfl := Option.some.inj (Library.ok_inj read')
        refine PlainKept.same (b := armed) ?_ ((«fictionet_layer_tcp.output.Conn.arm_deferred_first» arm).plain (put.plain.rows _ _ read))
        rfl
      · exact put.plain.rows _ _ read'
    obtain ⟨_, mask, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj mask
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    have reset (now_ : (TcpLayerStepClock.effNow s now).val = t) : ((s.deferred_mask ||| DEFERRED_ROWS) &&& DEFERRED_OWED) ≠ 0#u8 →
        ∃ owed, FirstOwed mem s owed ∧ Q true owed.ends.network owed.tos := fun on => by
      rw [owed_after_row] at on
      exact put.reset on ⟨mask_of_owed on, time (mask_of_owed on) ▸ now_, now_ ▸ TcpLayerStepClock.clock_le_effNow s now⟩
    split at run <;> (obtain rfl := Library.ok_inj run
                      exact ⟨put.counted.imp fun _ => (tables ▸ count_some laws edit _).trans, fun now_ => rows now_.2.1, fun on now_ => reset now_.2.1 on,
                        ⟨plain, put.plain.owed⟩⟩)

/-- A row that is read is in its place. -/
theorem slot_of_read {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {cs l} (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i row} (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row)) :
    SlotSome mem s i row := by
  obtain ⟨count, counted, -⟩ := rows.count_ok
  refine ⟨count, counted, lt_of_not_ge fun past => ?_, read⟩
  cases Library.ok_inj ((laws.rows.2.2.1 s.rows count i counted past).symm.trans read)

/-- In TCP's own relation a row that is put off is a connection's, and TCP knows that one is. -/
theorem marked_flagged {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {i row}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (marked : Marked row) : s.deferred_mask ≠ 0#u8 := by
  obtain ⟨_, -, rows, -⟩ := rel.witness
  have slot := slot_of_read rows read
  exact fun none_ => rel.host_queue.deferred_rows_sync
    ⟨i, row, slot, fun closed => marked ((rows.slot_wf i row slot).closed closed).2.2, marked⟩ (by rw [none_]; simp)

end TcpLayerLetGo
