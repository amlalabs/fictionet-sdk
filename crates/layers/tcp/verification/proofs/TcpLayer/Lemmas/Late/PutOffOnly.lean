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
  {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop} {s s' : Tcp M Bf Rn Rw Ow}

/-- A reset that is put off is owed, and `Q` holds of it, when all that is put off was put off at `t`. -/
theorem _root_.TcpTop.PutOffOnly.of_reset (all : PutOffOnly mem t Q s) (then_ : s.deferred_mask ≠ 0#u8 → PutOffAt t s) {owed : Owed}
    (put : PutOffReset mem s owed) : 0 < s.owed_len.val ∧ Q (some owed) owed.ends.network owed.tos := by
  obtain ⟨_, below, _⟩ := id put
  have mask := TcpEffect.owed_bit_of_chosen (Nat.zero_lt_of_lt below)
  obtain ⟨queue, holds⟩ := all.reset mask (then_ fun none_ => mask (by rw [none_, DEFERRED_OWED_eq]; decide))
  exact ⟨(Nat.zero_lt_of_lt below).trans_le queue.chosen, holds owed put⟩

private theorem armed_path {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {plan : output.Plan} {now : U64}
    (run : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok out) :
    out.incarnation.ends = row.incarnation.ends ∧ out.settings.tos = row.settings.tos ∧
      out.incarnation.state = row.incarnation.state := by
  rw [TcpEffect.arm_deferred_first_eq] at run
  obtain rfl := Library.ok_inj run
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- The chosen reset is put off, with those before it. -/
private theorem _root_.TcpTop.ResetsPutOff.of_next {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst} (ring : OwedRing lw s) {owed : Owed} (chosen : ChosenReply lw s owed)
    (next : (TcpEffect.chosenOwed s').val = (TcpEffect.chosenOwed s).val + 1) (queue : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len)
    (before : s.deferred_mask &&& DEFERRED_OWED ≠ 0#u8 → ResetsPutOff mem Q s)
    (holds : Q (some (TcpEffect.unmarked owed)) owed.ends.network owed.tos) : ResetsPutOff mem Q s' := by
  have places (nth other) : OwedNth mem s' nth other ↔ OwedNth mem s nth other := by unfold OwedNth; rw [queue, start]
  refine ⟨.of_ring (lw := lw) ⟨by rw [queue, start]; exact ring.start_lt, by rw [queue, len]; exact ring.len_le⟩
    (by rw [next, len]; exact chosen.below), fun other ⟨nth, lt, here, alone⟩ => ?_⟩
  simp only [places] at here alone
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (lt.trans_eq next)) with rfl | lt
  · obtain rfl := Option.some.inj ((congrArg (Option.map _) chosen.read).symm.trans ((owedNth_iff lw).mp here))
    exact holds
  · exact (before (TcpEffect.owed_bit_of_chosen (Nat.zero_lt_of_lt lt))).2 other ⟨nth, lt, here, alone⟩

/-- What TCP offered is put off, at `now` or later. `Q` holds of it, if that can be at `t`. -/
theorem deferred_chosen_put_off (laws : TcpStorageLaws mem) (put : PutOffOnly mem t Q s) {who network tos}
    {now : U64} (offers : Offers mem now who network tos s)
    (holds : callTime now ≤ t → Q who network tos)
    (run : Tcp.deferred_chosen mem s now = ok s') :
    PutOffOnly mem t Q s' := by
  have time (on : s.deferred_mask ≠ 0#u8) : TcpLayerStepClock.effNow s now = s.deferred_at := by
    have ⟨late, at_⟩ := offers.fresh on
    exact at_ ▸ UScalar.eq_of_val_eq (by rw [TcpLayerStepClock.effNow_val]; omega)
  have still {i row} (now_ : (TcpLayerStepClock.effNow s now).val = t)
      (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
      (marked : Marked row) :
      row.incarnation.state ≠ .Listen ∧ Q none row.incarnation.ends.network (rowTos row) :=
    have on := offers.known read marked
    put.rows ⟨on, time on ▸ now_, now_ ▸ TcpLayerStepClock.clock_le_effNow s now⟩ read marked
  have reset (now_ : (TcpLayerStepClock.effNow s now).val = t) (on : s.deferred_mask &&& DEFERRED_OWED ≠ 0#u8) :
      ResetsPutOff mem Q s :=
    put.reset on ⟨mask_of_owed on, time (mask_of_owed on) ▸ now_, now_ ▸ TcpLayerStepClock.clock_le_effNow s now⟩
  have holds (now_ : (TcpLayerStepClock.effNow s now).val = t) :=
    holds (by rw [TcpLayerStepClock.effNow_val] at now_; omega)
  rw [TcpEffect.Tcp.deferred_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok, TcpLayerStepClock.stepped_eq] at run
  simp only [Aeneas.Std.uncurry_apply_pair] at run
  have asks := offers.asks
  split at run <;> rename_i prepared <;> rw [prepared] at asks
  · exact asks.elim
  · obtain ⟨far, -, run⟩ := Library.bind_ok_inv run
    split at run
    · rw [TcpEffect.Tcp.chosen_owed_eq] at run
      simp only [lift, bind_ok] at run
      obtain rfl := Library.ok_inj run
      obtain ⟨owed, chosen, rfl, rfl, rfl⟩ := asks
      refine ⟨put.counted, fun now_ _ _ => still now_.2.1, fun _ now_ => ?_, ⟨put.plain.rows, put.plain.owed⟩⟩
      obtain ⟨lw, ring, _, reply, rfl⟩ := chosen
      have below := reply.below
      refine ResetsPutOff.of_next (s := s) ring reply (TcpEffect.chosenOwed_deferred rfl rfl (by scalar_tac)) rfl rfl rfl
        (reset now_.2.1) (holds now_.2.1)
    · obtain ⟨⟨_, taken⟩, take, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      have stepped : PutOffOnly mem t Q { s with clock := TcpLayerStepClock.effNow s now } :=
        put.kept ((HostKept.refl s).of_frame (.refl _))
      exact (stepped.taken offers prepared take).kept ((HostKept.refl _).of_frame (.refl _))
  · next at_ =>
    obtain ⟨row, read, connects, rfl, rfl, rfl⟩ := asks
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
        Marked row' → row'.incarnation.state ≠ .Listen ∧ Q none row'.incarnation.ends.network (rowTos row') := by
      intro i row' read' marked
      rw [← tables, (laws.rows.2.1 s.rows at_ row _ edit _).2 i] at read'
      split at read'
      · obtain rfl := Option.some.inj (Library.ok_inj read')
        have ⟨ends, tos, state⟩ := armed_path arm
        unfold rowTos at holds ⊢
        exact ⟨fun listens => (listens ▸ state ▸ connects : HasFourTuple .Listen), ends ▸ tos ▸ holds now_⟩
      · exact still now_ read' marked
    have plain (i row') (read' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row table i = ok (some row')) :
        PlainRow row' := by
      rw [← tables, (laws.rows.2.1 s.rows at_ row _ edit _).2 i] at read'
      split at read'
      · obtain rfl := Option.some.inj (Library.ok_inj read')
        refine PlainKept.same (b := armed) ?_
          ((«fictionet_layer_tcp.output.Conn.arm_deferred_first» (seat := default) arm).plain (put.plain.rows _ _ read))
        rfl
      · exact put.plain.rows _ _ read'
    obtain ⟨_, mask, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj mask
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run <;> (obtain rfl := Library.ok_inj run
                      exact ⟨put.counted.imp fun _ => (tables ▸ count_some laws edit _).trans,
                        fun now_ => rows now_.2.1,
                        fun on now_ => (reset now_.2.1 (TcpEffect.owed_bit_rows _ ▸ on)).kept
                          (.of_same (mask := TcpEffect.owed_bit_rows _)),
                        ⟨plain, put.plain.owed⟩⟩)

/-- A row that is read is in its place. -/
theorem slot_of_read {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {cs l} (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i row} (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row)) :
    SlotSome mem s i row := by
  obtain ⟨count, counted, -⟩ := rows.count_ok
  refine ⟨count, counted, lt_of_not_ge fun past => ?_, read⟩
  cases Library.ok_inj ((laws.rows.2.2.1 s.rows count i counted past).symm.trans read)

/-- In TCP's own relation a row that is put off is a connection's, and TCP knows that one is. -/
theorem marked_flagged {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {l h}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {i row}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row))
    (marked : Marked row) : s.deferred_mask ≠ 0#u8 := by
  obtain ⟨_, -, rows, -⟩ := rel.witness
  have slot := slot_of_read rows read
  exact fun none_ => rel.host_queue.deferred_rows_sync
    ⟨i, row, slot, fun closed => marked ((rows.slot_wf i row slot).closed closed).2.2, marked⟩ (by rw [none_]; simp)

end TcpLayerLetGo
