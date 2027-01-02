import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Lemmas.Queue.ChooseFirst
import TcpLayer.Lemmas.Queue.WaitsAfterWalk
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts

/-! # The oldest reply goes now, or after one segment of a connection

What `choose_len` chooses while a reply is owed and nothing is put off, and what the host owes after
the connection's segment that went first. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerQueue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s chosen : Tcp M Bf Rn Rw Ow} {o : Owed} {now : U64}

/-- What the choice leaves: every reply in its place, nothing put off, and the clock not behind the
call. -/
structure StillOwes (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s t : Tcp M Bf Rn Rw Ow) (now : U64) : Prop where
  places : PlacesKept lw s t
  free : t.deferred_mask = 0#u8
  clock : (effNow s now).val ≤ t.clock.val

/-- The row that the walk answers is there. -/
private theorem chosen_row_there
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {eff : U64} {reply : Bool} {at_ len : Usize}
    (walk : Tcp.choose_rows_cold mem s eff reply = ok (some (at_, len), chosen)) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row chosen.rows at_ = ok (some row) := by
  obtain ⟨count, counted, -⟩ := Library.bind_ok_inv walk
  obtain ⟨first, -, walk⟩ := TcpLayerColdWalk.of_run counted walk
  obtain ⟨-, answered⟩ := TcpLayerColdWalk.keeps mem (fun _ => True) eff reply count
    (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial) count.val s chosen first 0#usize _ (by simp) trivial walk
  obtain ⟨is, _, _, -, -, offered, -⟩ := answered _ _ rfl
  obtain no | ⟨same, there⟩ := (TcpLayerTopTimersProgress.offer_some_facts mem rows _ _ _ _ _ offered).2.2
  · cases is.symm.trans no
  · cases is.symm.trans same; exact there

/-- It chooses the oldest reply or a row that is there, and the replies stay owed. -/
theorem choose_len_owed
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (ring : OwedRing lw s) (some_ : 0 < s.owed_len.val) (free : s.deferred_mask = 0#u8)
    (read : owedAt lw s 0 = some o) {answer : Option Usize}
    (run : Tcp.choose_len mem s now = ok (answer, chosen)) :
    StillOwes lw s chosen now ∧
      ((answer = some (TcpEffect.wireLen o) ∧ chosen.prepared = .Reset ∧ ChosenReply lw chosen o) ∨
        ∃ at_ len row, answer = some len ∧ chosen.prepared = .Row at_ ∧
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row chosen.rows at_ = ok (some row)) := by
  rw [choose_len_none_put_off some_ free] at run
  have asks {t t' : Tcp M Bf Rn Rw Ow} {a} (asked : TcpEffect.NextOwedRun mem t a t')
      (kept : StillOwes lw s t now) : StillOwes lw s t' now ∧
        a = some (TcpEffect.wireLen o) ∧ t'.prepared = .Reset ∧ ChosenReply lw t' o := by
    have first {t : Tcp M Bf Rn Rw Ow} (free : t.deferred_mask = 0#u8) : TcpEffect.chosenOwed t = 0#usize :=
      TcpEffect.chosenOwed_first (by rw [free]; simp)
    have free := kept.free
    cases asked with
    | wait _ all =>
      simp only [first, free] at all
      exact absurd (some_.trans_le kept.places.len) all
    | chosen below passed alone at_ =>
      obtain ⟨reply, chosen, same⟩ := TcpEffect.NextOwedRun.reply kept.places.ring (.chosen below passed alone at_)
      have oldest := chosen.read
      simp only [first, free] at oldest
      obtain rfl := Option.some.inj (oldest.symm.trans ((kept.places.places 0 some_).trans read))
      exact ⟨⟨⟨⟨kept.places.ring.start_lt, kept.places.ring.len_le⟩, kept.places.len, kept.places.places⟩,
        kept.free, kept.clock⟩, congrArg some same, rfl, chosen⟩
  have walks {t t' : Tcp M Bf Rn Rw Ow} {row reply} (kept : StillOwes lw s t now)
      (walk : Tcp.choose_rows_cold mem t (effNow s now) reply = ok (row, t')) : StillOwes lw s t' now :=
    have frame := TcpLayerColdWalk.frame_of_run walk
    ⟨choose_rows_cold_keeps placesKept_owed_only _ _ _ _ _ kept.places walk, frame.mask.trans kept.free,
      kept.clock.trans frame.clock_ge⟩
  have start : StillOwes lw s { s with clock := effNow s now } now :=
    ⟨⟨⟨ring.start_lt, ring.len_le⟩, le_rfl, fun _ _ => rfl⟩, free, le_rfl⟩
  cases TcpEffect.Tcp.chooseOwing_run run with
  | reply asked => exact (asks asked start).imp_right .inl
  | after asked walk again => exact (asks again (walks (asks asked start).1 walk)).imp_right .inl
  | row asked walk =>
    have kept := walks (asks asked start).1 walk
    exact ⟨⟨⟨⟨kept.places.ring.start_lt, kept.places.ring.len_le⟩, kept.places.len, kept.places.places⟩,
      kept.free, kept.clock⟩, .inr ⟨_, _, _, rfl, rfl, (chosen_row_there rows walk).choose_spec⟩⟩

/-- After a row's segment it is the replies' turn, and each stays owed. -/
theorem emit_row {at_ : Usize} {out out' : Slice U8} {s' : Tcp M Bf Rn Rw Ow}
    (row : s.prepared = .Row at_)
    (run : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out = ok (s', out')) :
    s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.reply_last = false := by
  obtain ⟨_, run, grown⟩ := TcpEffect.Tcp.layer_emit_ok.mp run
  rw [TcpEffect.Tcp.grow_sent_rest mem grown]
  rw [TcpEffect.Tcp.write_chosen_eq, TcpLayerStepClock.step_clock_eq, bind_ok] at run
  simp only [uncurry_apply_pair, TcpLayerStepClock.stepped_eq, row] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run <;> obtain ⟨rfl, -⟩ := Library.ok_pair_inj run <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end TcpLayerQueue
