import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Late.Rest.Resting
import TcpLayer.Lemmas.Late.Rest.Waits
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Top.Wake.ByClock
import TcpLayer.Top.Wake.TextWaited

/-! # The text of every row has a time it waits from

A SEND of text that no timer runs for sets the mark `text_untimed` of the host, and `held_text_waits` clears it. With the
mark off, the text of every row that rests counts its wait from the host's clock at the latest (`TextTimed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l es : List TcpSettleEv} {h h' : List LayerEvSettle} {nm : Nat}

/-- While the mark is off, text that rests in a row has waited since the host's time at the latest. -/
def TextTimed (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  s.text_untimed = false → ∀ i row, SlotSome mem s i row → TcpLayerLate.TextRests row →
    TcpLayerLate.TextFrom row s.clock.val

/-- It holds when each row whose text rests is `Timed`, or counts from the host's time already. -/
theorem TextTimed.of_rows (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rows : s.text_untimed = false → ∀ i row, SlotSome mem s i row → TextRests row →
      Timed row ∨ TextFrom row s.clock.val) : TextTimed mem s := fun off i row slot rests => by
  refine (rows off i row slot rests).elim (fun timed => ?_) id
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨own, -, whole, -, due⟩ := inv.witness
  obtain ⟨inc, active, four, live, waits⟩ := rests_waits whole.rows slot rests
  have clock := inv.toRel.clock_inv.row_now_le i row slot
  have ⟨unprobed, unowed⟩ := no_probe fun probes : Probes row =>
    rests.window (TcpEffect.probing_iff.mp ((active.matched.window_probe_sync.asks four live).probing probes)).1
  have from_ := ((due.window_waits i row inc active).now live waits).elim id fun ⟨first, far, owes⟩ =>
    timed first unprobed unowed far owes
  exact ⟨((whole.rows.slot_wf i row slot).connected four).una_since.trans clock, from_.later clock⟩

/-- A new host has no connection. -/
theorem TextTimed.start (rel : TcpRel mem laws config key cookieKey deviceMtu s [] h) : TextTimed mem s :=
  .of_rows rel fun _ i row slot rests => by
    obtain ⟨-, _, inv, -⟩ := rel
    obtain ⟨own, -, whole, -⟩ := inv.witness
    obtain ⟨_, active, -⟩ := rests_waits whole.rows slot rests
    exact nomatch active.matched.in_names

/-- Text that waits now has waited since the host's time at the latest. -/
theorem TextSince.of_timed (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) (timed : TextTimed mem s)
    (off : s.text_untimed = false) (waited : WaitedOn config key cookieKey deviceMtu l [] nm) :
    TextSince mem s nm s.clock.val := by
  obtain ⟨i, row, slot, called, rests⟩ := waited.after (es := []) (by rwa [List.append_nil])
  exact ⟨i, row, slot, called, timed off i row slot rests⟩

/-- No call takes the host's time back. -/
theorem clock_grows (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') : s.clock.val ≤ s'.clock.val := by
  rw [← latest_eq_host_clock rel, ← latest_eq_host_clock rel', TcpLayerTopTimersReset.latest_append]
  exact le_max_left _ _

/-- A call that keeps the mark, and starts the timer of a row or keeps the time of its text. -/
theorem TextTimed.of_carried (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') (mark : s'.text_untimed = s.text_untimed)
    (kept : RowsRel mem (fun _ => Carried) s s') : TextTimed mem s' :=
  .of_rows rel' fun off i row slot rests =>
    have ⟨old, prior, carried⟩ := kept.back i row slot
    (carried rests).imp_right fun ⟨before, keeps⟩ =>
      (keeps _ (timed (mark.symm.trans off) i old prior before)).later (clock_grows rel rel')

/-- A call that keeps the mark and the time of each row. -/
theorem TextTimed.of_resting (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h') (mark : s'.text_untimed = s.text_untimed)
    (kept : RowsRel mem (fun _ => Resting) s s') : TextTimed mem s' :=
  timed.of_carried rel rel' mark (kept.mono fun _ _ _ => Resting.carried)

/-- The table of a host in the relation has a count. -/
theorem rows_counted (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨_, -, rows, -⟩ := inv.witness
  exact rows.rows.count_ok.imp fun _ => And.left

end TcpTop
