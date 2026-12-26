import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Late.Rest.Waits
import TcpLayer.Lemmas.Late.Window.Timed
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Top.Wake.ByClock
import TcpLayer.Top.Wake.TextWaited

/-! # The text of every row has a time it waits from

A SEND of text that no timer runs for sets the mark `text_untimed` of the host, and `held_text_waits` clears it. With the
mark off, the text of every row that rests counts its wait from the host's clock at the latest (`TextTimed`). -/

open Aeneas.Std fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLate

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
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
  have from_ := ((due.window_waits i row inc active).now live waits).elim id fun ⟨first, far, _⟩ => timed first far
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

/-- Text that rests in `row` rested in `old`, and it still waits from the same time. -/
def Resting (old row : conn.Conn Bf Rn) : Prop := TextRests row → TextRests old ∧ TextKept old row

/-- A row whose text rests is `Timed`, or it is `Resting`. -/
def Carried (old row : conn.Conn Bf Rn) : Prop := TextRests row → Timed row ∨ (TextRests old ∧ TextKept old row)

/-- A call after which the mark is off only when it was off, and that keeps the time of each row. -/
theorem TextTimed.of_resting (timed : TextTimed mem s) (clock : s.clock.val ≤ s'.clock.val)
    (mark : s'.text_untimed = false → s.text_untimed = false) (kept : RowsRel mem (fun _ => Resting) s s') :
    TextTimed mem s' := fun off i row slot rests =>
  have ⟨old, prior, resting⟩ := kept.back i row slot
  have ⟨before, keeps⟩ := resting rests
  (keeps _ (timed (mark off) i old prior before)).later clock

/-- Such a call that may also start the timer of a row. -/
theorem TextTimed.of_carried (timed : TextTimed mem s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rel' : TcpRel mem laws config key cookieKey deviceMtu s' (l ++ es) h')
    (mark : s'.text_untimed = false → s.text_untimed = false)
    (kept : s'.text_untimed = false → RowsRel mem (fun _ => Carried) s s') : TextTimed mem s' :=
  .of_rows rel' fun off i row slot rests =>
    have ⟨old, prior, carried⟩ := (kept off).back i row slot
    (carried rests).imp_right fun ⟨before, keeps⟩ =>
      (keeps _ (timed (mark off) i old prior before)).later (clock_grows rel rel')

end TcpTop
