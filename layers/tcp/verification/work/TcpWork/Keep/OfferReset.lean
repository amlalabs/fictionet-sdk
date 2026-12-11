import Library
import FictionetLayerTcpCounted.Tcp_offer_reset
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.OfferReset
import TcpWork.Keep.Rows
import TcpWork.Keep.ShrinkWalk

/-! # The steps of an offer that write no row's plan

`Tcp.step_clock` moves the clock (`TcpLayerStepClock.step_clock_ite`),
`Tcp.queue_owed` and `Tcp.owe_with_ts` the owed ring
(`TcpEffect.queue_owed_effect`, `TcpEffect.owe_with_ts_effect`): each keeps
the table. `Tcp.offer_reset` (`TcpEffect.Tcp.offer_reset_eq`) moves a row's
owed reset onto the owed ring and writes the row back, owing nothing more of
it: the table keeps what a plan reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem keeps_step_clock {self : Tcp M Bf Rn Rw Ow} {now : Std.U64}
    {p : Std.U64 × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.step_clock mem self now = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  rw [TcpLayerStepClock.step_clock_ite] at h
  split at h <;> (obtain rfl := Library.ok_inj h; exact TableKeeps.refl _)

theorem keeps_queue_owed {self : Tcp M Bf Rn Rw Ow} {owed : Owed}
    {p : Bool × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.queue_owed mem self owed = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  cases (TcpEffect.queue_owed_effect mem self owed p).mp h <;> exact TableKeeps.refl _

theorem keeps_owe_with_ts {self out : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}
    {reply : arrive.Reply} {tos : Std.U8} {hop_limit : Option Std.U8} {ts_present : Bool}
    {ts_val ts_ecr : Std.U32}
    (h : _root_.fictionet_layer_tcp.Tcp.owe_with_ts mem self ends reply tos hop_limit ts_present
      ts_val ts_ecr = ok out) :
    TableKeeps mem self.rows out.rows := by
  cases (TcpEffect.owe_with_ts_effect mem self ends reply tos hop_limit ts_present ts_val ts_ecr
    out).mp h with
  | none => exact TableKeeps.refl _
  | advise => exact TableKeeps.refl _
  | reset _ queue => cases queue <;> exact TableKeeps.refl _
  | resetAck _ queue => cases queue <;> exact TableKeeps.refl _

theorem Tcp.step_clock.keep {self : Tcp M Bf Rn Rw Ow} {now : Std.U64}
    {p : Std.U64 × Tcp M Bf Rn Rw Ow} {c : Nat} (h : (Tcp.step_clock mem self now).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows :=
  keeps_step_clock ((Tcp.step_clock.erase mem self now p).mpr ⟨c, h⟩)

theorem Tcp.queue_owed.keep {self : Tcp M Bf Rn Rw Ow} {owed : Owed}
    {p : Bool × Tcp M Bf Rn Rw Ow} {c : Nat} (h : (Tcp.queue_owed mem self owed).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows :=
  keeps_queue_owed ((Tcp.queue_owed.erase mem self owed p).mpr ⟨c, h⟩)

theorem Tcp.owe_with_ts.keep {self : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : Std.U8} {hop_limit : Option Std.U8} {ts_present : Bool} {ts_val ts_ecr : Std.U32}
    {out : Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.owe_with_ts mem self ends reply tos hop_limit ts_present ts_val ts_ecr).run =
      ok (out, c)) :
    TableKeeps mem self.rows out.rows :=
  keeps_owe_with_ts ((Tcp.owe_with_ts.erase mem self ends reply tos hop_limit ts_present ts_val
    ts_ecr out).mpr ⟨c, h⟩)

variable (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)

set_option warningAsError false in -- WIP
include hRows in
theorem keeps_offer_reset {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow}
    (h : _root_.fictionet_layer_tcp.Tcp.offer_reset mem self «at» now = ok p) :
    TableKeeps mem self.rows p.2.rows := by
  sorry /- WIP:
  rw [TcpEffect.Tcp.offer_reset_eq] at h
  shrink_walk h [keeps_step_clock, keeps_owe_with_ts]
  all_goals table_chain hRows
  all_goals keep_unfold
  all_goals omega -/

include hRows in
theorem Tcp.offer_reset.keep {self : Tcp M Bf Rn Rw Ow} {«at» : Std.Usize} {now : Std.U64}
    {p : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (h : (Tcp.offer_reset mem self «at» now).run = ok (p, c)) :
    TableKeeps mem self.rows p.2.rows :=
  keeps_offer_reset hRows ((Tcp.offer_reset.erase mem self «at» now p).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
