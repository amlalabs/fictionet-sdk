import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Effect.Tcp.Tick

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickNow
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickHost

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

include laws in
/-- The row read at `at_` is the one `row_mut` hands out. -/
theorem slot_of_mut {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row r : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hslot : SlotSome mem s at_ r) : r = row := by
  obtain ⟨o, back', hrd, hm⟩ := laws.rows.1 s.rows at_
  rw [hmut] at hm
  obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hm)
  obtain ⟨_, _, _, hr⟩ := hslot
  rw [hrd] at hr
  exact (Option.some.inj (ok_inj hr)).symm

/-- An all-quiet suffix terminates without changing any row observation or
any host field other than the representation of row storage. -/
theorem tick_loop_quiet
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ : Usize)
    (quiet : ∀ i row, at_.val ≤ i.val → i.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      ¬ TcpLayerTopTimersTickEarly.TickDue row now) :
    ∃ rows, TcpLayerTopTimersTickHost.tickLoopOn mem s now count at_ = ok { s with rows := rows } ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i := by
  generalize remaining : count.val - at_.val = n
  induction n using Nat.strong_induction_on generalizing s at_ with
  | h n ih =>
    by_cases inside : at_ < count
    · have room : at_.val + (1#usize).val ≤ Usize.max := by scalar_tac
      obtain ⟨next, advance, nextVal⟩ := TcpLayerScoreboard.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) room)
      have nextEq : next.val = at_.val + 1 := by simpa using nextVal
      obtain ⟨o, back, read, readMut⟩ := laws.rows.1 s.rows at_
      let middle : Tcp M Bf Rn Rw Ow := { s with rows := back o }
      have step : TcpLayerTopTimersTickHost.tickLoopOn mem s now count at_ = TcpLayerTopTimersTickHost.tickLoopOn mem middle now count next := by
        exact tick_loop_skip_spec mem s now count at_ next o back inside readMut advance (by
          intro row eq
          exact quiet at_ row (le_refl _) inside (eq ▸ read))
      have frame :
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count middle.rows =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
          ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row middle.rows i =
            mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i := by
        cases o with
        | none =>
          have same := laws.rows.2.2.2 s.rows at_ back readMut
          exact ⟨by simp only [middle, same], by intro i; simp only [middle, same]⟩
        | some row =>
          obtain ⟨cnt, reads⟩ := laws.rows.2.1 s.rows at_ row back readMut row
          refine ⟨cnt, ?_⟩
          intro i
          change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) i = _
          rw [reads]
          split
          · rename_i same; subst i; exact read.symm
          · rfl
      have less : count.val - next.val < n := by
        have : at_.val < count.val := inside
        omega
      have quietNext : ∀ i row, next.val ≤ i.val → i.val < count.val →
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row middle.rows i = ok (some row) →
          ¬ TcpLayerTopTimersTickEarly.TickDue row now := by
        intro i row lo hi observed
        exact quiet i row (by omega) hi ((frame.2 i).symm.trans observed)
      obtain ⟨rows, run, cnt, reads⟩ := ih _ less middle next quietNext rfl
      refine ⟨rows, ?_, cnt.trans frame.1, fun i => (reads i).trans (frame.2 i)⟩
      exact step.trans run
    · exact ⟨s.rows, tick_loop_done mem s now count at_ inside, rfl, fun _ => rfl⟩

/-- The actual public tick inherits the quiet-loop result at its effective
host clock, retaining the exact state returned by the clock step. -/
theorem tick_quiet
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (now effective : U64)
    (clocked : Tcp M Bf Rn Rw Ow) (count : Usize)
    (clock : Tcp.step_clock mem s now = ok (effective, clocked))
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok count)
    (quiet : ∀ i row, i.val < count.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row clocked.rows i = ok (some row) →
      ¬ TcpLayerTopTimersTickEarly.TickDue row effective) :
    ∃ rows, Tcp.tick mem s now = ok { clocked with rows := rows } ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows = ok count ∧
      ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row clocked.rows i := by
  obtain ⟨rows, run, sameCount, sameRows⟩ := tick_loop_quiet laws clocked effective count 0#usize
    (by intro i row _ hi read; exact quiet i row hi read)
  refine ⟨rows, ?_, sameCount.trans counted, sameRows⟩
  rw [TcpEffect.Tcp.tick_eq, clock, bind_ok]
  simp only [uncurry_apply_pair, counted, bind_ok]
  simpa only [TcpLayerTopTimersTickHost.tickLoopOn] using run

#print axioms tick_quiet

#print axioms tick_loop_quiet

end
end TcpLayerTopTimersTickHost
