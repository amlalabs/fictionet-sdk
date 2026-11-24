import TcpLayerTopTimersWake

/-! # Phase 4: what `deferred` does to the chosen segment, and the wake

* `deferred_chosen_reset`: `Tcp::deferred_chosen` after a reset was chosen
  marks the owed resets deferred at `now`.
* `deferred_chosen_row`: after a row's segment was chosen, the row is marked
  `COLD_DEFERRED` and owes nothing until cleared, the host marks rows
  deferred at `now`, and the walk starts after the row next time.
* `earliest_spec`: `Tcp::earliest` with nothing deferred and no reset owed
  is the walk over all rows from `FAR`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersChosen

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A row as `deferred_chosen` leaves it: marked deferred, owing nothing. -/
def deferRow (c : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  { c with owes := false, cold_mask := c.cold_mask ||| conn.COLD_DEFERRED }

/-- The host after `step_clock` at `now`. -/
def stepped (s : Tcp M Bf Rn Rw Ow) (now : U64) : Tcp M Bf Rn Rw Ow :=
  if now > s.clock then { s with clock := now } else s

/-- The clock `step_clock` answers at `now`. -/
def effNow (s : Tcp M Bf Rn Rw Ow) (now : U64) : U64 :=
  if now > s.clock then now else s.clock

theorem step_clock_eq (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    Tcp.step_clock mem s now = ok (effNow s now, stepped s now) := by
  unfold Tcp.step_clock effNow stepped
  split <;> rfl

theorem effNow_val (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (effNow s now).val = max now.val s.clock.val := by
  unfold effNow
  split
  · rename_i h; have : s.clock.val < now.val := h; omega
  · rename_i h; have : ¬ s.clock.val < now.val := h; omega

theorem stepped_clock (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    (stepped s now).clock = effNow s now := by
  unfold stepped effNow; split <;> rfl

theorem deferred_chosen_reset (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (hp : s.prepared = Prepared.Reset) :
    Tcp.deferred_chosen mem s now =
      ok { (stepped s now) with
             prepared := Prepared.Nothing,
             deferred_mask := s.deferred_mask ||| DEFERRED_OWED,
             deferred_at := effNow s now } := by
  unfold Tcp.deferred_chosen
  rw [step_clock_eq]
  have hp' : (stepped s now).prepared = Prepared.Reset := by
    unfold stepped; split <;> exact hp
  have hm : (stepped s now).deferred_mask = s.deferred_mask := by
    unfold stepped; split <;> rfl
  simp [hp', hm, lift]

theorem deferred_chosen_row
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) (at_ : Usize) (c : conn.Conn Bf Rn) (n : Usize)
    (hp : s.prepared = Prepared.Row at_)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hlt : at_.val < n.val)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some c)) :
    ∃ t' turn', Tcp.deferred_chosen mem s now =
        ok { (stepped s now) with
               rows := t', turn := turn', prepared := Prepared.Nothing,
               deferred_mask := s.deferred_mask ||| DEFERRED_ROWS,
               deferred_at := effNow s now } ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count t' = ok n ∧
      turn'.val < n.val ∧
      ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
        if j = at_ then ok (some (deferRow c))
        else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  have hrs : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
  have hp' : (stepped s now).prepared = Prepared.Row at_ := by
    unfold stepped; split <;> exact hp
  have hm : (stepped s now).deferred_mask = s.deferred_mask := by
    unfold stepped; split <;> rfl
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  rw [hrow] at hrow0
  obtain rfl := (ok_inj hrow0).symm
  obtain ⟨hc1, hread⟩ := hRows.2.1 s.rows at_ c back0 hmut0 (deferRow c)
  rw [hcnt] at hc1
  obtain ⟨nx, hnx, hnxv⟩ :=
    ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
  have hnxv' : nx.val = at_.val + 1 := by simpa using hnxv
  have hc1' := hc1
  simp only [deferRow] at hc1'
  unfold Tcp.deferred_chosen
  rw [step_clock_eq]
  by_cases hlt2 : nx.val < n.val
  · have hlt2' : nx < n := hlt2
    refine ⟨back0 (some (deferRow c)), nx, ?_, hc1, hlt2, hread⟩
    simp [hp', hrs, hm, hmut0, lift, hnx, hc1', hlt2', hlt2, deferRow]
  · have hlt2' : ¬ nx < n := hlt2
    refine ⟨back0 (some (deferRow c)), 0#usize, ?_, hc1, by simp; omega, hread⟩
    simp [hp', hrs, hm, hmut0, lift, hnx, hc1', hlt2', hlt2, deferRow]

/-- `Tcp::earliest` with no reset owed and nothing deferred: the walk over
every row from `FAR`. -/
theorem earliest_spec (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (howed : s.owed_len = 0#usize) (hdef : s.deferred_mask = 0#u8)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n) :
    Tcp.earliest mem s = TcpLayerTopTimersWake.walk mem s n seq.FAR 0#usize := by
  unfold Tcp.earliest TcpLayerTopTimersWake.walk
  simp only [howed, hdef, hcnt, lift, bind_ok]
  simp

end TcpLayerTopTimersChosen
