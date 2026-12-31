import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # The sizes a row step reads, off the invariant

The row step of an arrival (`arrive_row_with`, `arrive_row_with_mtu`) walks
the row's table of early runs, its scoreboard and its flight table. Under
`TcpTopInvPlus` each seated row holds at most as many runs (groups) as its
table has places (`RowSlotWf`: `early_runs` and `sack_board` are `RunsInv`,
whose `len` is at most the table's length; `flight` keeps `len` within the
arena's capacity). A table's places enter as a premise on its length as the
storage view gives it: `E` early runs, `R` scoreboard runs, `F` flight
groups. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace StackWork.Tcp

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
  {h : List LayerEv}

/-- A seated row holds at most `E` early runs, `R` scoreboard runs and `F`
flight groups, its tables having at most that many places. -/
theorem row_step_sizes (inv : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) {R E F : Nat}
    (hE : ((runsLaw laws).view row.early.rows).length ≤ E)
    (hR : ((runsLaw laws).view row.sacked.rows).length ≤ R)
    (hF : ∀ a, row.flight.arena = some a → ((runsLaw laws).view a).length ≤ F) :
    row.early.len.val ≤ E ∧ row.sacked.len.val ≤ R ∧ row.flight.len.val ≤ F := by
  obtain ⟨_, _, hr, _⟩ := inv.witness
  have wf := hr.1.slot_wf i row slot
  refine ⟨Nat.le_trans wf.early_runs.len_le hE, Nat.le_trans wf.sack_board.len_le hR, ?_⟩
  have cap := wf.flight.bounds.cap.cap_ok
  split at cap
  · omega
  · rename_i a ha
    have := hF a ha
    rcases cap with ⟨-, -, h0⟩ | ⟨hc, hz, hl⟩
    · omega
    · by_cases hpos : 0 < row.flight.capacity.val
      · have := (hl hpos).2
        omega
      · have := (hz (by omega)).2
        omega

end StackWork.Tcp
