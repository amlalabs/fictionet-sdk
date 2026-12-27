import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen

/-!
# Out-of-order runs above RCV.NXT

`RowMatchesInc.early_above_next` says every run of `recv.early` starts above
RCV.NXT. With the runs' `RunsInv` (lower bound RCV.NXT) this is the same as
RCV.NXT lying in no run, the form the receive specs take (`hnot_at_next`).
-/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

namespace TcpLayerTopDataEarlyAbove

/-- Every range of an `Apart` board is nonempty. -/
theorem apart_lt : ∀ (b : Board), Apart b → ∀ r ∈ b, r.1 < r.2
  | [], _, r, hr => by cases hr
  | [x], h, r, hr => by
    rw [List.mem_singleton] at hr; subst hr; exact h
  | x :: y :: rest, h, r, hr => by
    rcases List.mem_cons.mp hr with hr | hr
    · subst hr; exact h.1
    · exact apart_lt (y :: rest) h.2.2 r hr

/-- No run starting above `p` covers `p`. -/
theorem not_inBoard_of_above {b : Board} {p : Nat} (h : ∀ r ∈ b, p < r.1) :
    ¬ inBoard b p := by
  rintro ⟨r, hr, h1, -⟩
  have := h r hr
  omega

/-- Runs that start at or above `p`, none covering `p`, start above `p`. -/
theorem above_of_not_inBoard {b : Board} {p : Nat} (hap : Apart b)
    (hlo : ∀ r ∈ b, p ≤ r.1) (hnot : ¬ inBoard b p) : ∀ r ∈ b, p < r.1 := by
  intro r hr
  rcases Nat.lt_or_ge p r.1 with h | h
  · exact h
  · have h1 := hlo r hr
    have h2 := apart_lt b hap r hr
    exact absurd ⟨r, hr, by omega, by omega⟩ hnot

/-- The receive specs' form, from the runs' invariant with lower bound `lo`. -/
theorem not_inBoard_of_runs {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {lo : Nat}
    (h : ∀ x ∈ boardOf (lw.view r.rows) r.len, lo < x.1) :
    ¬ inBoard (boardOf (lw.view r.rows) r.len) lo :=
  not_inBoard_of_above h

/-- `early_above_next` for a new row, from the runs' invariant with lower bound
`lo` and `lo` in no run (the receive specs' postcondition). -/
theorem above_of_runs {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {lo hi : Nat}
    (hinv : RunsInv lw r lo hi) (hnot : ¬ inBoard (boardOf (lw.view r.rows) r.len) lo) :
    ∀ x ∈ boardOf (lw.view r.rows) r.len, lo < x.1 :=
  above_of_not_inBoard hinv.apart (fun x hx => (hinv.within x hx).1) hnot

end TcpLayerTopDataEarlyAbove
