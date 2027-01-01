import RfcFormTcpRowPlaces
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Inv.TopInv.TaggedList

/-! # The memory of a row (`placesOf`), and the rows whose memory no one needs (`LetGo`) -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpLayerTopInv.TcpStorageLaws mem)

/-- The size of the memory of `row`. -/
noncomputable def TcpLayerTopStart.placesOf (row : conn.Conn Bf Rn) : RowPlaces where
  receive_bytes := Slice.len ((TcpLayerTopInv.bufLaw laws).view row.recv_buffer.storage)
  send_bytes := Slice.len ((TcpLayerTopInv.bufLaw laws).view row.send_buffer.storage)
  early_runs := Slice.len ((TcpLayerTopInv.runsLaw laws).view row.early.rows)
  runs := Slice.len ((TcpLayerTopInv.runsLaw laws).view row.sacked.rows)

namespace TcpLayerTopInv

open TcpLayerTopStart (placesOf)

/-- The program let the connection of the row go, and it is in TIME-WAIT or over: `Tcp::refit` may have given the row
other memory, for its next connection. -/
def LetGo (row : conn.Conn Bf Rn) : Prop := row.orphaned = true ∧ (row.state = .TimeWait ∨ row.state = .Closed)

theorem LetGo.not_of_live {row : conn.Conn Bf Rn} (waits : row.state ≠ .TimeWait) (over : row.state ≠ .Closed) : ¬ LetGo row :=
  fun ⟨_, or⟩ => or.elim waits over

theorem LetGo.not_of_state {row : conn.Conn Bf Rn} {state : conn.State} (is : row.state = state)
    (waits : state ≠ .TimeWait := by nofun) (over : state ≠ .Closed := by nofun) : ¬ LetGo row :=
  LetGo.not_of_live (is ▸ waits) (is ▸ over)

theorem LetGo.not_of_held {row : conn.Conn Bf Rn} (held : row.orphaned = false) : ¬ LetGo row :=
  fun ⟨gone, _⟩ => nomatch held.symm.trans gone

/-- Proves `¬ LetGo row` from the state of the row in the context. -/
syntax "not_let_go" : tactic

macro_rules | `(tactic| not_let_go) => `(tactic| exact LetGo.not_of_held ‹_ = false›)
macro_rules | `(tactic| not_let_go) => `(tactic| exact LetGo.not_of_held (‹TcpEffect.ownsName _ _›).2)
macro_rules | `(tactic| not_let_go) => `(tactic| exact LetGo.not_of_state ‹_ = _›)

/-- Neither buffer of memory of the size `places` is longer than `MAX_HALF`. -/
def BuffersFit (places : RowPlaces) : Prop :=
  places.receive_bytes.val ≤ Usize.max / 2 ∧ places.send_bytes.val ≤ Usize.max / 2

/-- No buffer of a row is too long, and a row that is not let go has memory of the size `places`. -/
def Stored (places : RowPlaces) (row : conn.Conn Bf Rn) : Prop :=
  BuffersFit (placesOf laws row) ∧ (¬ LetGo row → placesOf laws row = places)

variable {laws} {places : RowPlaces} {row next : conn.Conn Bf Rn}

theorem Stored.fits (stored : Stored laws places row) : BuffersFit (placesOf laws row) := stored.1

theorem Stored.held (stored : Stored laws places row) : ¬ LetGo row → placesOf laws row = places := stored.2

/-- A step keeps it that keeps the sizes and takes no row that is let go back. -/
theorem Stored.kept (stored : Stored laws places row) (same : placesOf laws next = placesOf laws row)
    (gone : LetGo row → LetGo next) : Stored laws places next :=
  ⟨same ▸ stored.fits, fun held => same.trans (stored.held (held ∘ gone))⟩

end TcpLayerTopInv
