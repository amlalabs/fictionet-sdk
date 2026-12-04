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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopRowSackNative

open TcpLayerTopRowSack

variable {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # Native producers of the SACK scoreboard coverage (`RowSackCong`)

The scoreboard changes in two ways on an arrival (RFC 6675 section 5): a
SACK block is recorded (`assemble.Runs.add_at`), and the runs at or below the
new SND.UNA are dropped or trimmed (`assemble.Runs.prune_below`).

`boardCovered_add_at`: every octet of the board after `add_at` is in the old
board or in the added block (`runs_add_at_mem_spec`), so the board stays
within the SACK history once the added block is in it. A block that finds no
place leaves the board as it was (the native `dropped` marker moves instead).

`boardCovered_prune_below`: the board after `prune_below` is within the old
board (whole runs dropped, the first kept run trimmed from below), so the
coverage is kept.
-/

/-- **Ingest.** Recording `start..stop` keeps the board within a history that
holds the old board and the block. -/
theorem boardCovered_add_at (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {start stop : U64} {lo hi : Nat} {at_ : Option Usize} {a : Agreed} {tr : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (hadd : assemble.Runs.add_at eR eM r start stop = ok (at_, r'))
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) a tr)
    (block : ∀ p, start.val ≤ p → p < stop.val →
      ∃ b ∈ sackedBlocksSinceRto a tr, le32 b.left (UInt32.ofNat p) = true ∧
        lt32 (UInt32.ofNat p) b.right = true) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) a tr := by
  obtain ⟨at1, r1, hadd1, -, -, same, grown⟩ :=
    TcpLayerTopDataRunsMem.runs_add_at_mem_spec lw r start stop lo hi hinv hlo hhi
  rw [hadd] at hadd1
  obtain ⟨-, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hadd1)
  rw [e2]
  cases hat : at1 with
  | none => rw [same hat]; exact old
  | some idx =>
    intro q hq p lo' hi'
    rcases (grown idx hat p).1 ⟨q, hq, lo', hi'⟩ with ⟨q0, hq0, l0, h0⟩ | ⟨l1, h1⟩
    · exact old q0 hq0 p l0 h0
    · exact block p l1 h1

/-- **Ingest**, against a later history: the old board is covered by the old
history, the later history keeps the old covering blocks, and it holds the
block. -/
theorem boardCovered_add_at_append (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {start stop : U64} {lo hi : Nat} {at_ : Option Usize} {a a' : Agreed}
    {tr tr' : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (hadd : assemble.Runs.add_at eR eM r start stop = ok (at_, r'))
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) a tr)
    (sub : ∀ b ∈ sackedBlocksSinceRto a tr, b ∈ sackedBlocksSinceRto a' tr')
    (block : ∀ p, start.val ≤ p → p < stop.val →
      ∃ b ∈ sackedBlocksSinceRto a' tr', le32 b.left (UInt32.ofNat p) = true ∧
        lt32 (UInt32.ofNat p) b.right = true) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) a' tr' :=
  boardCovered_add_at lw hinv hlo hhi hadd (old.mono sub) block

/-- **Prune.** The board `prune_below` leaves is within the old one, so it
stays within the SACK history. -/
theorem boardCovered_prune_below (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {ack : U64} {lo hi : Nat} {a : Agreed} {tr : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi)
    (hpr : assemble.Runs.prune_below eR eM r ack = ok r')
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) a tr) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) a tr :=
  BoardCovered.of_sub old fun q hq p l0 h0 =>
    (runs_prune_below_board lw hinv hpr).2.1 p ⟨q, hq, l0, h0⟩

end TcpLayerTopRowSackNative

#print axioms TcpLayerTopRowSackNative.boardCovered_add_at
#print axioms TcpLayerTopRowSackNative.boardCovered_add_at_append
#print axioms TcpLayerTopRowSackNative.boardCovered_prune_below
