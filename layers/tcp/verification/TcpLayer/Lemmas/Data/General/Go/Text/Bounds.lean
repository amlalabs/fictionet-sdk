import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # The receive bounds of the row the text stage leaves (`TcpLayerTopDataGeneralGoTextBounds`)

`text_open_bounds`: from `ArriveTextOpenPost` (P2's spec of `arrive_text` on
a row before the peer's FIN, a segment without SYN or FIN), the receive-side
bounds `RowsInv.slot_wf` asks of the row `c6` hold when they held of `c`:
the receive ring is well formed on storage of the same length, the
out-of-order runs lie in `[RCV.NXT, min edge (RCV.NXT + room))` on a table of
the same length, `IRS ≤ RCV.NXT ≤ edge` with the edge, IRS and the agreement
kept (so `edge - RCV.NXT` keeps every bound it had), the window fits the
room, and the runs do not cover RCV.NXT.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataProcText
open TcpLayerSackInv (boardOf RunsInv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextBounds

private theorem room_arith {E N N' S L L' : Nat} (h1 : E - N ≤ S - L) (h2 : N ≤ N') (h3 : N' ≤ E)
    (h4 : L' = L + (N' - N)) : E - N' ≤ S - L' := by
  omega

theorem text_open_bounds {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (hpost : ArriveTextOpenPost lwB lwE c c6 sg bytes)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :
    RingWf lwB c6.recv_buffer ∧
    (lwB.view c6.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
    (lwE.view c6.early.rows).length = (lwE.view c.early.rows).length ∧
    RunsInv lwE c6.early c6.recv.next.val
      (min c6.recv.edge.val
        (c6.recv.next.val +
          ((lwB.view c6.recv_buffer.storage).length - c6.recv_buffer.len.val))) ∧
    c.recv.next.val ≤ c6.recv.next.val ∧ c6.recv.next.val ≤ c6.recv.edge.val ∧
    c6.recv.edge = c.recv.edge ∧ c6.recv.irs = c.recv.irs ∧ c6.recv.fin = c.recv.fin ∧
    c6.agreed = c.agreed ∧ c6.state = c.state ∧
    c6.recv.edge.val - c6.recv.next.val ≤
      (lwB.view c6.recv_buffer.storage).length - c6.recv_buffer.len.val ∧
    ¬ inBoard (boardOf (lwE.view c6.early.rows) c6.early.len) c6.recv.next.val ∧
    (c6.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (c.ack_owed = true → c6.ack_owed = true) := by
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -, -, -, -, -, -, htake⟩ := hpost
  have hwf' := htake.ring
  have hstor := htake.storage
  have hn_ge := htake.next_lower
  have hn_le := htake.next_upper
  have hlen' := htake.length
  have hruns' := htake.runs
  have hrows := htake.run_storage
  have hcold := htake.deferred
  have hack := htake.ack_owed
  have hstop := htake.first_gap
  have hb1sub := htake.retained
  dsimp only at hwf' hstor hn_ge hn_le hlen' hruns' hrows hcold hack hstop hb1sub
  have hedge6 : c6.recv.edge = c.recv.edge := by rw [heq]
  have hroom6 : c6.recv.edge.val - c6.recv.next.val ≤
      (lwB.view c6.recv_buffer.storage).length - c6.recv_buffer.len.val := by
    rw [hedge6, hstor]; exact room_arith hroom hn_ge hn_le hlen'
  have hmin : min c6.recv.edge.val
      (c6.recv.next.val + ((lwB.view c6.recv_buffer.storage).length - c6.recv_buffer.len.val)) =
      c6.recv.edge.val := Nat.min_eq_left (by omega)
  refine ⟨hwf', hstor, hrows, ?_, hn_ge, by rw [hedge6]; exact hn_le, hedge6, by rw [heq],
    by rw [heq], by rw [heq], by rw [heq], hroom6, ?_, ?_, hack⟩
  · rw [hmin, hedge6]; exact hruns'
  · intro hin
    rcases hb1sub _ hin with h | h
    · exact hstop (Or.inl h)
    · exact hstop (Or.inr h)
  · -- the deferred bit: `arrive_text` refreshes the cold mask, keeping it
    exact hcold

#print axioms text_open_bounds

end TcpLayerTopDataGeneralGoTextBounds
