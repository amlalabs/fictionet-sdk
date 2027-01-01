import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.DupAcks
import TcpLayer.Lemmas.Row.Sack.Report
import TcpLayer.Lemmas.Row.Sack.SackedRuns
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.SendCursor
import TcpLayer.Lemmas.Scoreboard

/-! # The SACK scoreboard against the SACK history (`RowSackCong`)

A row invariant carried next to `RowMatchesInc` (in `TcpLayerTopRowsInvPlus`):
every octet the native scoreboard holds as SACKed lies in a SACK block the
log received since the last retransmission timeout (`sackedBlocksSinceRto`,
RFC 2018 section 5.1, RFC 6675 section 4). The board is bounded, so it can hold
less than the history. Its runs are the runs the text counts for a sender with
the board's places (`sack_runs`).

The SACK history clause (`sack_right`, `sack_above`, `sack_hist`) reads the
history against SND.UNA, SND.MAX and the dropped marker, in sequence offsets
from SND.UNA (`seqOff`): every block ends in `(SND.UNA, SND.MAX]`; every octet
of a run starting above SND.UNA lies in a block whose left edge is at or past
the run's start (a placed block starts above SND.UNA, a merge takes the least
start, a prune at a new SND.UNA leaves every run starting above it as it was);
and a block starting above SND.UNA is held on the board octet by octet, or
ends at or below the dropped marker (native `Runs::add_at` either places the
whole block or moves `dropped` to its end). These are what
`TcpLayerTopRowSackMerge.sack_lost_of_edge` reads `IsLost (SND.UNA)` from.

The producers here are the log and board facts every step needs: an empty
board for which nothing reported counts, and a kept board with log entries that
hold no timeout and no processed arrival (they leave what the peer reported as
it is), with SND.UNA kept and SND.MAX not lowered.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf)
open TcpLayerTopRowSackMerge (seqOff)

set_option autoImplicit false

namespace TcpLayerTopRowSack

/-- Every octet of the board lies in a SACK block of the history of `tr` (under `a`). -/
def BoardCovered (board : List (Nat × Nat)) (a : Agreed) (tr : List (Entry Msg)) : Prop :=
  ∀ r ∈ board, ∀ p, r.1 ≤ p → p < r.2 →
    ∃ b ∈ sackedBlocksSinceRto a tr, le32 b.left (UInt32.ofNat p) = true ∧
      lt32 (UInt32.ofNat p) b.right = true

/-- The evidence that opened the loss episode still names SND.UNA (RFC 6675 section 5 step
(4.3): "Retransmit the first data segment presumed dropped", decided when recovery is
entered): the `.lossDetected` entry that opened the episode found `IsLost (SND.UNA)`, the
episode stayed open at every later prefix, and SND.UNA has not moved since. The same text as
the entry-evidence case of `RetransmitTimingOk`'s SND.UNA arm. -/
def EntryLost (a : Agreed) (tr : List (Entry Msg)) : Prop :=
  ∃ k t z, k < tr.length ∧ tr[k]? = some (.lossDetected t z) ∧
    (lossEpisode a (tr.take k)).1.isNone = true ∧
    (∀ j, k < j → j ≤ tr.length → (lossEpisode a (tr.take j)).1.isSome = true) ∧
    sackIsLost a (tr.take k) (sndState a (proj tr)).una = true ∧
    (sndState a (proj (tr.take k))).una = (sndState a (proj tr)).una

/-- An acceptable ACK received while the loss episode was open moved SND.UNA to where it is
(a partial ACK, RFC 6582 section 3.2 step 3: "retransmit the first unacknowledged segment"),
and no segment sent since retransmitted anything. The partial-ACK case of
`RetransmitTimingOk`'s SND.UNA arm, for every position at once. -/
def PartialSince (a : Agreed) (tr : List (Entry Msg)) : Prop :=
  ∃ j r m', j < tr.length ∧ tr[j]? = some (.received r m') ∧
    (lossEpisode a (tr.take j)).1.isSome = true ∧
    acksNew a (proj (tr.take j)) r = true ∧
    (sndState a (proj (tr.take (j + 1)))).una = (sndState a (proj tr)).una ∧
    ∀ i s n, j < i → i < tr.length → tr[i]? = some (.sent s n) →
      ∀ y, retransmits a (proj (tr.take i)) s.seg y = false

set_option linter.unusedVariables false in
/-- A pending resend of the first unacknowledged segment (`resend = First`) with data
outstanding. In fast recovery (RFC 5681 section 3.2 step 3, RFC 6582 section 3.2
step 3, RFC 6675 section 5) the spec's loss episode is open, HighRxt is at or below SND.UNA,
and the loss evidence holds: SND.UNA was not resent in the episode and three duplicate ACKs
arrived or the loss detection that opened the episode found SND.UNA lost and SND.UNA has not
moved (`EntryLost`; the scoreboard now may no longer show it lost, since later blocks can
merge the runs counted); or a partial ACK moved SND.UNA to where it is and nothing was resent
since (`PartialSince`; the position can have been resent before that ACK: a fast retransmit
that carried our FIN, then a partial ACK that stops at the FIN). Outside fast recovery the
go-back the retransmission timer owes starts at SND.UNA (SND.NXT <= SND.UNA), also while our
SYN is unacknowledged (`retransmit_timeout` sets SND.NXT to the ISS then). -/
def FirstOwed {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop :=
  HasFourTuple row.state → row.resend = .First → row.send.una.val < row.send.max.val →
    (row.congestion.recovery = .Fast ∧
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true ∧
      row.send_cold.rxt.val ≤ row.send.una.val ∧
      ((episodeRetransmitted inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = false ∧
          (3 ≤ dupAcks inc.agreed (entries inc.log) ∨
           3 ≤ sackDupAcks inc.agreed (entries inc.log) ∨
           EntryLost inc.agreed (entries inc.log))) ∨
        PartialSince inc.agreed (entries inc.log))) ∨
    (row.congestion.recovery ≠ .Fast ∧ row.send.next.val ≤ row.send.una.val)

/-- A row owing no first resend holds the rule. -/
theorem FirstOwed.of_not_first {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.resend ≠ .First) : FirstOwed lwE row inc :=
  fun _ hf => absurd hf h

/-- A row outside fast recovery whose go-back starts at SND.UNA holds the rule. -/
theorem FirstOwed.of_go_back {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} (hrec : row.congestion.recovery ≠ .Fast)
    (hnxt : row.send.next.val ≤ row.send.una.val) : FirstOwed lwE row inc :=
  fun _ _ _ => Or.inr ⟨hrec, hnxt⟩

/-- A row with nothing outstanding (SND.MAX at or below SND.UNA) holds the rule. -/
theorem FirstOwed.of_none_out {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : row.send.max.val ≤ row.send.una.val) :
    FirstOwed lwE row inc :=
  fun _ _ hlt => absurd hlt (Nat.not_lt.mpr h)

/-- A row without a four-tuple holds the rule. -/
theorem FirstOwed.of_idle {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} (h : ¬ HasFourTuple row.state) :
    FirstOwed lwE row inc :=
  fun four => (h four).elim

/-- A reported block whose left edge has been reached by SND.UNA is covered
through its right edge by the dropped marker. -/
def CrossedSackCovered (una dropped : Nat) (history : List SackBlock) : Prop :=
  ∀ block ∈ history,
    ¬ (0 < seqOff una block.left ∧ seqOff una block.left < seqOff una block.right) →
    una + seqOff una block.right ≤ dropped

/-- The scoreboard of the live row `row` against its incarnation `inc`. -/
structure RowSackCong {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  sack_board : HasFourTuple row.state →
    BoardCovered (boardOf (lwE.view row.sacked.rows) row.sacked.len) inc.agreed (entries inc.log)
  /-- The runs of the board are the runs the text counts for a sender with the board's places. In TIME-WAIT no text goes
  any more, and the board may have got other memory. -/
  sack_runs : HasFourTuple row.state → row.state ≠ .TimeWait →
    RunsAre (sackedRuns (lwE.view row.sacked.rows).length inc.agreed (entries inc.log))
      (boardOf (lwE.view row.sacked.rows) row.sacked.len)
  /-- Every block of the history ends in `(SND.UNA, SND.MAX]`. -/
  sack_right : HasFourTuple row.state →
    ∀ blk ∈ sackedBlocksSinceRto inc.agreed (entries inc.log),
      0 < seqOff row.send.una.val blk.right ∧
        seqOff row.send.una.val blk.right ≤ row.send.max.val - row.send.una.val
  /-- Every octet of a run starting above SND.UNA lies in a block of the
  history whose left edge is at or past the run's start. -/
  sack_above : HasFourTuple row.state →
    ∀ q ∈ boardOf (lwE.view row.sacked.rows) row.sacked.len, row.send.una.val < q.1 →
      ∀ p, q.1 ≤ p → p < q.2 →
        ∃ blk ∈ sackedBlocksSinceRto inc.agreed (entries inc.log),
          q.1 ≤ row.send.una.val + seqOff row.send.una.val blk.left ∧
          row.send.una.val + seqOff row.send.una.val blk.left ≤ p ∧
          p < row.send.una.val + seqOff row.send.una.val blk.right
  /-- A block of the history starting above SND.UNA is held on the board octet
  by octet, or ends at or below the dropped marker. -/
  sack_hist : HasFourTuple row.state →
    ∀ blk ∈ sackedBlocksSinceRto inc.agreed (entries inc.log),
      0 < seqOff row.send.una.val blk.left →
      seqOff row.send.una.val blk.left < seqOff row.send.una.val blk.right →
      (∀ p, row.send.una.val + seqOff row.send.una.val blk.left ≤ p →
        p < row.send.una.val + seqOff row.send.una.val blk.right →
        ∃ q ∈ boardOf (lwE.view row.sacked.rows) row.sacked.len, q.1 ≤ p ∧ p < q.2) ∨
      row.send.una.val + seqOff row.send.una.val blk.right ≤ row.sacked.dropped.val
  sack_crossed : HasFourTuple row.state →
    CrossedSackCovered row.send.una.val row.sacked.dropped.val
      (sackedBlocksSinceRto inc.agreed (entries inc.log))
  /-- The pending-First rule (`FirstOwed`). -/
  first_owed : FirstOwed lwE row inc
  /-- The next segment starts at or past HighRxt, on an octet that the peer did not report. -/
  cursor : HasFourTuple row.state → TcpLayerSackInv.SendCursor lwE row
  /-- Native SACK duplicate-ACK counter is at most the specification's `sackDupAcks`
  (RFC 6675 sections 2, 5). -/
  sack_dups_le : HasFourTuple row.state →
    row.send_cold.sack_dups.val ≤ sackDupAcks inc.agreed (entries inc.log)
  /-- When nothing is outstanding, the native SACK duplicate-ACK counter is zero. -/
  sack_dups_idle : HasFourTuple row.state →
    row.send.max.val ≤ row.send.una.val → row.send_cold.sack_dups = 0#u8

/-- Coverage survives a history that keeps the covering blocks. -/
theorem BoardCovered.mono {board : List (Nat × Nat)} {a a' : Agreed} {tr tr' : List (Entry Msg)}
    (h : BoardCovered board a tr)
    (sub : ∀ b ∈ sackedBlocksSinceRto a tr, b ∈ sackedBlocksSinceRto a' tr') :
    BoardCovered board a' tr' := fun r hr p lo hi => by
  obtain ⟨b, hb, h1, h2⟩ := h r hr p lo hi
  exact ⟨b, sub b hb, h1, h2⟩

/-- Coverage survives a board whose octets are among the old board's. -/
theorem BoardCovered.of_sub {board board' : List (Nat × Nat)} {a : Agreed} {tr : List (Entry Msg)}
    (h : BoardCovered board a tr)
    (sub : ∀ r ∈ board', ∀ p, r.1 ≤ p → p < r.2 → ∃ q ∈ board, q.1 ≤ p ∧ p < q.2) :
    BoardCovered board' a tr := fun r hr p lo hi => by
  obtain ⟨q, hq, h1, h2⟩ := sub r hr p lo hi
  exact h q hq p h1 h2

/-- An empty board is covered. -/
theorem BoardCovered.nil (a : Agreed) (tr : List (Entry Msg)) : BoardCovered [] a tr :=
  fun _ hr => by cases hr

/-- A board covered by an empty history holds no octet, so any history covers it. -/
theorem BoardCovered.of_nil {board : List (Nat × Nat)} {a a' : Agreed}
    {tr tr' : List (Entry Msg)} (h : BoardCovered board a tr)
    (empty : sackedBlocksSinceRto a tr = []) : BoardCovered board a' tr' :=
  fun r hr p lo hi => by
    obtain ⟨b, hb, -⟩ := h r hr p lo hi
    rw [empty] at hb
    cases hb

/-- The history of a row whose SND.UNA is its SND.MAX is empty (`sack_right`:
no block ends in `(SND.UNA, SND.UNA]`). -/
theorem RowSackCong.hist_nil_of_una_eq_max {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowSackCong lwE row inc) (four : HasFourTuple row.state)
    (heq : row.send.una.val = row.send.max.val) :
    sackedBlocksSinceRto inc.agreed (entries inc.log) = [] := by
  cases hH : sackedBlocksSinceRto inc.agreed (entries inc.log) with
  | nil => rfl
  | cons blk t =>
    exfalso
    have hb := h.sack_right four blk (by rw [hH]; exact List.mem_cons_self)
    omega

/-- A step that keeps what the peer reported, the scoreboard and SND.UNA, and does not lower SND.MAX. -/
theorem RowSackCong.of_same_hist {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowSackCong lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (sacked : row'.sacked = row.sacked)
    (report : HasFourTuple row'.state → ∀ places,
      sackReport places inc'.agreed (entries inc'.log) = sackReport places inc.agreed (entries inc.log))
    (hU : row'.send.una = row.send.una) (hM : row.send.max.val ≤ row'.send.max.val)
    (first : FirstOwed lwE row' inc')
    (dups : HasFourTuple row'.state →
      row'.send_cold.sack_dups.val ≤ sackDupAcks inc'.agreed (entries inc'.log))
    (dups_le : row'.send_cold.sack_dups.val ≤ row.send_cold.sack_dups.val)
    (cursor : TcpLayerSackInv.SendCursor lwE row → TcpLayerSackInv.SendCursor lwE row' := by
      exact fun old => old.of_same id rfl rfl rfl)
    (waits : row.state = .TimeWait → row'.state = .TimeWait := by exact id) :
    RowSackCong lwE row' inc' where
  first_owed := first
  cursor := fun four => cursor (h.cursor (st four))
  sack_dups_le := dups
  sack_dups_idle := fun four hidle => UScalar.eq_of_val_eq (by
    have h0 := congrArg UScalar.val (h.sack_dups_idle (st four) (by rw [← hU]; exact Nat.le_trans hM hidle))
    change row'.send_cold.sack_dups.val = 0
    have h0' : row.send_cold.sack_dups.val = 0 := h0
    omega)
  sack_board := fun four => by
    rw [sacked]
    intro r hr p lo hi
    obtain ⟨b, hb, h1, h2⟩ := h.sack_board (st four) r hr p lo hi
    exact ⟨b, by rw [(Prod.mk.inj (report four 0)).1]; exact hb, h1, h2⟩
  sack_runs := fun four live => by
    rw [sacked, (Prod.mk.inj (report four _)).2]
    exact h.sack_runs (st four) (live ∘ waits)
  sack_right := fun four blk hb => by
    rw [(Prod.mk.inj (report four 0)).1] at hb
    have := h.sack_right (st four) blk hb
    rw [hU]
    omega
  sack_above := fun four q hq hlt p lo hi => by
    rw [sacked] at hq
    rw [hU] at hlt ⊢
    obtain ⟨blk, hb, h1⟩ := h.sack_above (st four) q hq hlt p lo hi
    exact ⟨blk, by rw [(Prod.mk.inj (report four 0)).1]; exact hb, h1⟩
  sack_hist := fun four blk hb h0 h1 => by
    rw [(Prod.mk.inj (report four 0)).1] at hb
    rw [hU] at h0 h1 ⊢
    rw [sacked]
    exact h.sack_hist (st four) blk hb h0 h1
  sack_crossed := fun four => by
    rw [hU, sacked, (Prod.mk.inj (report four 0)).1]
    exact h.sack_crossed (st four)

/-- With SND.UNA at SND.MAX and an empty scoreboard, nothing the peer reported counts. -/
theorem RowSackCong.report_nil {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : RowSackCong lwE row inc) (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (heq : row.send.una.val = row.send.max.val) (empty : row.sacked.len.val = 0) :
    sackReport (lwE.view row.sacked.rows).length inc.agreed (entries inc.log) = ([], []) := by
  obtain ⟨order, perm, runs⟩ := h.sack_runs four live
  rw [show boardOf (lwE.view row.sacked.rows) row.sacked.len = [] by simp [boardOf, empty], List.perm_nil] at perm
  exact Prod.ext (h.hist_nil_of_una_eq_max four heq) (by rw [show (sackReport _ _ _).2 = _ from runs, perm]; rfl)

/-- A step that keeps the scoreboard and SND.UNA, appends entries with no timeout and no arrival, and does not lower
SND.MAX. -/
theorem RowSackCong.of_append {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : RowSackCong lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (sacked : row'.sacked = row.sacked)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ es)
    (hq : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (hr : ∀ e ∈ es, ∀ x m, e ≠ .received x m)
    (hU : row'.send.una = row.send.una) (hM : row.send.max.val ≤ row'.send.max.val)
    (first : FirstOwed lwE row' inc')
    (hdups : row'.send_cold.sack_dups.val ≤ row.send_cold.sack_dups.val)
    (cursor : TcpLayerSackInv.SendCursor lwE row → TcpLayerSackInv.SendCursor lwE row' := by
      exact fun old => old.of_same id rfl rfl rfl)
    (waits : row.state = .TimeWait → row'.state = .TimeWait := by exact id) :
    RowSackCong lwE row' inc' :=
  h.of_same_hist st sacked
    (fun _ places => by
      rw [hent, hag]
      exact sackReport_append places inc.agreed (entries inc.log) es hq
        (fun e he x m heq => absurd heq (hr e he x m)))
    hU hM first
    (fun four => hdups.trans (by
      rw [hent, hag, TcpLayerTopRowSackDup.sackDupAcks_append_neutral inc.agreed (entries inc.log) es
        (fun e he => ⟨hr e he, hq e he⟩)]
      exact h.sack_dups_le (st four))) hdups cursor waits

/-- A row whose scoreboard holds no run, for which nothing the peer reported counts, holds the clause. -/
private theorem RowSackCong.of_board_nil {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (empty : boardOf (lwE.view row.sacked.rows) row.sacked.len = [])
    (blocks : HasFourTuple row.state → sackedBlocksSinceRto inc.agreed (entries inc.log) = [])
    (runs : HasFourTuple row.state → row.state ≠ .TimeWait →
      sackedRuns (lwE.view row.sacked.rows).length inc.agreed (entries inc.log) = [])
    (first : FirstOwed lwE row inc)
    (dups0 : HasFourTuple row.state → row.send_cold.sack_dups = 0#u8)
    (cursor : HasFourTuple row.state → TcpLayerSackInv.SendCursor lwE row) :
    RowSackCong lwE row inc := by
  have none four : ∀ blk ∈ sackedBlocksSinceRto inc.agreed (entries inc.log), False := fun blk member => by
    rw [blocks four] at member
    cases member
  exact {
    first_owed := first
    cursor := cursor
    sack_dups_le := fun four => by rw [dups0 four]; exact Nat.zero_le _
    sack_dups_idle := fun four _ => dups0 four
    sack_board := fun _ => by rw [empty]; exact BoardCovered.nil _ _
    sack_runs := fun four live => by rw [empty, runs four live]; exact ⟨[], .refl _, rfl⟩
    sack_right := fun four blk member => (none four blk member).elim
    sack_above := fun _ q member => by rw [empty] at member; cases member
    sack_hist := fun four blk member => (none four blk member).elim
    sack_crossed := fun four blk member => (none four blk member).elim }

/-- A row with an empty scoreboard, for which nothing the peer reported counts (a new connection, a retransmission
timeout), holds the clause. -/
theorem RowSackCong.of_empty {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (empty : row.sacked.len.val = 0)
    (report : HasFourTuple row.state →
      sackReport (lwE.view row.sacked.rows).length inc.agreed (entries inc.log) = ([], []))
    (first : FirstOwed lwE row inc)
    (dups0 : HasFourTuple row.state → row.send_cold.sack_dups = 0#u8)
    (mark : HasFourTuple row.state → TcpLayerSackInv.SendMark row) :
    RowSackCong lwE row inc :=
  .of_board_nil (by simp [boardOf, empty]) (fun four => (Prod.mk.inj (report four)).1)
    (fun four _ => (Prod.mk.inj (report four)).2) first dups0 fun four => .of_empty empty (mark four)

/-- A row in TIME-WAIT with an empty scoreboard, for which no block the peer reported counts, holds the clause. -/
theorem RowSackCong.of_waiting {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (waits : row.state = .TimeWait) (empty : row.sacked.len.val = 0)
    (blocks : sackedBlocksSinceRto inc.agreed (entries inc.log) = [])
    (sent : row.send.una = row.send.max) (dups0 : row.send_cold.sack_dups = 0#u8)
    (mark : TcpLayerSackInv.SendMark row) : RowSackCong lwE row inc :=
  .of_board_nil (by simp [boardOf, empty]) (fun _ => blocks) (fun _ live => (live waits).elim)
    (.of_none_out (by rw [sent])) (fun _ => dups0) fun _ => .of_empty empty mark

/-- A step that keeps the scoreboard, with nothing reported before it nor after it. -/
theorem RowSackCong.of_unreported {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowSackCong lwE row inc) (four : HasFourTuple row.state) (live : row.state ≠ .TimeWait)
    (sacked : row'.sacked = row.sacked)
    (before : ∀ places, sackReport places inc.agreed (entries inc.log) = ([], []))
    (after : ∀ places, sackReport places inc'.agreed (entries inc'.log) = ([], []))
    (first : FirstOwed lwE row' inc') (dups0 : HasFourTuple row'.state → row'.send_cold.sack_dups = 0#u8)
    (cursor : TcpLayerSackInv.SendCursor lwE row → TcpLayerSackInv.SendCursor lwE row' := by
      exact fun old => old.of_same id rfl rfl rfl) :
    RowSackCong lwE row' inc' := by
  refine .of_board_nil ?_ (fun _ => (Prod.mk.inj (after 0)).1) (fun _ _ => (Prod.mk.inj (after _)).2) first dups0
    fun _ => cursor (h.cursor four)
  obtain ⟨order, perm, runs⟩ := h.sack_runs four live
  rw [show sackedRuns _ _ _ = [] from (Prod.mk.inj (before _)).2, eq_comm, List.map_eq_nil_iff] at runs
  rwa [runs, List.nil_perm, ← sacked] at perm

/-! ## The clause across the two board changes of an arrival

Board-level steps for the processed-arrival producer (RFC 6675 section 5):
recording one SACK block `[l, e)` (`Runs::add_at`: placed in one run, merged
with the runs it touches, or not placed and the dropped marker moved to `e`),
and dropping the runs at or below a new SND.UNA `U'` (`Runs::prune_below`).
The native facts each step reads are its hypotheses. -/

open TcpLayerTopRowSackMerge (one_run_of_cover apart_same_run seqOff_eq seqOff_rebase)

/-- `sack_above` after recording `[l, e)`: an octet of a new run is in an old run
(which lies in that new run) or in the recorded block (which does too). -/
theorem above_after_add {U l e : Nat} {b b' : List (Nat × Nat)} {H H' : List SackBlock}
    (hap' : TcpProtoSpec.SackRecovery.Apart b')
    (hcov : ∀ p, (∃ q ∈ b', q.1 ≤ p ∧ p < q.2) → (∃ q ∈ b, q.1 ≤ p ∧ p < q.2) ∨ (l ≤ p ∧ p < e))
    (hold_in : ∀ p, (∃ q ∈ b, q.1 ≤ p ∧ p < q.2) → ∃ q ∈ b', q.1 ≤ p ∧ p < q.2)
    (hnew_in : l < e → ∀ p, l ≤ p → p < e → ∃ q ∈ b', q.1 ≤ p ∧ p < q.2)
    (hsub : ∀ blk ∈ H, blk ∈ H')
    (hblk : l < e → ∃ blk ∈ H', U + seqOff U blk.left = l ∧ U + seqOff U blk.right = e)
    (habove : ∀ q ∈ b, U < q.1 → ∀ p, q.1 ≤ p → p < q.2 →
      ∃ blk ∈ H, q.1 ≤ U + seqOff U blk.left ∧ U + seqOff U blk.left ≤ p ∧
        p < U + seqOff U blk.right) :
    ∀ q ∈ b', U < q.1 → ∀ p, q.1 ≤ p → p < q.2 →
      ∃ blk ∈ H', q.1 ≤ U + seqOff U blk.left ∧ U + seqOff U blk.left ≤ p ∧
        p < U + seqOff U blk.right := by
  intro q hq hU p h1 h2
  rcases hcov p ⟨q, hq, h1, h2⟩ with ⟨s, hs, s1, s2⟩ | ⟨l1, l2⟩
  · have hw : s.1 < s.2 := by omega
    obtain ⟨t, ht, t1, t2⟩ := one_run_of_cover hap' hw (fun x x1 x2 => hold_in x ⟨s, hs, x1, x2⟩)
    have hqt : q = t := apart_same_run hap' hq ht ⟨h1, h2⟩ ⟨by omega, by omega⟩
    rw [← hqt] at t1 t2
    obtain ⟨blk, hb, k1, k2, k3⟩ := habove s hs (by omega) p s1 s2
    exact ⟨blk, hsub blk hb, by omega, k2, k3⟩
  · have hle : l < e := by omega
    obtain ⟨t, ht, t1, t2⟩ := one_run_of_cover hap' hle (hnew_in hle)
    have hqt : q = t := apart_same_run hap' hq ht ⟨h1, h2⟩ ⟨by omega, by omega⟩
    rw [← hqt] at t1 t2
    obtain ⟨blk, hb, k1, k2⟩ := hblk hle
    exact ⟨blk, hb, by omega, by omega, by omega⟩

/-- `sack_hist` after recording `[l, e)`: old blocks stay held (the board only
grows, the dropped marker only rises); the new block is placed, or the dropped
marker reaches its end. -/
theorem hist_after_add {U l e D D' : Nat} {b b' : List (Nat × Nat)} {H H' : List SackBlock}
    (hold_in : ∀ p, (∃ q ∈ b, q.1 ≤ p ∧ p < q.2) → ∃ q ∈ b', q.1 ≤ p ∧ p < q.2)
    (hD : D ≤ D')
    (hmem : ∀ blk ∈ H', blk ∈ H ∨ (U + seqOff U blk.left = l ∧ U + seqOff U blk.right = e))
    (hplaced : (∀ p, l ≤ p → p < e → ∃ q ∈ b', q.1 ≤ p ∧ p < q.2) ∨ e ≤ D')
    (hhist : ∀ blk ∈ H, 0 < seqOff U blk.left → seqOff U blk.left < seqOff U blk.right →
      (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
        ∃ q ∈ b, q.1 ≤ p ∧ p < q.2) ∨ U + seqOff U blk.right ≤ D) :
    ∀ blk ∈ H', 0 < seqOff U blk.left → seqOff U blk.left < seqOff U blk.right →
      (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
        ∃ q ∈ b', q.1 ≤ p ∧ p < q.2) ∨ U + seqOff U blk.right ≤ D' := by
  intro blk hb h0 h1
  rcases hmem blk hb with hb | ⟨el, er⟩
  · rcases hhist blk hb h0 h1 with hon | hdr
    · exact Or.inl (fun p p1 p2 => hold_in p (hon p p1 p2))
    · exact Or.inr (by omega)
  · rcases hplaced with hon | hdr
    · exact Or.inl (fun p p1 p2 => hon p (by omega) (by omega))
    · exact Or.inr (by omega)

/-- `sack_right` after recording a block the native test accepted
(`SND.UNA < l < e <= SND.MAX`). -/
theorem right_after_add {U M l e : Nat} {H H' : List SackBlock}
    (hmem : ∀ blk ∈ H', blk ∈ H ∨
      (U < l ∧ l < e ∧ e ≤ M ∧ U + seqOff U blk.left = l ∧ U + seqOff U blk.right = e))
    (hright : ∀ blk ∈ H, 0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U) :
    ∀ blk ∈ H', 0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U := by
  intro blk hb
  rcases hmem blk hb with hb | ⟨u1, u2, u3, el, er⟩
  · exact hright blk hb
  · exact ⟨by omega, by omega⟩

/-- `sack_right` after SND.UNA moves from `U` to `U' <= SND.MAX`: the kept blocks
are the ones ending past `U'`, with the same absolute ends. -/
theorem right_after_prune {U U' M : Nat} {H H' : List SackBlock}
    (hUU : U ≤ U') (hU'M : U' ≤ M)
    (hsub : ∀ blk ∈ H', blk ∈ H ∧ U' < U + seqOff U blk.right)
    (hright : ∀ blk ∈ H, 0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U) :
    ∀ blk ∈ H', 0 < seqOff U' blk.right ∧ seqOff U' blk.right ≤ M - U' := by
  intro blk hb
  obtain ⟨hb, hpast⟩ := hsub blk hb
  have hr := hright blk hb
  rw [seqOff_rebase blk.right hUU (by omega)]
  omega

/-- `sack_above` after SND.UNA moves from `U` to `U'`: a run starting above `U'`
is an old run (`prune_below` keeps it as it was), and its covering blocks end
past `U'`, so the history keeps them. -/
theorem above_after_prune {U U' : Nat} {b b' : List (Nat × Nat)} {H H' : List SackBlock}
    (hUU : U ≤ U')
    (hkeep : ∀ q ∈ b', U' < q.1 → q ∈ b)
    (hH' : ∀ blk ∈ H, U' < U + seqOff U blk.right → blk ∈ H')
    (habove : ∀ q ∈ b, U < q.1 → ∀ p, q.1 ≤ p → p < q.2 →
      ∃ blk ∈ H, q.1 ≤ U + seqOff U blk.left ∧ U + seqOff U blk.left ≤ p ∧
        p < U + seqOff U blk.right) :
    ∀ q ∈ b', U' < q.1 → ∀ p, q.1 ≤ p → p < q.2 →
      ∃ blk ∈ H', q.1 ≤ U' + seqOff U' blk.left ∧ U' + seqOff U' blk.left ≤ p ∧
        p < U' + seqOff U' blk.right := by
  intro q hq hU' p h1 h2
  obtain ⟨blk, hb, k1, k2, k3⟩ := habove q (hkeep q hq hU') (by omega) p h1 h2
  refine ⟨blk, hH' blk hb (by omega), ?_⟩
  rw [seqOff_rebase blk.left hUU (by omega), seqOff_rebase blk.right hUU (by omega)]
  omega

/-- `sack_hist` after SND.UNA moves from `U` to `U'`: a kept block whose offsets
from `U'` are in order starts above `U'` (the history's ends lie within half a
cycle of SND.UNA), so its old reading holds. A block held on the old board lies
in one run (`one_run_of_cover`); `prune_below` keeps that run, or drops it when
it ends at or below `U'`, or drops it and raises the dropped marker to its end
(`hfate`). -/
theorem hist_after_prune {U U' M D D' : Nat} {b b' : List (Nat × Nat)} {H H' : List SackBlock}
    (hUU : U ≤ U') (_hU'M : U' ≤ M) (hspan : M - U < 2147483648)
    (hap : TcpProtoSpec.SackRecovery.Apart b) (hD : D ≤ D')
    (hfate : ∀ q ∈ b, q ∈ b' ∨ q.2 ≤ U' ∨ q.2 ≤ D')
    (hsub : ∀ blk ∈ H', blk ∈ H ∧ U' < U + seqOff U blk.right)
    (hright : ∀ blk ∈ H, 0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U)
    (hhist : ∀ blk ∈ H, 0 < seqOff U blk.left → seqOff U blk.left < seqOff U blk.right →
      (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
        ∃ q ∈ b, q.1 ≤ p ∧ p < q.2) ∨ U + seqOff U blk.right ≤ D) :
    ∀ blk ∈ H', 0 < seqOff U' blk.left → seqOff U' blk.left < seqOff U' blk.right →
      (∀ p, U' + seqOff U' blk.left ≤ p → p < U' + seqOff U' blk.right →
        ∃ q ∈ b', q.1 ≤ p ∧ p < q.2) ∨ U' + seqOff U' blk.right ≤ D' := by
  intro blk hb h0 h1
  obtain ⟨hb, hpast⟩ := hsub blk hb
  have hr := hright blk hb
  have hR : seqOff U' blk.right = U + seqOff U blk.right - U' := seqOff_rebase blk.right hUU (by omega)
  -- the left edge lies above `U'`: otherwise its offset from `U'` wraps past half a cycle
  have hL : U' < U + seqOff U blk.left := by
    by_contra hle
    have hlv : blk.left.toNat < 4294967296 := blk.left.toBitVec.isLt
    have e1 := seqOff_eq U' blk.left
    have e2 := seqOff_eq U blk.left
    omega
  have hL' : seqOff U' blk.left = U + seqOff U blk.left - U' :=
    seqOff_rebase blk.left hUU (by omega)
  rw [hL'] at h0
  rw [hL', hR] at h1 ⊢
  rcases hhist blk hb (by omega) (by omega) with hon | hdr
  · obtain ⟨t, ht, t1, t2⟩ := one_run_of_cover hap (a := U + seqOff U blk.left)
      (c := U + seqOff U blk.right) (by omega) hon
    rcases hfate t ht with ht' | hc | hc
    · exact Or.inl (fun p p1 p2 => ⟨t, ht', by omega, by omega⟩)
    · omega
    · exact Or.inr (by omega)
  · exact Or.inr (by omega)

theorem crossedSackCovered_after_prune {una next dropped dropped' : Nat}
    {board board' : List (Nat × Nat)} {history history' : List SackBlock}
    (advances : una ≤ next)
    (apart : TcpProtoSpec.SackRecovery.Apart board) (marker : dropped ≤ dropped')
    (retained : ∀ run ∈ board', next < run.1)
    (fate : ∀ run ∈ board, run ∈ board' ∨ run.2 ≤ next ∨ run.2 ≤ dropped')
    (keeps : ∀ block ∈ history', block ∈ history ∧ next < una + seqOff una block.right)
    (old : CrossedSackCovered una dropped history)
    (covered : ∀ block ∈ history, 0 < seqOff una block.left →
      seqOff una block.left < seqOff una block.right →
      (∀ p, una + seqOff una block.left ≤ p → p < una + seqOff una block.right →
        ∃ run ∈ board, run.1 ≤ p ∧ p < run.2) ∨ una + seqOff una block.right ≤ dropped) :
    CrossedSackCovered next dropped' history' := by
  intro block member crossed
  obtain ⟨previous, beyond⟩ := keeps block member
  have right := seqOff_rebase block.right advances (Nat.le_of_lt beyond)
  rw [right]
  by_cases before : 0 < seqOff una block.left ∧ seqOff una block.left < seqOff una block.right
  · have left : una + seqOff una block.left ≤ next := by
      by_contra! above
      apply crossed
      have shifted := seqOff_rebase block.left advances (Nat.le_of_lt above)
      rw [shifted, right]
      omega
    rcases covered block previous before.1 before.2 with onBoard | droppedBlock
    · obtain ⟨run, record, start, stop⟩ := one_run_of_cover apart
        (a := una + seqOff una block.left) (c := una + seqOff una block.right) (by omega) onBoard
      rcases fate run record with keep | acked | trimmed
      · have := retained run keep
        omega
      · omega
      · omega
    · omega
  · have := old block previous before
    omega

theorem sackWithin_offsets (una : Nat) (incoming held : SackBlock)
    (incomingOrder : seqOff una incoming.left < seqOff una incoming.right)
    (incomingRight : seqOff una incoming.right < 2147483648)
    (heldRight : seqOff una held.right < 2147483648)
    (heldNarrow : lt32 held.left held.right = true)
    (within : SackBlock.within incoming held = true) :
    seqOff una incoming.right ≤ seqOff una held.right ∧
      (seqOff una held.left < seqOff una held.right →
        seqOff una held.left ≤ seqOff una incoming.left) := by
  have offsetAdd (left right : UInt32) :
      (seqOff una left + (right - left).toNat) % 4294967296 = seqOff una right := by
    rw [seqOff_eq, seqOff_eq, UInt32.toNat_sub]
    have hleft : left.toNat < 4294967296 := left.toBitVec.isLt
    omega
  have incomingLength := offsetAdd incoming.left incoming.right
  have toIncoming := offsetAdd held.left incoming.left
  have heldLength := offsetAdd held.left held.right
  have incomingBound : (incoming.right - incoming.left).toNat < 4294967296 :=
    (incoming.right - incoming.left).toBitVec.isLt
  have narrow := (TcpProtoSpec.SendStream.lt32_iff _ _).mp heldNarrow
  unfold SackBlock.within at within
  have contains := of_decide_eq_true within
  constructor
  · omega
  · intro ordered
    omega

theorem sackedBlocksSinceRto_narrow (a : Agreed) (tr : List (Entry Msg)) :
    ∀ block ∈ sackedBlocksSinceRto a tr, lt32 block.left block.right = true := by
  induction tr using List.reverseRecOn with
  | nil => intro _ member; cases member
  | append_singleton tr entry ih =>
    rw [sackedBlocksSinceRto_snoc]
    cases entry <;> simp only [sackHistStep, validSackBlocks] <;> try exact ih
    case timerExpired => simp
    case received =>
      split
      · intro block member
        obtain ⟨inEither, _⟩ := List.mem_filter.mp member
        rcases List.mem_append.mp inEither with previous | added
        · exact ih block previous
        · split at added
          · have valid := (List.mem_filter.mp added).2
            simp only [Bool.and_eq_true] at valid
            exact valid.1.1.2
          · cases added
      · exact ih

/-- A row without a four-tuple has nothing to cover. -/
theorem RowSackCong.of_idle {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowSackCong lwE row inc where
  sack_board := fun four => (h four).elim
  sack_runs := fun four _ => (h four).elim
  sack_right := fun four => (h four).elim
  sack_above := fun four => (h four).elim
  sack_hist := fun four => (h four).elim
  sack_crossed := fun four => (h four).elim
  first_owed := fun four => (h four).elim
  cursor := fun four => (h four).elim
  sack_dups_le := fun four => (h four).elim
  sack_dups_idle := fun four => (h four).elim

#print axioms RowSackCong.of_append
#print axioms RowSackCong.of_same_hist
#print axioms RowSackCong.hist_nil_of_una_eq_max
#print axioms RowSackCong.of_empty
#print axioms RowSackCong.of_idle
#print axioms above_after_add
#print axioms hist_after_add
#print axioms right_after_add
#print axioms right_after_prune
#print axioms above_after_prune
#print axioms hist_after_prune

end TcpLayerTopRowSack
