import TcpLayerTopInv
import TcpLayerTopRowSackMerge

/-! # The SACK scoreboard against the SACK history (`RowSackCong`)

A row invariant carried next to `RowMatchesInc` (in `TcpLayerTopRowsInvPlus`):
every octet the native scoreboard holds as SACKed lies in a SACK block the
log received since the last retransmission timeout (`sackedBlocksSinceRto`,
RFC 2018 section 5.1, RFC 6675 section 4). The board is bounded, so it can hold
less than the history; this is the byte coverage only (board within history),
not equality of the runs.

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
board with an empty history, a board whose octets are among the old board's,
and log entries with no timeout and no processed arrival keep the coverage
(they leave the history as it is), with SND.UNA and the dropped marker kept and
SND.MAX not lowered.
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

/-- The scoreboard of the live row `row` against its incarnation `inc`. -/
structure RowSackCong {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  sack_board : HasFourTuple row.state →
    BoardCovered (boardOf (lwE.view row.sacked.rows) row.sacked.len) inc.agreed (entries inc.log)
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

/-- Entries with no retransmission timeout and no processed arrival leave the
history as it is (`sackHistStep` changes it only on those). -/
theorem sackedBlocks_append {Message : Type} (a : Agreed) (tr es : List (Entry Message))
    (h : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (hr : ∀ e ∈ es, ∀ x m, e = .received x m → x.d.action ≠ .process) :
    sackedBlocksSinceRto a (tr ++ es) = sackedBlocksSinceRto a tr := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, sackedBlocksSinceRto_snoc,
      ih (fun e' he' => h e' (List.mem_append_left _ he'))
        (fun e' he' => hr e' (List.mem_append_left _ he'))]
    have he := h e (List.mem_append_right _ (List.mem_singleton_self _))
    have hre := hr e (List.mem_append_right _ (List.mem_singleton_self _))
    cases e with
    | timerExpired t => exact absurd rfl (he t)
    | received x m =>
      have hx : (x.d.action == .process) = false := beq_false_of_ne (hre x m rfl)
      simp [sackHistStep, hx]
    | _ => rfl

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

/-- A retransmission timeout empties the history. -/
theorem sackedBlocks_timeout {Message : Type} (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    sackedBlocksSinceRto a (tr ++ [.timerExpired t]) = [] := by
  rw [sackedBlocksSinceRto_snoc]
  rfl

/-- A step that keeps the history (as a list), the board, SND.UNA and the
dropped marker, and does not lower SND.MAX. -/
theorem RowSackCong.of_same_hist {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowSackCong lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (board : boardOf (lwE.view row'.sacked.rows) row'.sacked.len =
      boardOf (lwE.view row.sacked.rows) row.sacked.len)
    (hhist : HasFourTuple row'.state →
      sackedBlocksSinceRto inc'.agreed (entries inc'.log) =
        sackedBlocksSinceRto inc.agreed (entries inc.log))
    (hU : row'.send.una = row.send.una) (hM : row.send.max.val ≤ row'.send.max.val)
    (hD : row'.sacked.dropped = row.sacked.dropped) : RowSackCong lwE row' inc' where
  sack_board := fun four => by
    rw [board]
    intro r hr p lo hi
    obtain ⟨b, hb, h1, h2⟩ := h.sack_board (st four) r hr p lo hi
    exact ⟨b, by rw [hhist four]; exact hb, h1, h2⟩
  sack_right := fun four blk hb => by
    rw [hhist four] at hb
    have := h.sack_right (st four) blk hb
    rw [hU]
    omega
  sack_above := fun four q hq hlt p lo hi => by
    rw [board] at hq
    rw [hU] at hlt ⊢
    obtain ⟨blk, hb, h1⟩ := h.sack_above (st four) q hq hlt p lo hi
    exact ⟨blk, by rw [hhist four]; exact hb, h1⟩
  sack_hist := fun four blk hb h0 h1 => by
    rw [hhist four] at hb
    rw [hU] at h0 h1 ⊢
    rw [board, hD]
    exact h.sack_hist (st four) blk hb h0 h1

/-- A step from a row whose history is empty to a row whose history is empty,
with the same board: the old board holds no octet (each would lie in a block
of the empty history), so neither does the new one. SND.UNA, SND.MAX and the
dropped marker may change. -/
theorem RowSackCong.of_hist_nil {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (h : RowSackCong lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (board : boardOf (lwE.view row'.sacked.rows) row'.sacked.len =
      boardOf (lwE.view row.sacked.rows) row.sacked.len)
    (hnil : HasFourTuple row.state → sackedBlocksSinceRto inc.agreed (entries inc.log) = [])
    (hnil' : HasFourTuple row'.state →
      sackedBlocksSinceRto inc'.agreed (entries inc'.log) = []) : RowSackCong lwE row' inc' where
  sack_board := fun four => by
    rw [board]
    intro r hr p lo hi
    obtain ⟨b, hb, -⟩ := h.sack_board (st four) r hr p lo hi
    rw [hnil (st four)] at hb
    cases hb
  sack_right := fun four blk hb => by
    rw [hnil' four] at hb
    cases hb
  sack_above := fun four q hq _ p lo hi => by
    rw [board] at hq
    obtain ⟨b, hb, -⟩ := h.sack_board (st four) q hq p lo hi
    rw [hnil (st four)] at hb
    cases hb
  sack_hist := fun four blk hb => by
    rw [hnil' four] at hb
    cases hb

/-- A step that keeps the board and appends entries with no timeout and no
arrival, with SND.UNA and the dropped marker kept and SND.MAX not lowered. -/
theorem RowSackCong.of_append {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : RowSackCong lwE row inc)
    (st : HasFourTuple row'.state → HasFourTuple row.state)
    (board : boardOf (lwE.view row'.sacked.rows) row'.sacked.len =
      boardOf (lwE.view row.sacked.rows) row.sacked.len)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ es)
    (hq : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (hr : ∀ e ∈ es, ∀ x m, e ≠ .received x m)
    (hU : row'.send.una = row.send.una) (hM : row.send.max.val ≤ row'.send.max.val)
    (hD : row'.sacked.dropped = row.sacked.dropped) : RowSackCong lwE row' inc' :=
  h.of_same_hist st board
    (fun _ => by
      rw [hent, hag]
      exact sackedBlocks_append inc.agreed (entries inc.log) es hq
        (fun e he x m heq => absurd heq (hr e he x m)))
    hU hM hD

/-- A row whose board is empty and whose history is empty (a new connection,
a retransmission timeout) holds the clause. -/
theorem RowSackCong.of_empty {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (empty : row.sacked.len.val = 0)
    (hist : HasFourTuple row.state → sackedBlocksSinceRto inc.agreed (entries inc.log) = []) :
    RowSackCong lwE row inc where
  sack_board := fun _ => by
    have : boardOf (lwE.view row.sacked.rows) row.sacked.len = [] := by
      simp [boardOf, empty]
    rw [this]
    exact BoardCovered.nil _ _
  sack_right := fun four blk hb => by
    rw [hist four] at hb
    cases hb
  sack_above := fun _ q hq => by
    have : boardOf (lwE.view row.sacked.rows) row.sacked.len = [] := by
      simp [boardOf, empty]
    rw [this] at hq
    cases hq
  sack_hist := fun four blk hb => by
    rw [hist four] at hb
    cases hb

/-- A row without a four-tuple has nothing to cover. -/
theorem RowSackCong.of_idle {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowSackCong lwE row inc where
  sack_board := fun four => (h four).elim
  sack_right := fun four => (h four).elim
  sack_above := fun four => (h four).elim
  sack_hist := fun four => (h four).elim

#print axioms sackedBlocks_append
#print axioms RowSackCong.of_append
#print axioms RowSackCong.of_same_hist
#print axioms RowSackCong.of_hist_nil
#print axioms RowSackCong.hist_nil_of_una_eq_max
#print axioms RowSackCong.of_empty
#print axioms RowSackCong.of_idle

end TcpLayerTopRowSack
