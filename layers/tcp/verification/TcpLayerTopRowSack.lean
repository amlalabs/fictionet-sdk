import TcpLayerTopInv

/-! # The SACK scoreboard against the SACK history (`RowSackCong`)

A row invariant carried next to `RowMatchesInc` (in `TcpLayerTopRowsInvPlus`):
every octet the native scoreboard holds as SACKed lies in a SACK block the
log received since the last retransmission timeout (`sackedBlocksSinceRto`,
RFC 2018 section 5.1, RFC 6675 section 4). The board is bounded, so it can hold
less than the history; this is the byte coverage only (board within history),
not equality of the runs.

The producers here are the log and board facts every step needs: an empty
board, a board whose octets are among the old board's, and log entries with no
timeout and no processed arrival keep the coverage (they leave the history as
it is).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf)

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

/-- Entries with no retransmission timeout and no processed arrival leave the
history as it is (`sackHistStep` changes it only on those). -/
theorem sackedBlocks_append (a : Agreed) (tr es : List (Entry Msg))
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

/-- A step that keeps the board and appends entries with no timeout. -/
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
    (hr : ∀ e ∈ es, ∀ x m, e ≠ .received x m) : RowSackCong lwE row' inc' where
  sack_board := fun four => by
    rw [board, hent, hag]
    refine (h.sack_board (st four)).mono (fun b hb => ?_)
    rw [sackedBlocks_append inc.agreed (entries inc.log) es hq
      (fun e he x m heq => absurd heq (hr e he x m))]
    exact hb

/-- A row whose board is empty (a new connection, a cleared board at a
retransmission timeout) is covered against any log. -/
theorem RowSackCong.of_empty {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (empty : row.sacked.len.val = 0) : RowSackCong lwE row inc where
  sack_board := fun _ => by
    have : boardOf (lwE.view row.sacked.rows) row.sacked.len = [] := by
      simp [boardOf, empty]
    rw [this]
    exact BoardCovered.nil _ _

/-- A row without a four-tuple has nothing to cover. -/
theorem RowSackCong.of_idle {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : RowSackCong lwE row inc where
  sack_board := fun four => (h four).elim

#print axioms sackedBlocks_append
#print axioms RowSackCong.of_append
#print axioms RowSackCong.of_empty
#print axioms RowSackCong.of_idle

end TcpLayerTopRowSack
