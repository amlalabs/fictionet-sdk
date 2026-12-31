import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Cookie.Tag

/-! # One connection per segment

No two places of a host answer `Connection` for one segment. `Connection`
means the row has a four-tuple and its ends are the segment's
(`matches_peer_spec`), and `RowsBody.unique_tcb` says no two rows with a
four-tuple hold the same ends. Lawful rows read empty at and past the count,
so a place answering `Connection` is a slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerFindFor (Answers)
open TcpLayerTopInv TcpLayerTopHandshakeSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerFlow

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- At most one place of the table `t` answers `Connection` for a segment
from `net` with ports `sp`/`dp`. -/
def OneConnection (mem : memory.Memory M Bf Rn Rw Ow) (t : Rw)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) : Prop :=
  ∀ i j, Answers mem t net sp dp i .Connection → Answers mem t net sp dp j .Connection → i = j

/-- Two rows that both match a segment as its connection hold the same ends. -/
theorem ends_eq_of_matches_conn {B E : Type} {r1 r2 : conn.Conn B E}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    (m1 : MatchesPeerConn r1 net sp dp) (m2 : MatchesPeerConn r2 net sp dp) :
    r1.ends = r2.ends := by
  obtain ⟨_, l1, p1, n1⟩ := m1
  obtain ⟨_, l2, p2, n2⟩ := m2
  revert l1 p1 n1 l2 p2 n2
  generalize r1.ends = e1
  generalize r2.ends = e2
  intro l1 p1 n1 l2 p2 n2
  cases e1 with
  | mk w1 a1 b1 =>
    cases e2 with
    | mk w2 a2 b2 =>
      simp only at l1 p1 n1 l2 p2 n2
      subst l1 p1 l2 p2
      cases w1 <;> cases w2 <;> cases net <;> simp_all

/-- A place answering `Connection` holds a row with a four-tuple whose ends
match the segment. -/
theorem conn_row_of_answers {mem : memory.Memory M Bf Rn Rw Ow} {t : Rw}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {i : Usize}
    (answer : Answers mem t net sp dp i .Connection) :
    ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row) ∧
      MatchesPeerConn row net sp dp := by
  rcases answer with ⟨_, no⟩ | ⟨row, read, matched⟩
  · cases no
  · obtain ⟨m, hm, conn_iff, _⟩ := matches_peer_spec row net sp dp
    rw [matched] at hm
    cases Result.ok_injective hm
    exact ⟨row, read, conn_iff.mp rfl⟩

/-- A row that holds the connection of a segment answers `Connection`. -/
theorem answers_of_matches {mem : memory.Memory M Bf Rn Rw Ow} {t : Rw} {net : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {i : Usize} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row))
    (matched : MatchesPeerConn row net sp dp) : Answers mem t net sp dp i .Connection := by
  obtain ⟨m, answer, connection, -⟩ := matches_peer_spec row net sp dp
  exact .inr ⟨row, read, connection.mpr matched ▸ answer⟩

/-- Rows of which each holds the connection that it held before still hold it once. -/
theorem OneConnection.of_rows {mem : memory.Memory M Bf Rn Rw Ow} {before after : Rw}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} (one : OneConnection mem before net sp dp)
    (back : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after i = ok (some row) →
      MatchesPeerConn row net sp dp → ∃ old, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before i =
        ok (some old) ∧ MatchesPeerConn old net sp dp) : OneConnection mem after net sp dp := by
  have was {i} (answer : Answers mem after net sp dp i .Connection) : Answers mem before net sp dp i .Connection := by
    obtain ⟨row, read, matched⟩ := conn_row_of_answers answer
    obtain ⟨_, read, matched⟩ := back i row read matched
    exact answers_of_matches read matched
  exact fun i j first second => one i j (was first) (was second)

/-- The rows of a host meeting `RowsInv` answer `Connection` at one place at
most, for every segment. -/
theorem oneConnection_of_rowsInv {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    OneConnection mem s.rows net sp dp := by
  intro i j ai aj
  obtain ⟨n, counted, _⟩ := rows.count_ok
  obtain ⟨ri, readI, mi⟩ := conn_row_of_answers ai
  obtain ⟨rj, readJ, mj⟩ := conn_row_of_answers aj
  have slot : ∀ k (r : conn.Conn Bf Rn),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows k = ok (some r) →
      SlotSome mem s k r := by
    intro k r read
    refine ⟨n, counted, ?_, read⟩
    apply Nat.lt_of_not_le
    intro past
    rw [laws.rows.2.2.1 s.rows n k counted past] at read
    cases Result.ok_injective read
  by_contra different
  exact rows.unique_tcb i j ri rj different (slot i ri readI) (slot j rj readJ) mi.1 mj.1
    (ends_eq_of_matches_conn mi mj)

/-- The rows of a host meeting `TcpTopRel` answer `Connection` at one place
at most, for every segment. -/
theorem oneConnection_of_topRel {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopInv mem laws config key cookieKey deviceMtu s l h)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    OneConnection mem s.rows net sp dp := by
  obtain ⟨_, _, rows, _, _⟩ := rel.witness
  exact oneConnection_of_rowsInv rows net sp dp

/-- Finds one connection per segment for a host from a hypothesis in scope:
the premise itself, the host's `RowsInv`, or its `TcpTopRel`. Readers that
need it take it as an argument with this tactic as its default. -/
macro "one_connection" : tactic => `(tactic| first
  | assumption
  | exact fun sp dp => TcpLayerFlow.oneConnection_of_rowsInv (by assumption) _ sp dp
  | exact fun sp dp => TcpLayerFlow.oneConnection_of_topRel (by assumption) _ sp dp)

end TcpLayerFlow
