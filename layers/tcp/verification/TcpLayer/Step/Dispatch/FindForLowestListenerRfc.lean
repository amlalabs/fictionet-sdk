import FictionetLayerTcp
import AddressesRoutes
import TcpProtoSpec.Lookup
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Dispatch.FindDispatchRfc
import TcpLayer.Lemmas.Scoreboard

/-! # Which of several listeners on a port takes a segment

Several passive OPENs may listen on one port. RFC 9293 lets a segment no
connection takes go to any record in LISTEN that awaits it
(`Lookup.Dispatch`, `.listen`); the host gives it to one bound to the
segment's address before one bound to none, as Linux does, and of two alike to
the lowest row.
`find_for_lowest_listener_rfc` states this of `Tcp.find_for`, the lookup an
arriving segment takes (`take_general`), read through
`TcpLayerFindFor.find_for_effect`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option quotPrecheck false

namespace TcpLayerDispatch

/-- A connection's `Ends` (local-first `network`, `local_port`, `remote_port`)
as `rfc/tcp`'s `Lookup.Pair AddressesRoutes.Address`. -/
local notation "endsPair " e:max =>
  ({ localSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 s _ => AddressesRoutes.Address.v4 (UScalar.bv s)
           | fictionet_proto_tcp.segment.Network.V6 s _ => AddressesRoutes.Address.v6 (UScalar.bv s),
         port := UInt16.ofNat (UScalar.val (conn.Ends.local_port e)) },
     remoteSocket :=
       { address := match conn.Ends.network e with
           | fictionet_proto_tcp.segment.Network.V4 _ d => AddressesRoutes.Address.v4 (UScalar.bv d)
           | fictionet_proto_tcp.segment.Network.V6 _ d => AddressesRoutes.Address.v6 (UScalar.bv d),
         port := UInt16.ofNat (UScalar.val (conn.Ends.remote_port e)) } } :
    TcpProtoSpec.Lookup.Pair AddressesRoutes.Address)

/-- What a row in `LISTEN` awaits, as `rfc/tcp`'s `Lookup.Awaits`. -/
local notation "rowAwaits " r:max =>
  ({ address := match conn.Conn.bound r with
       | conn.Bound.Any => none
       | conn.Bound.V4 a => some (AddressesRoutes.Address.v4 (UScalar.bv a))
       | conn.Bound.V6 a => some (AddressesRoutes.Address.v6 (UScalar.bv a)),
     port := UInt16.ofNat (UScalar.val (conn.Ends.local_port (conn.Incarnation.ends (conn.Conn.incarnation r)))),
     remote := none } : TcpProtoSpec.Lookup.Awaits AddressesRoutes.Address)

/-- The `Lookup.Records` of a list of optional rows. -/
local notation "rowsRecords " rs:max =>
  ({ tcbs := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Closed | conn.State.Listen => none
         | _ => some (endsPair (conn.Incarnation.ends (conn.Conn.incarnation r)))
       | none => none) rs,
     listening := List.filterMap (fun o => match o with
       | some r => match conn.Incarnation.state (conn.Conn.incarnation r) with
         | conn.State.Listen => some (rowAwaits r)
         | _ => none
       | none => none) rs } : TcpProtoSpec.Lookup.Records AddressesRoutes.Address)

variable {M Bf Rn Rw Ow : Type}

/-- RFC 9293 sections 3.9.1.1 and 3.10.7 (`Lookup.Dispatch`, `.listen`):
for any host `s` whose rows arena holds the list `rs`, a segment from
`net` with source port `sp` and destination port `dp` (the connection
ends `ends`) that `Lookup.Dispatch` gives to the row `r` in LISTEN at
`i` goes to row `i` (`Tcp.find_for`) when `i` comes before every other
row in LISTEN that awaits it: `r` is bound to the segment's address and the
other to none, or both are alike and `i` is lower. -/
theorem find_for_lowest_listener_rfc {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (rs : List (Option (conn.Conn Bf Rn)))
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ends : conn.Ends)
    (hends : ends_of net sp dp = ok ends) (arr : TcpProtoSpec.Arrival) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hlen : count.val = rs.length)
    (hrow : ∀ i : Usize, i.val < rs.length →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (rs[i.val]?.join))
    (i : Usize) (r : conn.Conn Bf Rn) (hi : rs[i.val]? = some (some r))
    (listens : r.incarnation.state = .Listen)
    (dispatch : TcpProtoSpec.Lookup.Dispatch (rowsRecords rs) (endsPair ends) arr
      (.listen (rowAwaits r)))
    (first : ∀ (j : Nat) (r' : conn.Conn Bf Rn), j ≠ i.val → rs[j]? = some (some r') →
      r'.incarnation.state = .Listen → (rowAwaits r').takes (endsPair ends) →
      (r.bound ≠ .Any ∧ r'.bound = .Any) ∨ ((r.bound = .Any ↔ r'.bound = .Any) ∧ i.val < j)) :
    Tcp.find_for mem s net sp dp = ok (some i) := by
  obtain ⟨-, noTcb, -, takes⟩ := dispatch
  have hiLen : i.val < rs.length := by
    rcases (List.getElem?_eq_some_iff.mp hi) with ⟨h, -⟩
    exact h
  -- What the slot at `j` answers, from the row the list holds there.
  have answers : ∀ j : Usize, j.val < rs.length →
      ∀ m, (∀ r', rs[j.val]? = some (some r') → matches_row r' ends = ok m) →
        (rs[j.val]?.join = none → m = .No) →
        TcpLayerFindFor.Answers mem s.rows net sp dp j m := by
    intro j hj m hsome hnone
    cases hj' : rs[j.val]?.join with
    | none => exact Or.inl ⟨by rw [hrow j hj, hj'], hnone hj'⟩
    | some r' =>
      have hr' : rs[j.val]? = some (some r') := by
        cases h : rs[j.val]? with
        | none => rw [h] at hj'; cases hj'
        | some o => rw [h] at hj'; simp at hj'; rw [hj']
      exact Or.inr ⟨r', by rw [hrow j hj, hj'],
        by rw [TcpLayerCalls.matches_peer_eq_matches_row r' net sp dp ends hends]; exact hsome r' hr'⟩
  -- A row the list holds answers what `matches_row` says; never a connection.
  have notConn : ∀ j : Usize, j.val < rs.length → ∀ r', rs[j.val]? = some (some r') →
      ∃ m, matches_row r' ends = ok m ∧ m ≠ .Connection ∧
        (m = .Listener ↔ r'.incarnation.state = .Listen ∧ (rowAwaits r').takes (endsPair ends)) := by
    intro j hj r' hr'
    obtain ⟨m, hm, conn, lis⟩ := matches_row_spec r' ends
    refine ⟨m, hm, fun e => noTcb ((mem_tcbs_iff rs (endsPair ends)).mpr ?_), lis⟩
    obtain ⟨c1, c2, same⟩ := conn.mp e
    exact ⟨j.val, hj, r', hr', c1, c2, same⟩
  -- Every slot answers `No` or `Listener`.
  have slot : ∀ j : Usize, j.val < rs.length →
      TcpLayerFindFor.Answers mem s.rows net sp dp j .Listener ∨
        TcpLayerFindFor.Answers mem s.rows net sp dp j .No := by
    intro j hj
    cases hj' : rs[j.val]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hj') (by omega)
    | some o =>
      cases o with
      | none => exact Or.inr (answers j hj .No (fun r' h => by rw [hj'] at h; cases h)
          (fun _ => rfl))
      | some r' =>
        obtain ⟨m, hm, ne, -⟩ := notConn j hj r' hj'
        have read : ∀ r'', rs[j.val]? = some (some r'') → matches_row r'' ends = ok m := by
          intro r'' h; rw [hj'] at h; obtain rfl := Option.some.inj (Option.some.inj h); exact hm
        have full : rs[j.val]?.join = none → m = .No := by
          intro h; rw [hj'] at h; cases h
        cases m with
        | Connection => exact absurd rfl ne
        | Listener => exact Or.inl (answers j hj .Listener read full)
        | No => exact Or.inr (answers j hj .No read full)
  refine (TcpLayerFindFor.find_for_effect s net sp dp (some i)).mpr ⟨count, hcnt, ?_⟩
  -- A row the list holds is bound to no address exactly when its slot is.
  have unbound : ∀ (j : Usize) (r' : conn.Conn Bf Rn), j.val < rs.length → rs[j.val]? = some (some r') →
      (TcpLayerFindFor.Unbound mem s.rows j ↔ r'.bound = .Any) := by
    intro j r' hj hr'
    have read := hrow j hj
    rw [hr'] at read
    refine ⟨fun ⟨r'', read', any⟩ => ?_, fun any => ⟨r', read, any⟩⟩
    rw [read] at read'
    obtain rfl := Option.some.inj (TcpLayerScoreboard.ok_inj read')
    exact any
  refine .listener (by omega) ?_ (fun j hj => slot j (by omega)) ?_
  · obtain ⟨m, hm, -, lis⟩ := notConn i hiLen r hi
    have isL : m = .Listener := lis.mpr ⟨listens, takes⟩
    subst isL
    exact answers i hiLen .Listener
      (fun r' h => by rw [hi] at h; obtain rfl := Option.some.inj (Option.some.inj h); exact hm)
      (fun h => by rw [hi] at h; cases h)
  · intro j hj a other
    have hjLen : j.val < rs.length := by omega
    rcases a with ⟨-, e⟩ | ⟨r', hr', hm⟩
    · cases e
    · rw [hrow j hjLen] at hr'
      have hr'' : rs[j.val]? = some (some r') := by
        cases h : rs[j.val]? with
        | none => rw [h] at hr'; simp at hr'
        | some o => rw [h] at hr'; simp at hr'; rw [hr']
      rw [TcpLayerCalls.matches_peer_eq_matches_row r' net sp dp ends hends] at hm
      obtain ⟨m, hm', -, lis⟩ := notConn j hjLen r' hr''
      rw [hm] at hm'
      obtain ⟨l, t⟩ := lis.mp (TcpLayerScoreboard.ok_inj hm').symm
      unfold TcpLayerFindFor.Before
      rw [unbound i r hiLen hi, unbound j r' hjLen hr'']
      exact first j.val r' (fun e => other (UScalar.eq_of_val_eq e)) hr'' l t

end TcpLayerDispatch
