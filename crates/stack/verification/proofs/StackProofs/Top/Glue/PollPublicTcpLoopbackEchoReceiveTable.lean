import StackProofs.Top.Glue.PollPublicTcpLoopbackEchoDataReceiveFields
import TcpLayer.Lemmas.Flow.TakeByFindFor
import TcpLayer.Effect.Stream.ReadyOf
import TcpLayer.Effect.Ring.Front
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

/-! # The loopback echo TCP table and receive ring readback

Facts about the two- or three-row loopback TCP table that the native receive
call reads (only the server and client rows can be a segment's connection; the
native scan names either row), the native header size, and the readable front
of a ring holding the six echo octets. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

private theorem echo_rows_at (v : alloc.vec.Vec LoopbackTcpRow) (idx : Usize) :
    tcpRows.row v idx = ok v.slice.val[idx.val]? := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) v idx = ok v.slice.val[idx.val]?
  unfold layer.Rows.Blanket.row
  rw [show (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow).as_ref v = ok v.slice from rfl,
    Std.bind_ok]
  rfl

/-- On the two- or three-row loopback table only the server row and the client
row can answer a segment as its connection: the third row listens. -/
private theorem echo_connection_rows {server client row : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow} {net : fictionet_proto_tcp.segment.Network} {sp dp : U16}
    {i : Usize}
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (found : tcpRows.row (loopbackTcpRowsOf server client extra) i = ok (some row))
    (matched : TcpLayerTopHandshakeSpecs.MatchesPeerConn row net sp dp) :
    (i = 0#usize ∧ row = server) ∨ (i = 1#usize ∧ row = client) := by
  rw [echo_rows_at] at found
  have listOf : (loopbackTcpRowsOf server client extra).slice.val =
      server :: client :: extra.toList := by
    cases extra <;> rfl
  rw [listOf] at found
  have read := Result.ok_injective found
  obtain ⟨k, hk⟩ : ∃ k, i.val = k := ⟨_, rfl⟩
  rw [hk] at read
  rcases k with _ | _ | k
  · exact Or.inl ⟨UScalar.eq_of_val_eq hk, (Option.some.inj read).symm⟩
  · exact Or.inr ⟨UScalar.eq_of_val_eq hk, (Option.some.inj read).symm⟩
  · exfalso
    cases extra with
    | none => simp at read
    | some r =>
      rcases k with _ | k
      · have same : r = row := by simpa using read
        have state := listen r rfl
        have four := matched.1
        rw [← same] at four
        simp only [conn.Conn.state, state] at four
        exact four
      · simp at read

theorem loopback_echo_one_connection {server client : LoopbackTcpRow}
    {extra : Option LoopbackTcpRow}
    (distinct : server.incarnation.ends ≠ client.incarnation.ends)
    (listen : ∀ r, extra = some r → r.incarnation.state = .Listen)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    TcpLayerFlow.OneConnection vecTcpMemory (loopbackTcpRowsOf server client extra) net sp dp := by
  intro i j hi hj
  obtain ⟨ri, hri, mi⟩ := TcpLayerFlow.conn_row_of_answers hi
  obtain ⟨rj, hrj, mj⟩ := TcpLayerFlow.conn_row_of_answers hj
  have same := TcpLayerFlow.ends_eq_of_matches_conn mi mj
  rcases echo_connection_rows listen hri mi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases echo_connection_rows listen hrj mj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (distinct same)
  · exact False.elim (distinct same.symm)
  · rfl

theorem loopback_echo_find_server (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) {serverPort clientPort : U16}
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : server.incarnation.state = .Established)
    (ends : server.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := serverPort, remote_port := clientPort }) :
    Tcp.find_for vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      clientPort serverPort = ok (some 0#usize) := by
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) host
    (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) clientPort serverPort
    (some 0#usize)).mpr ?_
  refine ⟨_, by rw [rows]; exact loopbackTcpRowsOf_count _ _ _, ?_⟩
  refine TcpLayerFindFor.Picks.connection (i := 0#usize) (by cases extra <;> simp) ?_ ?_
  · refine Or.inr ⟨server, by rw [rows]; exact loopbackTcpRowsOf_row0 _ _ _, ?_⟩
    rw [TcpEffect.matches_peer_eq, state, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_right (by decide : ¬ false = true), ends]
    simp
  · intro j hj
    exact (Nat.not_lt_zero j.val hj).elim

/-- The native scan names the client row 1 for a segment from the server port
to the established client: row 0 holds the server port and answers no. -/
theorem loopback_echo_find_client (host : AppVecTcpHost) (server client : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow) {serverPort clientPort : U16}
    (rows : host.rows = loopbackTcpRowsOf server client extra)
    (state : client.incarnation.state = .Established)
    (ends : client.incarnation.ends =
      { network := .V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address,
        local_port := clientPort, remote_port := serverPort })
    (serverLocal : server.incarnation.ends.local_port = serverPort)
    (portsNe : serverPort ≠ clientPort) :
    Tcp.find_for vecTcpMemory host (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address)
      serverPort clientPort = ok (some 1#usize) := by
  refine (TcpLayerFindFor.find_for_effect (mem := vecTcpMemory) host
    (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
    (some 1#usize)).mpr ?_
  refine ⟨_, by rw [rows]; exact loopbackTcpRowsOf_count _ _ _, ?_⟩
  refine TcpLayerFindFor.Picks.connection (i := 1#usize) (by cases extra <;> simp) ?_ ?_
  · refine Or.inr ⟨client, by rw [rows]; exact loopbackTcpRowsOf_row1 _ _ _, ?_⟩
    rw [TcpEffect.matches_peer_eq, state, Std.bind_ok, Std.uncurry_apply_pair,
      ite_eq_right (by decide : ¬ false = true), ends]
    simp
  · intro j hj
    have zero : j = 0#usize := UScalar.eq_of_val_eq (by change j.val < 1 at hj; change j.val = 0; omega)
    subst zero
    obtain ⟨m, run, conn, listen⟩ := TcpLayerTopHandshakeSpecs.matches_peer_spec server
      (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address) serverPort clientPort
    have other : server.incarnation.ends.local_port ≠ clientPort := by rw [serverLocal]; exact portsNe
    have none : m = .No := by
      cases m with
      | Connection => exact absurd (conn.mp rfl).2.1 other
      | Listener => exact absurd (listen.mp rfl).2.1 other
      | No => rfl
    exact Or.inr (Or.inr ⟨server, by rw [rows]; exact loopbackTcpRowsOf_row0 _ _ _, by rw [run, none]⟩)

theorem loopback_echo_header_size : (5#usize * 4#usize : Result Usize) = ok 20#usize := by
  obtain ⟨n, run, val⟩ := Library.ok_of_spec
    (Usize.mul_spec (x := 5#usize) (y := 4#usize) (by scalar_tac))
  rwa [show n = 20#usize from UScalar.eq_of_val_eq (by simpa using val)] at run

/-- The readable front of a ring holding exactly the six echo octets from
offset zero is those octets, with an empty second run. -/
theorem loopback_echo_ready_of (row : LoopbackTcpRow)
    (start : row.recv_buffer.start = 0#usize) (len : row.recv_buffer.len = 6#usize)
    (cap : ((bufLaw vecTcpStorageLaws).view row.recv_buffer.storage).length = 8192)
    (wf : RingWf (bufLaw vecTcpStorageLaws) row.recv_buffer)
    (held : ringBytes (bufLaw vecTcpStorageLaws) row.recv_buffer = loopbackEchoPayload.val) :
    ∃ empty : Slice U8, empty.length = 0 ∧
      stream.ready_of bRef bMut eRef eMut row = ok (loopbackEchoPayload, empty) := by
  obtain ⟨a, b, run, joined⟩ := ring_front_spec (bufLaw vecTcpStorageLaws) row.recv_buffer wf
  have shape := (TcpEffect.front_effect bRef bMut row.recv_buffer row.recv_buffer.len (a, b)).mp run
  have emptyB : b.val = [] := by
    cases shape with
    | empty _ zero => rw [len] at zero; cases zero
    | whole => rfl
    | @split sv stop over hd tl view _ stopAt past _ _ _ =>
      exfalso
      have read : bRef.as_ref row.recv_buffer.storage =
          ok ((bufLaw vecTcpStorageLaws).view row.recv_buffer.storage) := by
        have read := (bufLaw vecTcpStorageLaws).as_ref row.recv_buffer.storage
        change ok row.recv_buffer.storage.slice = _ at read
        exact read
      rw [read] at view
      cases Result.ok_injective view
      rw [start, len] at stopAt
      obtain ⟨n, hn, hv⟩ := Library.ok_of_spec
        (Usize.add_spec (x := 0#usize) (y := 6#usize) (by scalar_tac))
      rw [hn] at stopAt
      have stopVal : stop.val = 6 := by
        rw [← Result.ok_injective stopAt]; simpa using hv
      apply past
      have lenVal := Slice.len_val ((bufLaw vecTcpStorageLaws).view row.recv_buffer.storage)
      have capVal := cap
      unfold Slice.length at capVal
      show stop.val ≤ (Slice.len _).val
      omega
  refine ⟨b, by simp [Slice.length, emptyB], ?_⟩
  rw [TcpEffect.ready_of_eq]
  unfold user.Conn.readable
  rw [run]
  have front : a = loopbackEchoPayload :=
    Slice.ext a loopbackEchoPayload (by rw [← held, ← joined, emptyB, List.append_nil])
  rw [front]

/-- The storage view of an owned ring is its vector. -/
theorem loopback_ring_view_length (rb : ring.Ring (alloc.vec.Vec U8)) :
    ((bufLaw vecTcpStorageLaws).view rb.storage).length = rb.storage.val.length := by
  have read := (bufLaw vecTcpStorageLaws).as_ref rb.storage
  change ok rb.storage.slice = ok ((bufLaw vecTcpStorageLaws).view rb.storage) at read
  rw [← Library.ok_inj read]
  rfl

#print axioms loopback_echo_one_connection
#print axioms loopback_echo_find_server
#print axioms loopback_echo_find_client
#print axioms loopback_echo_ready_of

end StackGlue.Poll
