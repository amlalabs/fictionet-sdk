import StackProofs.Effect.AddTcp

/-! # `add_tcp` of a table whose rows keep their memory

Such a table does not grow. `add_tcp` names the first free row whose buffers have the sizes a new socket asks for, or it
refuses and leaves the table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr} {buffers : sockets.layout.TcpBuffers}

private theorem add_eq (keeps : tcp.AT_OPEN = ok false) (ts : sockets.tcp.TcpSockets TM TE B G C O) :
    sockets.tcp.TcpSockets.add tcp ts buffers = (do
      let found ← sockets.tcp.TcpSockets.free_row tcp ts ⟨buffers.receive_bytes, buffers.send_bytes⟩
      match found with
      | none => ok (.Err (), ts)
      | some at_ => sockets.tcp.TcpSockets.name tcp ts at_) := by
  simp only [sockets.tcp.TcpSockets.add, sockets.layout.TcpBuffers.sizes, keeps, Std.bind_ok, Bool.false_eq_true, ↓reduceIte,
    Std.bind_assoc]
  exact congrArg (sockets.tcp.TcpSockets.free_row tcp ts _ >>= ·) (funext fun found => by cases found <;> rfl)

/-- The first free row, where its buffers have the sizes a new socket asks for, is the one that `add_tcp` names. -/
theorem add_tcp_first (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (keeps : tcp.AT_OPEN = ok false) {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {rows at_ count : Usize} {row generation : U32} {tag : U64} {entries : Slice sockets.TcpEntry} {back}
    {old : sockets.TcpEntry} (counted : sockets.tcp.TcpSockets.rows tcp ss.tcp = ok rows) (inside : at_.val < rows.val)
    (exact_ : sockets.tcp.TcpSockets.buffer_sizes tcp ss.tcp at_ =
      ok ⟨buffers.receive_bytes, buffers.send_bytes⟩)
    (small : buffers.receive_bytes.val + buffers.send_bytes.val < Usize.max)
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok entries)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut ss.tcp.entries = ok (entries, back))
    (used : ∀ i : Usize, i.val < at_.val → ∃ e, entries[i]? = some e ∧ e.state ≠ .Free)
    (was : entries[at_]? = some old) (free : old.state = .Free) (width : sockets.row_u32 at_ = ok (some row))
    (grown : old.generation + 1#u32 = ok generation) (tagged : sockets.tag_of ss.tcp.set generation = ok tag)
    (more : ss.tcp.count + 1#usize = ok count) :
    sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Ok ⟨tag, row⟩, { ss with
      tcp := { ss.tcp with entries := back (entries.set_opt at_ (some (newTcpEntry generation tag))), count } }) := by
  have looked : sockets.tcp.TcpSockets.free_row tcp ss.tcp ⟨buffers.receive_bytes, buffers.send_bytes⟩ =
      ok (some at_) := by
    refine tcpSockets_free_row_first counted inside (fun i _ => tcpSockets_buffer_sizes_returns laws i) exact_ small
      (fun i before => ?_) ?_
    · obtain ⟨yes, looked, whether⟩ := tcpSockets_free_iff (at_ := i) read
      obtain ⟨_, here, state⟩ := used i before
      refine looked.trans (congrArg ok (Bool.eq_false_iff.mpr fun is => ?_))
      obtain ⟨_, again, isFree, -⟩ := whether.mp is
      cases here.symm.trans again
      exact state isFree
    · obtain ⟨yes, looked, whether⟩ := tcpSockets_free_iff (at_ := at_) read
      refine looked.trans (congrArg ok (whether.mpr ⟨_, was, free, ?_⟩))
      have : generation.val = old.generation.val + 1 := Library.add_val grown
      have : generation.val < 2 ^ 32 := generation.hBounds
      show old.generation.val < 2 ^ 32 - 1
      omega
  refine add_tcp_iff.mpr ⟨?_, rfl⟩
  simp only [add_eq keeps, looked, sockets.tcp.TcpSockets.name, lent, core.slice.Slice.get_mut, was, width, grown,
    tagged, more, Std.bind_ok, uncurry_apply_pair]
  rfl

/-- Without a row for the socket nothing changes. -/
theorem add_tcp_none (keeps : tcp.AT_OPEN = ok false) {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (looked : sockets.tcp.TcpSockets.free_row tcp ss.tcp ⟨buffers.receive_bytes, buffers.send_bytes⟩ =
      ok none) : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Err (), ss) := by
  refine add_tcp_iff.mpr ⟨?_, rfl⟩
  rw [add_eq keeps, looked, Std.bind_ok]

/-- With no free entry nothing changes. -/
theorem add_tcp_full (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (keeps : tcp.AT_OPEN = ok false) {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {es : Slice sockets.TcpEntry} {rows : Usize}
    (read : tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref ss.tcp.entries = ok es)
    (counted : sockets.tcp.TcpSockets.rows tcp ss.tcp = ok rows)
    (busy : ∀ i : Usize, i.val < rows.val → ∃ e, es[i]? = some e ∧ e.state ≠ sockets.Use.Free) :
    sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Err (), ss) := by
  obtain ⟨found, looked, suits⟩ := tcpSockets_free_row_spec laws counted read
    ⟨buffers.receive_bytes, buffers.send_bytes⟩
  cases found with
  | none => exact add_tcp_none keeps looked
  | some at_ =>
    obtain ⟨_, again, inside⟩ := suits.inside
    cases Library.ok_inj (counted.symm.trans again)
    obtain ⟨_, free, whether⟩ := tcpSockets_free_iff (at_ := at_) read
    obtain ⟨_, there, isFree, -⟩ := whether.mp (Library.ok_inj (free.symm.trans suits.free))
    obtain ⟨_, here, used⟩ := busy at_ inside
    cases here.symm.trans there
    exact absurd isFree used

/-- A handle that such a table answers took a free row of it. -/
theorem add_tcp_took (laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (entriesLaw : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (keeps : tcp.AT_OPEN = ok false) {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {rows : Usize}
    (counted : sockets.tcp.TcpSockets.rows tcp ss.tcp = ok rows) {h : sockets.TcpHandle}
    (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (.Ok h, after)) :
    after = { ss with tcp := { ss.tcp with entries := after.tcp.entries, count := after.tcp.count } } ∧
      ∃ entries final old generation, TcpRowTaken tcp ss.tcp after.tcp h entries final old generation := by
  obtain ⟨add, set⟩ := add_tcp_iff.mp run
  rw [add_eq keeps] at add
  obtain ⟨found, looked, add⟩ := Library.bind_ok_inv add
  cases found with
  | none => cases (Library.ok_pair_inj add).1
  | some at_ =>
    obtain ⟨entries, read, named⟩ := tcpSockets_name_ran entriesLaw add
    obtain ⟨_, again, suits⟩ := tcpSockets_free_row_spec laws counted read ⟨buffers.receive_bytes, _⟩
    cases Library.ok_inj (looked.symm.trans again)
    obtain ⟨-, is, taken⟩ := named.taken read suits.free rfl
    exact ⟨set.trans (by rw [← is]), entries, taken⟩

/-- `add_tcp` of such a table reads only TCP's rows, the entries and how many are in use. -/
theorem add_tcp_congr (keeps : tcp.AT_OPEN = ok false) {ss other : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {answer after} (rows : other.tcp.host.rows = ss.tcp.host.rows) (entries : other.tcp.entries = ss.tcp.entries)
    (count : other.tcp.count = ss.tcp.count) (set : other.tcp.set = ss.tcp.set)
    (run : sockets.SocketSet.add_tcp tcp udp ss buffers = ok (answer, after)) :
    sockets.SocketSet.add_tcp tcp udp other buffers = ok (answer, { other with
      tcp := { other.tcp with entries := after.tcp.entries, count := after.tcp.count } }) := by
  refine add_tcp_iff.mpr ⟨?_, rfl⟩
  have run := (add_tcp_iff.mp run).1
  rw [add_eq keeps] at run ⊢
  obtain ⟨found, looked, run⟩ := Library.bind_ok_inv run
  rw [← tcpSockets_free_row_congr rows entries] at looked
  rw [looked, Std.bind_ok]
  cases found with
  | none =>
    obtain ⟨rfl, is⟩ := Library.ok_pair_inj run
    rw [← is, ← entries, ← count]
  | some at_ =>
    unfold sockets.tcp.TcpSockets.name at run ⊢
    rw [entries, count, set]
    obtain ⟨⟨es, back⟩, lent, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨was, put⟩, borrowed, run⟩ := Library.bind_ok_inv run
    obtain ⟨row, width, run⟩ := Library.bind_ok_inv run
    simp only [lent, borrowed, width, Std.bind_ok, uncurry_apply_pair]
    cases was with
    | none => obtain ⟨rfl, is⟩ := Library.ok_pair_inj run; rw [← is, ← count, ← set]
    | some =>
      cases row with
      | none => obtain ⟨rfl, is⟩ := Library.ok_pair_inj run; rw [← is, ← count, ← set]
      | some =>
        obtain ⟨_, grown, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, tagged, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, more, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, is⟩ := Library.ok_pair_inj run
        simp only [grown, tagged, more, Std.bind_ok, ← is, set]

end StackEffect
