import StackProofs.Lemmas.StackStorageSliceVec
import Library
import UdpLayer.Effect.SocketReceivePort

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev OwnedUdp := sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
    (alloc.vec.Vec Meta) (alloc.vec.Vec U8) (alloc.vec.Vec Row) UdpAddresses
private abbrev mem := vecUdpMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

theorem owned_udp_read_row (s : OwnedUdp) (n : Usize) (row : Row)
    (read : s.udp.rows.slice.val[n.val]? = some row) :
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.udp.rows n = ok (some row) := by
  simp only [vecUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.row,
    alloc.vec.Vec.Insts.CoreConvertAsRefSlice, alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
  change ok s.udp.rows.slice.val[n.val]? = _
  rw [read]

theorem udp_two_rows_wildcard_overlap {UM U P Rows Addr : Type}
    (memory : memory.Memory UM U P Rows Addr) {s : Udp UM U P Rows Addr}
    {first second : Socket U P} {port : U16}
    (cnt : memory.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok 2#usize)
    (readFirst : memory.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows 0#usize = ok (some first))
    (readSecond : memory.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows 1#usize = ok (some second))
    (free : second.port = 0#u16)
    (wild : first.address = none ∧ first.remote = none ∨ first.port = 0#u16) :
    Udp.port_overlaps memory s ⟨none, port, none⟩ =
      ok (decide (first.port ≠ 0#u16 ∧ first.port = port)) := by
  let req : fictionet_interface_datagrams_with_ports.BindRequest := ⟨none, port, none⟩
  have atEnd : Udp.port_overlaps_loop memory s.rows req 2#usize 2#usize = ok false := by
    rw [Udp.port_overlaps_loop]
    simp
  have tail : Udp.port_overlaps_loop memory s.rows req 2#usize 1#usize = ok false := by
    rw [Udp.port_overlaps_loop]
    simp only [show (1#usize : Usize) < 2#usize by decide, ↓reduceIte, readSecond, Std.bind_ok, free,
      bne_self_eq_false, Bool.false_eq_true]
    have add : 1#usize + 1#usize = ok 2#usize := by
      obtain ⟨value, add, _⟩ := Library.ok_of_spec
        (Usize.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
      have exactVal : value = 2#usize := by scalar_tac
      rwa [exactVal] at add
    exact thenOk add atEnd
  change Udp.port_overlaps memory s req = _
  unfold Udp.port_overlaps
  apply thenOk cnt
  rw [Udp.port_overlaps_loop]
  simp only [show (0#usize : Usize) < 2#usize by decide, ↓reduceIte, readFirst, Std.bind_ok]
  have next : (do
      let n ← (0#usize : Usize) + 1#usize
      Udp.port_overlaps_loop memory s.rows req 2#usize n) = ok false := by
    have add : 0#usize + 1#usize = ok 1#usize := by
      obtain ⟨value, add, _⟩ := Library.ok_of_spec
        (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
      have exactVal : value = 1#usize := by scalar_tac
      rwa [exactVal] at add
    exact thenOk add tail
  by_cases unbound : first.port = 0#u16
  · simp only [unbound, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
      false_and, decide_false]
    exact next
  · obtain ⟨address, remote⟩ := wild.resolve_right unbound
    have bound : (first.port != 0#u16) = true := by simp [unbound]
    simp only [bound, ↓reduceIte]
    have receive := UdpEffect.socket_receive_port_eq memory.coreconvertAsRefSelf_MetaSliceMetaInst
      memory.coreconvertAsMutSelf_MetaSliceMetaInst memory.coreconvertAsRefSelf_PayloadSliceU8Inst
      memory.coreconvertAsMutSelf_PayloadSliceU8Inst first
    rw [address, remote] at receive
    apply thenOk receive
    have result : overlaps (UdpBuild.receivePort first.port (address := none) (remote := none)) req =
        ok (decide (first.port = port)) := by
      simp [overlaps, port_family, req]
    apply thenOk result
    by_cases equal : first.port = port
    · have nonzero : port ≠ 0#u16 := equal ▸ unbound
      simp [equal, nonzero]
    · simpa only [equal, decide_false, Bool.false_eq_true, ↓reduceIte, and_false] using next

theorem owned_udp_two_rows_wildcard_overlap (s : OwnedUdp) (first second : Row) (port : U16)
    (values : s.udp.rows.slice.val = [first, second]) (free : second.port = 0#u16)
    (wild : first.address = none ∧ first.remote = none ∨ first.port = 0#u16) :
    Udp.port_overlaps mem s.udp ⟨none, port, none⟩ =
      ok (decide (first.port ≠ 0#u16 ∧ first.port = port)) := by
  have count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.udp.rows = ok 2#usize := by
    simp only [vecUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
      alloc.vec.Vec.Insts.CoreConvertAsRefSlice, alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok]
    change ok (Slice.len s.udp.rows.slice) = _
    congr 1
    apply UScalar.eq_of_val_eq
    change s.udp.rows.slice.val.length = 2
    rw [values]
    rfl
  exact udp_two_rows_wildcard_overlap mem count
    (owned_udp_read_row s 0#usize first (by rw [values]; rfl))
    (owned_udp_read_row s 1#usize second (by rw [values]; rfl)) free wild

#print axioms udp_two_rows_wildcard_overlap
#print axioms owned_udp_read_row
#print axioms owned_udp_two_rows_wildcard_overlap

end StackGlue.Poll
