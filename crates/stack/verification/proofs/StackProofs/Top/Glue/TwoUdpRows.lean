import UdpLayer.Top.BusyRow
import UdpLayer.Top.OnlySend

/-! # A UDP table of two sockets -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The table `rows` holds the two sockets `a` and `b`. -/
structure TwoUdpRows (rows : R) (a b : Socket M P) : Prop where
  count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok 2#usize
  first : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows 0#usize = ok (some a)
  second : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows 1#usize = ok (some b)

variable {mem} {a b : Socket M P}

private theorem zero_or_one {i : Usize} (inside : i.val < (2#usize : Usize).val) : i = 0#usize ∨ i = 1#usize := by
  have small : i.val < 2 := inside
  rcases (by omega : i.val = 0 ∨ i.val = 1) with zero | one
  · exact .inl (UScalar.eq_of_val_eq zero)
  · exact .inr (UScalar.eq_of_val_eq one)

namespace TwoUdpRows

/-- With two empty send queues there is nothing to send. -/
theorem none_queued {rows : R} (two : TwoUdpRows mem rows a b) (emptyA : a.tx.len = 0#usize) (emptyB : b.tx.len = 0#usize) :
    NoneQueued mem rows 2#usize := by
  intro i sock inside read
  rcases zero_or_one inside with rfl | rfl
  · obtain rfl := Option.some.inj (Library.ok_inj (two.first.symm.trans read)); exact emptyA
  · obtain rfl := Option.some.inj (Library.ok_inj (two.second.symm.trans read)); exact emptyB

/-- The one datagram of the first socket is the only one to send. -/
theorem only_send {s : Udp X M P R AD} (two : TwoUdpRows mem s.rows a b) {m : Meta} {met : Slice Meta} {pay : Slice U8}
    (view : UdpQueue.View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      a.tx [m] met pay)
    (free : a.waiting = 0#usize) (emptyB : b.tx.len = 0#usize) (unowed : s.send_error = none)
    (awake : s.deferred_at = core.num.U64.MAX) : OnlySend mem s 2#usize 0#usize a m met pay where
  count := two.count
  inside := by decide
  row := two.first
  view := view
  free := free
  others := fun j other inside apart read => by
    obtain rfl := (zero_or_one inside).resolve_left apart
    obtain rfl := Option.some.inj (Library.ok_inj (two.second.symm.trans read))
    exact emptyB
  unowed := unowed
  awake := awake

/-- The table after a change of the first socket. -/
theorem first_changed {s s' : Udp X M P R AD} {new : Socket M P} (two : TwoUdpRows mem s.rows a b)
    (row : OneRow mem s s' 0#usize a new) : TwoUdpRows mem s'.rows new b :=
  ⟨row.count.trans two.count, row.written, (row.other _ (by decide)).trans two.second⟩

end TwoUdpRows

/-- A list of two is its two items. -/
theorem two_items {α : Type} {l : List α} {a b : α} (length : l.length = 2) (first : l[0]? = some a)
    (second : l[1]? = some b) : l = [a, b] := by
  match l, length with
  | [x, y], _ => cases first; cases second; rfl

end StackGlue.Poll
