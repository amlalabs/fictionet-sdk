import StackProofs.Effect.Sockets.UdpSettle
import UdpLayer.Top.SocketSizes

/-! # Which queues a row has when sockets left their rows or got one

Where rows take their queues at an open, a row that a socket left has none, and the row of a new socket has those asked for.
Every other row has the ones it had, and elsewhere every row does. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackGlue.Poll UdpLayerTop
open UdpLayerSim (HasSizes QueuesFit QueueSlices SameMemory)
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackEffect

variable {UM UE U P Rows Addr : Type} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- Both queues of `row` have the size `sizes`. -/
def UdpHasQueues (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P) (sizes : QueueSizes) : Prop :=
  HasSizes (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst
    ⟨row.rx, row.tx⟩ sizes.entries.val sizes.payload_bytes.val

variable {row next : Socket U P} {sizes : QueueSizes}

theorem UdpHasQueues.of_fits {half : Nat} {slices : QueueSlices}
    (fits : QueuesFit (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
      (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row sizes.entries.val sizes.payload_bytes.val half slices) :
    UdpHasQueues udp row sizes := HasSizes.of_fits fits

/-- The receive queue of `row` has the size `sizes`. -/
def UdpRowHolds (udp : sockets.UdpMemory UM UE U P Rows Addr) (row : Socket U P) (sizes : QueueSizes) : Prop :=
  Queue.sizes (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
    (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
    row.rx = ok sizes

theorem UdpHasQueues.holds (has : UdpHasQueues udp row sizes) : UdpRowHolds udp row sizes := HasSizes.receive has

/-- `queue_sizes` reads the receive queue of the row. -/
theorem udpQueueSizes_iff {host : Udp UM U P Rows Addr} {slot : Usize} :
    Udp.queue_sizes (udpMemOf udp) host slot = ok (some sizes) ↔
      ∃ row, (udpRowsOf udp).row host.rows slot = ok (some row) ∧ UdpRowHolds udp row sizes :=
  UdpLayerSim.queue_sizes_iff

/-- `queue_sizes` reads them. -/
theorem UdpHasQueues.read (has : UdpHasQueues udp row sizes) {host : Udp UM U P Rows Addr} {slot : Usize}
    (there : (udpRowsOf udp).row host.rows slot = ok (some row)) :
    Udp.queue_sizes (udpMemOf udp) host slot = ok (some sizes) :=
  udpQueueSizes_iff.mpr ⟨row, there, has.holds⟩

/-- Every row but the one at `new_` has the queues it had, or none where rows take their queues at an open. -/
def UdpQueuesLeft (udp : sockets.UdpMemory UM UE U P Rows Addr) (new_ : Option Usize) (before after : Rows) : Prop :=
  ∀ i next, (udpRowsOf udp).row after i = ok (some next) → new_ ≠ some i →
    (∃ old, (udpRowsOf udp).row before i = ok (some old) ∧ SameMemory (udpMemOf udp) old next) ∨
      udp.AT_OPEN = ok true ∧ UdpHasQueues udp next .NONE

theorem UdpQueuesLeft.refl (new_ : Option Usize) (rows : Rows) : UdpQueuesLeft udp new_ rows rows :=
  fun _ next read _ => .inl ⟨next, read, .refl _⟩

theorem UdpQueuesLeft.trans {new_ : Option Usize} {a b c : Rows} (first : UdpQueuesLeft udp none a b)
    (second : UdpQueuesLeft udp new_ b c) : UdpQueuesLeft udp new_ a c := fun i next read other => by
  rcases second i next read other with ⟨mid, was, same_⟩ | none_
  · rcases first i mid was nofun with ⟨old, was, before⟩ | ⟨gives, none_⟩
    · exact .inl ⟨old, was, before.trans same_⟩
    · exact .inr ⟨gives, none_.same_ same_⟩
  · exact .inr none_

/-- One row was offered queues. -/
theorem _root_.UdpLayerTop.TableRefit.left {at_ : Usize} {done : Bool} {before after : Udp UM U P Rows Addr}
    (refit : TableRefit (udpMemOf udp) sizes at_ done before after) :
    UdpQueuesLeft udp (if done then some at_ else none) before.rows after.rows := fun i next read other => by
  refine .inl ⟨next, ?_, .refl _⟩
  by_cases is : i = at_
  · subst is
    cases done with
    | false => exact refit.here.symm.trans read
    | true => exact absurd rfl other
  · exact (refit.others i is).symm.trans read

theorem UdpRowSettled.left {at_ : Usize} {before after : Udp UM U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (settled : UdpRowSettled udp at_ before after) : UdpQueuesLeft udp none before.rows after.rows := by
  intro i next read _
  by_cases is : i = at_
  · subst is
    cases settled with
    | keeps _ _ _ _ here =>
      obtain ⟨old, _, was, -⟩ := rows.1 before.rows i
      cases old with
      | none => cases Library.ok_inj ((here _ was).symm.trans read)
      | some old =>
        cases Library.ok_inj ((here _ was).symm.trans read)
        exact .inl ⟨old, was, {}⟩
    | @gives done gives refit =>
      cases done with
      | false => exact refit.left i next read nofun
      | true =>
        obtain ⟨_, _, _, now, did⟩ := refit.here
        cases Library.ok_inj (now.symm.trans read)
        exact .inr ⟨gives, .of_fits did.queues.choose_spec⟩
  · exact .inl ⟨next, (settled.others is).symm.trans read, .refl _⟩

/-- Where rows take their queues at an open, a row that a closed socket left has none. -/
theorem UdpRowSettled.bare {at_ : Usize} {before after : Udp UM U P Rows Addr} (gives : udp.AT_OPEN = ok true)
    (settled : UdpRowSettled udp at_ before after) (was : (udpRowsOf udp).row before.rows at_ = ok (some row))
    (unbound : row.port = 0#u16) (idle : row.tx.len = 0#usize)
    (now : (udpRowsOf udp).row after.rows at_ = ok (some next)) : UdpHasQueues udp next .NONE := by
  cases settled with
  | keeps keeps => exact nomatch Library.ok_inj (keeps.symm.trans gives)
  | @gives done _ refit bound =>
    cases done with
    | false => exact ((bound rfl row was).elim (· unbound) (· idle)).elim
    | true =>
      obtain ⟨_, _, _, again, did⟩ := refit.here
      cases Library.ok_inj (again.symm.trans now)
      exact .of_fits did.queues.choose_spec

end StackEffect
