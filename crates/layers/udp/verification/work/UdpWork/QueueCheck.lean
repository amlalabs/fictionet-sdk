import FictionetLayerUdpCounted.group4
import FictionetLayerUdpCounted.Socket_receive_port
import UdpWork.Holds
import CoreProofs.Lemmas.Loop.For
import FictionetLayerUdpCounted.Queue_check_sources_loop
import FictionetLayerUdpCounted.check
import FictionetLayerUdpCounted.holds
import FictionetLayerUdpCounted.Socket_bind
import FictionetLayerUdpCounted.Socket_check_source

/-! # The work of checking a queue's sources

`Queue.check_sources` looks each queued datagram's source up in the host's
address lists: at most `A + 12` steps for each of its `len` entries, `A`
bounding the lists. `Socket.check_source` does that for its send queue and
looks its own address up. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace fictionet_layer_udp.Counted

theorem Queue.check_sources_loop_rounds_le {M : Type _} {T2 : Type _}
    (coreconvertAsRefMSliceMetaInst : core.convert.AsRef M (Slice Meta))
    (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M (Slice Meta)) (memoryAddressListInst :
    memory.AddressList T2) (t : M) (i : Std.Usize) (i1 : Std.Usize) (source4 : Std.U32) (source6 :
    Std.U128) (addresses : T2) (entries : Std.Usize) (seen : Std.Usize) {A : Nat}
    (hA4 : ∀ s, memoryAddressListInst.ipv4 addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryAddressListInst.ipv6 addresses = ok s → (Slice.len s).val ≤ A) :
    Bounded (Queue.check_sources_loop coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        memoryAddressListInst t i i1 source4 source6 addresses entries seen) ((i1.val - seen.val) *
        (A + 12)) := by
  generalize hk : i1.val - seen.val = k
  induction k using Nat.strong_induction_on generalizing t seen with
  | _ k ih =>
  subst hk
  rw [Queue.check_sources_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next seen i1 (by scalar_tac)
    have hstep := Counted.mul_step (A + 12) hnxtv (by scalar_tac : seen.val < i1.val)
    have IH : ∀ t, Bounded (Queue.check_sources_loop coreconvertAsRefMSliceMetaInst
        coreconvertAsMutMSliceMetaInst memoryAddressListInst t i i1 source4 source6 addresses
        entries nxt) ((i1.val - nxt.val) * (A + 12)) :=
      fun t => ih _ (by scalar_tac) t nxt rfl
    clear ih
    bound_done
  · bound_done

theorem Queue.check_sources.work_le {M : Type _} {P : Type _} {T2 : Type _}
    (coreconvertAsRefMSliceMetaInst : core.convert.AsRef M (Slice Meta))
    (coreconvertAsMutMSliceMetaInst : core.convert.AsMut M (Slice Meta))
    (coreconvertAsRefPSliceU8Inst : core.convert.AsRef P (Slice Std.U8))
    (coreconvertAsMutPSliceU8Inst : core.convert.AsMut P (Slice Std.U8)) (memoryAddressListInst :
    memory.AddressList T2) (self : Queue M P) (source4 : Std.U32) (source6 : Std.U128) (addresses :
    T2) {A E : Nat}
    (hA4 : ∀ s, memoryAddressListInst.ipv4 addresses = ok s → (Slice.len s).val ≤ A)
    (hA6 : ∀ s, memoryAddressListInst.ipv6 addresses = ok s → (Slice.len s).val ≤ A)
    (hE : self.len.val ≤ E) :
    Bounded (Queue.check_sources coreconvertAsRefMSliceMetaInst coreconvertAsMutMSliceMetaInst
        coreconvertAsRefPSliceU8Inst coreconvertAsMutPSliceU8Inst memoryAddressListInst self
        source4 source6 addresses) (E * (A + 12) + 2) := by
  have hm := Nat.mul_le_mul_right (A + 12) hE
  have h0 : (0#usize : Usize).val = 0 := by simp
  unfold Queue.check_sources
  bound_walk
  all_goals simp only [h0, Nat.sub_zero, Nat.add_zero] at *
  all_goals scalar_tac

end fictionet_layer_udp.Counted

counted_work fictionet_layer_udp.Counted.Socket.check_source {A E : Nat}
  (hA4 : ∀ s, memoryAddressListInst.ipv4 addresses = ok s → (Slice.len s).val ≤ A)
  (hA6 : ∀ s, memoryAddressListInst.ipv6 addresses = ok s → (Slice.len s).val ≤ A)
  (hE : self.tx.len.val ≤ E)
