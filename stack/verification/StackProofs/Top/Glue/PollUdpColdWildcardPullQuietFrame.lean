import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect

/-! # Frame for the pull steps that keep every queue's length

Sender selection, deferral, and a row's source recheck write rows back without
changing a socket's binding, receive queue, or queue length.
`ColdWildcardBody.with_rows` carries the wildcard body over any such write; the
caller gives only the rows' own queues. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardPullQuietFrame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `s1` has `s0`'s binding, receive queue, resolution wait, and queue length. -/
structure UdpSocketKept (s0 s1 : Socket U P) : Prop where
  binding : SameSocket s1 s0
  rx : s1.rx = s0.rx
  wait : s1.wait_v6 = s0.wait_v6
  len : s1.tx.len = s0.tx.len

theorem UdpSocketKept.refl (s : Socket U P) : UdpSocketKept s s :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem UdpSocketKept.deferral (s : Socket U P) (d : Bool) : UdpSocketKept s { s with deferred := d } :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Each place holds a socket as before, and that socket is kept. -/
def UdpRowsKept (mem : memory.Memory UM U P Rows Addr) (n : Usize) (rows rows' : Rows) : Prop :=
  ∀ i, i.val < n.val →
    ((uRowsPf mem).row rows i = ok none → (uRowsPf mem).row rows' i = ok none) ∧
    ∀ s0, (uRowsPf mem).row rows i = ok (some s0) →
      ∃ s1, (uRowsPf mem).row rows' i = ok (some s1) ∧ UdpSocketKept s0 s1

theorem UdpRowsKept.back {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsPf mem))
    {n i : Usize} {rows rows' : Rows} (kept : UdpRowsKept mem n rows rows') (hi : i.val < n.val) :
    ((uRowsPf mem).row rows' i = ok none → (uRowsPf mem).row rows i = ok none) ∧
    ∀ s1, (uRowsPf mem).row rows' i = ok (some s1) →
      ∃ s0, (uRowsPf mem).row rows i = ok (some s0) ∧ UdpSocketKept s0 s1 := by
  obtain ⟨o, _, acc⟩ := laws.law.agree rows i
  cases o with
  | none =>
    refine ⟨fun _ => acc.row, fun s1 h1 => ?_⟩
    rw [(kept i hi).1 acc.row] at h1; cases Library.ok_inj h1
  | some s0 =>
    obtain ⟨s1, hs1, k⟩ := (kept i hi).2 s0 acc.row
    refine ⟨fun h => ?_, fun s1' h1 => ?_⟩
    · rw [hs1] at h; cases Library.ok_inj h
    · obtain rfl := Option.some.inj (Library.ok_inj (hs1.symm.trans h1))
      exact ⟨s0, acc.row, k⟩

end ColdWildcardPullQuietFrame

end StackGlue.Poll
