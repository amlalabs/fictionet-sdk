import StackProofs.Top.Glue.PollUdpColdWildcardManySizePop

/-! # No failed lookup at a head means a sound report slot

A wildcard at the head has no lookup of the ordinary run, so a failed head is
always an ordinary packet. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManySizeFailed

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSizeQf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- With no failed lookup at a head, no queued packet waits to be reported. -/
theorem ColdWildcardManyBody.slotSound {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyBody mem c s q ups n tagged tracked refusal)
    (noneFailed : ∀ i sock, i.val < n.val → (uRowsSizeQf mem).row s.rows i = ok (some sock) →
      sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) : q.ReportSlotSound := by
  intro _ packet hMem
  rw [← b.queueMap] at hMem
  obtain ⟨⟨i, p⟩, he, rfl⟩ := List.mem_map.mp hMem
  obtain ⟨inside, sock, hRow⟩ := b.tagPresent _ he
  have hIn : p ∈ pendingAtRow i tagged := List.mem_filterMap.mpr ⟨(i, p), he, by simp⟩
  have tails := b.tailsReady i p
  cases hFirst : coldWildcardAt tracked i 0 with
  | true => rw [tails (by rw [hFirst]; exact hIn)]; rfl
  | false =>
    rw [hFirst] at tails
    have hLen : sock.tx.len ≠ 0#usize := fun h => by
      obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside hRow).tx
      have hNil : es = [] := List.eq_nil_of_length_eq_zero (by rw [← queue.view.len, h]; rfl)
      subst hNil
      have := queue.ordinary
      rw [List.forall₂_nil_left_iff.mp this] at hIn
      cases hIn
    have head := b.heads i sock inside hRow hLen
    rw [ite_eq_right (by simp [hFirst])] at head
    obtain ⟨p₀, hHead, status⟩ := head
    cases hPend : pendingAtRow i tagged with
    | nil => rw [hPend] at hIn; cases hIn
    | cons p₁ ps =>
      rw [hPend] at hHead hIn tails
      obtain rfl := Option.some.inj hHead
      rcases List.mem_cons.mp hIn with rfl | hTail
      · have hWait := noneFailed i sock inside hRow hLen
        dsimp only
        generalize sock.wait_v6 = w at status hWait
        generalize p.resolution = r at status
        cases status with
        | failed _ => exact (hWait rfl).elim
        | _ => rfl
      · rw [tails (by simpa using hTail)]; rfl

end ColdWildcardManySizeFailed

#print axioms ColdWildcardManyBody.slotSound

end StackGlue.Poll
