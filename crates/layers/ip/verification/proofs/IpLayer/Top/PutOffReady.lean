import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.PutOff
import IpLayer.Top.WakeAfterCalls

/-! # With no message ready, IP waits with the first one it owes -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire Machines
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now t : U64}

theorem WaitsAfter.put_off (waits : WaitsAfter mem s q now) {f : StackBoundary.Frame} {more : List StackBoundary.Frame}
    (owes : IpLayerQueue.Owes mem s.host.icmp (f :: more)) (quiet : IpEffect.ipReady s now = false)
    (named : ¬ PutOffUnnamed s) (early : max (callNow now).val s.host.now.val < U64.max)
    (before : t.val ≤ max (callNow now).val s.host.now.val) : PutOff s t f.nextHop := by
  obtain ⟨_, read, -, first⟩ := IpLayerQueue.front_spec mem s.host.icmp _ owes
  obtain ⟨unit, rfl, -, hop, -⟩ := first f more rfl
  have some_ : s.host.icmp.len.val ≠ 0 := mt owes.nil_iff.mpr nofun
  cases kept : s.retry with
  | none =>
    refine (named ⟨kept, fun cleared => ?_⟩).elim
    have off := ((IpEffect.of_ipReady_false quiet).resolve_left some_).resolve_left (by simp [kept])
    rw [cleared, IpLayerReassemble.u64_max_val] at off
    exact early.ne off.symm
  | some held =>
    obtain ⟨to_, retry⟩ := held
    obtain ⟨same, pending⟩ := waits.retry unit to_ retry read kept
    exact ⟨to_, retry, kept, same.trans hop, by rintro a rfl; exact before.trans_lt pending⟩

end IpLayerTop
