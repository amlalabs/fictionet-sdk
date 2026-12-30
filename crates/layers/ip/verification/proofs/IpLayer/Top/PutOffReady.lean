import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.PutOff
import IpLayer.Top.Ready

/-! # With no message ready, IP waits with the first one it owes -/

open Aeneas Aeneas.Std Result fictionet_layer_ip Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64}

theorem put_off_of_not_ready {f : StackBoundary.Frame} {more : List StackBoundary.Frame}
    (owes : IpLayerQueue.Owes mem s.host.icmp (f :: more)) (quiet : Ip.ready mem s now = ok false)
    (named : ¬ PutOffUnnamed s) (early : max (callNow now).val s.host.now.val < U64.max)
    (before : t.val ≤ max (callNow now).val s.host.now.val) : PutOff s t f.nextHop := by
  obtain ⟨_, read, -, first⟩ := IpLayerQueue.front_spec mem s.host.icmp _ owes
  obtain ⟨unit, rfl, -, hop, -⟩ := first f more rfl
  have waits := (IpEffect.not_ready_iff read).mp quiet unit rfl
  unfold IpLayerExpire.FrontWaits at waits
  cases kept : s.retry with
  | none =>
    simp only [kept] at waits
    refine (named ⟨kept, fun cleared => ?_⟩).elim
    rw [cleared, IpLayerReassemble.u64_max_val] at waits
    exact early.ne waits.symm
  | some held =>
    obtain ⟨to_, retry⟩ := held
    simp only [kept] at waits
    exact ⟨to_, retry, kept, waits.1.trans hop, by rintro a rfl; exact before.trans_lt waits.2⟩

end IpLayerTop
