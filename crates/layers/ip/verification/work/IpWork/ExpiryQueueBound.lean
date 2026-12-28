import IpWork.TimeoutQueueBound
import IpWork.ExpiryQueueFrame

/-! # The ICMP queue stays within its configured slots during expiry -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem run_ite_result {α : Type _} {p : Prop} [Decidable p]
    {yes no : C α} {out : α} {cost : Nat}
    (run : (if p then yes else no).run = ok (out, cost)) :
    yes.run = ok (out, cost) ∨ no.run = ok (out, cost) := by
  split at run
  · exact .inl run
  · exact .inr run

theorem Ip.end_slot_keeps_queue_capacity
    {self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ now cost}
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val)
    (run : (Ip.end_slot mem self at_ now).run = ok (out, cost)) :
    out.host.icmp.count = self.host.icmp.count ∧
      out.host.icmp.len.val ≤ self.host.icmp.count.val := by
  unfold Ip.end_slot at run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨time, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨clock, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨slot, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨ended, _, _, hostRun, run, -⟩ := Counted.run_bind_inv_explicit run
  run_walk run
  rw [(Counted.run_pure_value_ok run).1]
  change ended.icmp.count = self.host.icmp.count ∧ ended.icmp.len.val ≤ self.host.icmp.count.val
  rcases run_ite_result hostRun with report | unchanged
  · cases version : slot.key.version
    · simp only [version] at report
      exact v4.timed_out_keeps_capacity (mem := mem) (host := { self.host with now := clock })
        (out := ended) (gathered := self.reasm) (at_ := at_) (now := time) fits report
    · simp only [version] at report
      exact v6.timed_out_keeps_capacity (mem := mem) (host := { self.host with now := clock })
        (out := ended) (gathered := self.reasm) (at_ := at_) (now := time) fits report
  · rw [(Counted.run_pure_value_ok unchanged).1]
    exact ⟨rfl, fits⟩

end fictionet_layer_ip.Counted
