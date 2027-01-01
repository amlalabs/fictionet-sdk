import IpWork.ExpiryQueueBound
import IpWork.ExpirySizes

/-! # The queue capacity after ending expired reassemblies -/

open Aeneas Aeneas.Std Result Counted
set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem Ip.expire_loop_keeps_queue_capacity
    {self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {j : Usize}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {bytes : Re} {slots : Sl}
    {count : Usize}
    {rest : Usize × Usize × U64 × U64 × (Option (fictionet_core.addresses.Address ×
      fictionet_core.layer.Retry)) × U128} {cost : Nat}
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val)
    (run : (Ip.expire_loop mem self now j).run = ok ((host, bytes, slots, count, rest), cost)) :
    host.icmp.count = self.host.icmp.count ∧ host.icmp.len.val ≤ self.host.icmp.count.val := by
  generalize hk : self.reasm.count.val - j.val = k
  induction k using Nat.strong_induction_on generalizing self j cost with
  | _ k ih =>
    subst hk
    rw [Ip.expire_loop] at run
    split at run
    · rename_i more
      obtain ⟨next, nextRun, nextVal⟩ := Loop.loopIndex_next j self.reasm.count (by scalar_tac)
      obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
      obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
      obtain ⟨mid, _, _, stepRun, run, -⟩ := Counted.run_bind_inv_explicit run
      obtain ⟨at_, _, _, atRun, run, -⟩ := Counted.run_bind_inv_explicit run
      have pos := Counted.run_lift_ok atRun
      rw [nextRun, Result.ok.injEq] at pos
      subst pos
      have step : mid.reasm.count = self.reasm.count ∧
          mid.host.icmp.count = self.host.icmp.count ∧
          mid.host.icmp.len.val ≤ self.host.icmp.count.val := by
        split at stepRun
        · exact ⟨Ip.end_slot_count mem self j now stepRun,
            Ip.end_slot_keeps_queue_capacity fits stepRun⟩
        · rw [(Counted.run_pure_value_ok stepRun).1]
          exact ⟨rfl, rfl, fits⟩
      obtain ⟨reasmCount, ringCount, length⟩ := step
      have midFits : mid.host.icmp.len.val ≤ mid.host.icmp.count.val := by
        rw [ringCount]
        exact length
      obtain ⟨finalCount, finalLen⟩ :=
        ih (mid.reasm.count.val - next.val) (by rw [reasmCount]; scalar_tac)
          midFits run rfl
      exact ⟨finalCount.trans ringCount, by simpa only [ringCount] using finalLen⟩
    · have value := (Counted.run_pure_value_ok run).1
      simp only [Prod.mk.injEq] at value
      obtain ⟨rfl, -, -, -, -⟩ := value
      exact ⟨rfl, fits⟩

theorem Ip.expire_keeps_queue_capacity
    {self out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now cost}
    (fits : self.host.icmp.len.val ≤ self.host.icmp.count.val)
    (run : (Ip.expire mem self now).run = ok (out, cost)) :
    out.host.icmp.count = self.host.icmp.count ∧
      out.host.icmp.len.val ≤ self.host.icmp.count.val := by
  unfold Ip.expire at run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨⟨_, _, _, _, _⟩, _, _, loop, run, -⟩ := Counted.run_bind_inv_explicit run
  rw [(Counted.run_pure_value_ok run).1]
  exact Ip.expire_loop_keeps_queue_capacity fits loop

end fictionet_layer_ip.Counted
