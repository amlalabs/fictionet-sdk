import FictionetLayerIpCounted.Ip_expire_loop
import FictionetLayerIpCounted.Ip_expire_key
import CoreProofs.Lemmas.Loop.For
import IpWork.ExpiryFrame
import IpWork.ReportKept

/-! # What ending reassemblies leaves

Each reassembly that ends adds one message at most, and no slot goes away. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {cost n : Nat}

/-- The host is kept, with at most `n` more messages, and the slots stay. -/
structure IpKept (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (n : Nat) (ip out : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Prop where
  slots : out.reasm.count = ip.reasm.count
  host : HostKept mem n ip.host out.host

theorem IpKept.refl : IpKept mem 0 ip ip := ⟨rfl, .refl⟩

theorem IpKept.mono {m : Nat} (kept : IpKept mem m ip out) (more : m ≤ n) : IpKept mem n ip out :=
  ⟨kept.slots, kept.host.mono more⟩

seal v4.timed_out v6.timed_out in
theorem Ip.end_slot_kept {at_ : Usize} (run : (Ip.end_slot mem ip at_ now).run = ok (out, cost)) : IpKept mem 1 ip out := by
  refine ⟨Ip.end_slot_count mem ip at_ now run, ?_⟩
  unfold Ip.end_slot at run
  run_walk run
  rw [(Counted.run_pure_value_ok run).1]
  rcases run_ite_result (by assumption) with ended | idle
  · split at ended
    · same_sizes v4.timed_out_kept ended
    · same_sizes v6.timed_out_kept ended
  · rw [(Counted.run_pure_value_ok idle).1]
    exact ⟨.refl, Nat.le_succ _, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Ip.expire_loop_kept {j : Usize} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {bytes : Re} {slots : Sl} {count : Usize}
    {rest} (run : (Ip.expire_loop mem ip now j).run = ok ((host, bytes, slots, count, rest), cost)) :
    count = ip.reasm.count ∧ HostKept mem (ip.reasm.count.val - j.val) ip.host host := by
  generalize hk : ip.reasm.count.val - j.val = k
  induction k using Nat.strong_induction_on generalizing ip j cost with
  | _ k ih =>
    subst hk
    rw [Ip.expire_loop] at run
    split at run
    · obtain ⟨next, onward, value⟩ := Loop.loopIndex_next j ip.reasm.count (by scalar_tac)
      obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
      obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
      obtain ⟨mid, _, _, step, run, -⟩ := Counted.run_bind_inv_explicit run
      obtain ⟨_, _, _, at_, run, -⟩ := Counted.run_bind_inv_explicit run
      cases Library.ok_inj (onward.symm.trans (Counted.run_lift_ok at_))
      obtain ⟨same, kept⟩ : IpKept mem 1 ip mid := by
        rcases run_ite_result step with ended | idle
        · exact Ip.end_slot_kept ended
        · rw [(Counted.run_pure_value_ok idle).1]; exact .mono .refl (Nat.zero_le 1)
      obtain ⟨still, later⟩ := ih _ (by rw [same]; scalar_tac) run rfl
      rw [same] at later
      exact ⟨still.trans same, (kept.trans later).mono (by scalar_tac)⟩
    · have value := (Counted.run_pure_value_ok run).1
      simp only [Prod.mk.injEq] at value
      obtain ⟨rfl, -, -, rfl, -⟩ := value
      exact ⟨rfl, .mono .refl (Nat.zero_le _)⟩

theorem Ip.expire_kept (run : (Ip.expire mem ip now).run = ok (out, cost)) : IpKept mem ip.reasm.count.val ip out := by
  unfold Ip.expire at run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨_, _, _, -, run, -⟩ := Counted.run_bind_inv_explicit run
  obtain ⟨⟨_, _, _, _, _⟩, _, _, loop, run, -⟩ := Counted.run_bind_inv_explicit run
  rw [(Counted.run_pure_value_ok run).1]
  exact ⟨(Ip.expire_loop_kept loop).1, (Ip.expire_loop_kept loop).2⟩

theorem Ip.expire_key_kept {key} (run : (Ip.expire_key mem ip key now).run = ok (out, cost)) :
    IpKept mem (ip.reasm.count.val + 1) ip out := by
  unfold Ip.expire_key at run
  run_walk run
  all_goals first
    | exact (Ip.end_slot_kept run).mono (Nat.le_add_left _ _)
    | exact (Ip.expire_kept run).mono (Nat.le_succ _)
    | rw [(Counted.run_pure_value_ok run).1]; exact .mono .refl (Nat.zero_le _)

end fictionet_layer_ip.Counted
