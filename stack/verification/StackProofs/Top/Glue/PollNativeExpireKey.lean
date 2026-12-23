import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollIpPrepareIdleLeaves
import IpLayer.Lemmas.Expire

/-! The native expiry before a fragment when nothing but the fragment's own reassembly can be due. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerReassemble
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
  {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)} {eff : U64}

/-- An expiry ends nothing while every reassembly is before its deadline. -/
theorem ip_expire_none_due (inv : ReasmInv mem cfg s.reasm qr)
    (late : ∀ e ∈ qr, eff.val < e.2.deadline) : Ip.expire mem s eff = ok s := by
  refine ip_expire_fixed_of_unexpired fun j inside => ?_
  have judged : (Machines.callNow eff).val ≤ eff.val := by rw [Machines.callNow_val]; exact Nat.min_le_left _ _
  obtain ⟨_, _, _, due, post⟩ := reasm_expired_spec mem cfg s.reasm qr j (Machines.callNow eff) inv inside
  cases due with
  | false => exact post.ok_eq
  | true =>
    obtain ⟨r, entry⟩ := post.on_expired rfl
    exact absurd entry.past_timeout (Nat.not_le_of_lt (Nat.lt_of_le_of_lt judged (late _ entry.mem)))

theorem reasm_find_absent (inv : ReasmInv mem cfg s.reasm qr) {key : reasm.Key} (canonical : KeyCanonical key)
    (absent : ∀ r, (keyOf key, r) ∉ qr) : reasm.Reassembly.find mem s.reasm key = ok s.reasm.count := by
  obtain ⟨_, _, idx, post⟩ := reasm_find_spec mem cfg s.reasm qr key inv canonical
  have last : idx = s.reasm.count := UScalar.eq_of_val_eq <| Nat.le_antisymm post.le_count <| Nat.le_of_not_lt fun inside => by
    obtain ⟨r, found⟩ := post.found_at inside
    exact absent r found.mem
  rw [← last]; exact post.ok_eq

/-- With no reassembly of `key` and none past its deadline, the expiry before a fragment changes nothing. -/
theorem ip_expire_key_none_due (inv : ReasmInv mem cfg s.reasm qr)
    (late : ∀ e ∈ qr, eff.val < e.2.deadline) {key : reasm.Key}
    (absent : reasm.Reassembly.find mem s.reasm key = ok s.reasm.count) : Ip.expire_key mem s key eff = ok s := by
  rw [ip_expire_key_run mem s key eff _ absent, ite_eq_left rfl]
  exact ip_expire_none_due inv late

#print axioms ip_expire_none_due
#print axioms ip_expire_key_none_due

end StackGlue.Poll
