import IpWork.ExpiryActual
import IpWork.ReassemblyScans
import FictionetLayerIpCounted.Ip_expire_key

/-! # Work of the expiry before a fragment is taken

`Ip::expire_key` ends the reassembly of the fragment's key, or scans the whole table when the key has none. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- The work of ending one reassembly and of one scan that ends every expired one. -/
noncomputable def expiryBound (n count v4 r4 g4 v6 r6 slots : Nat) : Nat :=
  maintenanceHostBound n v4 r4 g4 v6 r6 +
  (1 + fictionet_core.Counted.layer.call_time.cost +
    count * (1 + reasm.Reassembly.expired.cost +
      (40 + n + count + maintenanceHostBound n v4 r4 g4 v6 r6))) +
  (count + 1) * roomForAnswerBound slots

theorem Ip.expire_key_actual_work
  (self : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key)
  (now : Std.U64) (N : Nat)
    (hRead : ∀ a bytes, mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref a =
      ok bytes → bytes.length ≤ N)
    (hMut : ∀ a bytes back, mem.coreconvertAsMutSelf_ReassemblySliceU8Inst.as_mut a =
      ok (bytes, back) → bytes.length ≤ N)
    (waits : icmp.Icmp.Waits mem self.host.icmp) :
    Bounded (Ip.expire_key mem self key now)
      (70 + N + 4 * self.reasm.count.val +
        expiryBound N self.reasm.count.val self.host.v4_len.val
          self.host.routes4_len.val self.host.groups4_len.val self.host.v6_len.val
          self.host.routes6_len.val self.host.icmp.count.val) := by
  have hEnd := fun j => Ip.end_slot_actual_work mem self j now N (hRead _) (hMut _) waits
  have hAll := Ip.expire_actual_work mem self now N (fun _ => True) (fun a _ => hRead a)
    (fun a _ => hMut a) (fun _ _ _ _ _ _ _ => trivial) trivial waits
  unfold expiryBound
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at hEnd hAll ⊢
  unfold Ip.expire_key
  bound_done_split

end fictionet_layer_ip.Counted
