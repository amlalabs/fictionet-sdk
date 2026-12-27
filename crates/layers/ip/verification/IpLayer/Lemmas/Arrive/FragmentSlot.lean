import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.V4.SlotFor4
import IpLayer.Top.LaterClock

/-! # The slot a fragment goes to, and what IP may do after it is found -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- What a fragment's step has when it looked for a slot at `eff`, the later of the call's time and
the host's clock: the table's own calls after that move IP as `moved` says. -/
theorem fragment_slot (laws : MemLaws mem) {ip1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {eff : U64}
    {key key' : reasm.Key} {timeout : U64} {i : Usize}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (pick : (if now > ip.host.now then (ok now : Result U64) else ok ip.host.now) = ok eff)
    (expire : Ip.expire_key mem ip key' eff = ok ip1)
    (time : timeout = slotTimeout ip1.host.config.reassembly_timeout_ms key.version)
    (slot : v4.slot_for mem ip1.reasm key eff timeout = ok (i, r)) {opens4 : Prop} (opens : key.version = .V4 → opens4) :
    ip1.host.now.val ≤ eff.val ∧ r.count = ip1.reasm.count ∧ i.val ≤ r.count.val ∧
      (i ≠ r.count → SlotOf mem r.slots i.val key.version) ∧
      ∀ {r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {learns : Prop},
        SlotsKept mem r.slots r'.slots →
        IpMoves mem now ip { ip1 with host := { ip1.host with now := eff }, reasm := r' } learns opens4 := by
  subst time
  have first := ip_expire_key_moves laws expire
  have value := IpLayerHost.later_clock_val pick
  have late := first.host.late
  have le : eff.val ≤ max ip.host.now.val now.val := by omega
  have clock : ip1.host.now.val ≤ eff.val := by omega
  have found := v4_slot_for_slots laws slot
  have within := found.within
  have count := found.count
  refine ⟨clock, count, count ▸ within, fun ne => found.used ?_, fun kept => ?_⟩
  · rw [← count]
    exact Nat.lt_of_le_of_ne (count ▸ within) fun same => ne (UScalar.eq_of_val_eq same)
  · exact first.of_found le rfl clock
      ((found.moves.imp opens).trans (kept.move _ eff eff) (Nat.le_refl _) (Nat.le_refl _))

end IpLayerMoves
