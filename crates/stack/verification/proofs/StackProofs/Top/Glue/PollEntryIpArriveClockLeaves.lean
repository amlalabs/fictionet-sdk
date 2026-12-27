import StackProofs.Top.Glue.PollEntryIpConfigClockLeaves
import StackProofs.Lemmas.Driven.IpMemory
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Top.Arrive.Clock
import FictionetLayerIp.Groups.v6_arrive

/-! What the expiry of a key runs, and IP's clock over an arrival, against a bound. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section ExpireKey

open fictionet_layer_ip

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The branches `Ip.expire_key` takes, by the slot its search gives. Every proof of the stack about it reads this. -/
theorem ip_expire_key_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (eff : U64) :
    Ip.expire_key mem s key eff = (do
      let idx ← reasm.Reassembly.find mem s.reasm key
      if idx = s.reasm.count then Ip.expire mem s eff
      else
        let b ← reasm.Reassembly.expired mem s.reasm idx eff
        if b then Ip.end_slot mem s idx eff else ok s) := by
  unfold Ip.expire_key; rfl

theorem ip_expire_key_run
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (eff : U64) (idx : Usize) (hfind : reasm.Reassembly.find mem s.reasm key = ok idx) :
    Ip.expire_key mem s key eff =
      if idx = s.reasm.count then Ip.expire mem s eff
      else (do
        let b ← reasm.Reassembly.expired mem s.reasm idx eff
        if b then Ip.end_slot mem s idx eff else ok s) := by
  rw [ip_expire_key_eq, hfind, bind_ok]

/-- What a run of `Ip::expire_key` was: the end of every reassembly that is due, nothing, or the end of one. -/
theorem ip_expire_key_cases
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {key : reasm.Key} {now : U64} (ran : Ip.expire_key mem s key now = ok s') :
    Ip.expire mem s now = ok s' ∨ s' = s ∨ ∃ i, Ip.end_slot mem s i now = ok s' := by
  rw [ip_expire_key_eq] at ran
  obtain ⟨idx, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact .inl ran
  · obtain ⟨b, _, ran⟩ := Library.bind_ok_inv ran
    cases b with
    | false => exact .inr (.inl (Result.ok_injective ran).symm)
    | true => exact .inr (.inr ⟨idx, ran⟩)

/-- A change `f` of the host that `Ip::expire` and `Ip::end_slot` carry along, `Ip::expire_key` carries along. -/
theorem ip_expire_key_carries
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (f : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key) (now : U64)
    (table : (f s).reasm = s.reasm)
    (expire : Ip.expire mem (f s) now = Std.bind (Ip.expire mem s now) fun r => ok (f r))
    (end_slot : ∀ i, Ip.end_slot mem (f s) i now = Std.bind (Ip.end_slot mem s i now) fun r => ok (f r)) :
    Ip.expire_key mem (f s) key now = Std.bind (Ip.expire_key mem s key now) fun r => ok (f r) := by
  simp only [ip_expire_key_eq, table, Std.bind_assoc]
  congr 1; funext idx
  split_ifs
  · exact expire
  · simp only [Std.bind_assoc]
    congr 1; funext b
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    | true => simpa only [↓reduceIte] using end_slot idx

end ExpireKey

theorem ip_arrive_clock_le {R MB : Usize}
    {ip ip' : StackEffect.StackIp R MB} {now bound : U64}
    {below : fictionet_interface_packets.ToIp (Slice U8)} {a}
    (ha : (StackDriven.Prepare.ipTakes R MB).arrive ip now below = ok (a, ip'))
    (hcur : ip.host.now.val ≤ bound.val) (hnow : now.val ≤ bound.val) :
    ip'.host.now.val ≤ bound.val := by
  have := (IpLayerTop.arrive_clock StackDriven.ipMem_laws ha).2
  omega

end StackGlue.Poll
