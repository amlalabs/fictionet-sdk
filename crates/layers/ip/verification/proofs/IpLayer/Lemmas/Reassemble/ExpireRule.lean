import CallTime
import FictionetLayerIp.Groups.Ip_expire_loop
import IpLayer.Lemmas.Wire

/-! # `Ip::expire`, slot by slot

`expire_rule`: what one slot keeps holds after the call. The proofs with and without static routes use it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open Machines (call_time_eq callNow)
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `Ip::expire` ends the reassembly of each slot in turn, when it is due at the later of its time and IP's clock. What holds before the first slot and is kept
by each one holds after the last. -/
theorem expire_rule {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {holds : Nat → Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (start : holds 0 s)
    {clock : U64} (is : clock.val = max (callNow now).val s.host.now.val)
    (slot : ∀ (i : Usize) s, i.val < s.reasm.count.val → holds i.val s → ∃ s',
      (do let due ← reasm.Reassembly.expired mem s.reasm i clock
          if due then Ip.end_slot mem s i clock else ok s) = ok s' ∧
        s'.reasm.count = s.reasm.count ∧ holds (i.val + 1) s') :
    ∃ s', Ip.expire mem s now = ok s' ∧ holds s'.reasm.count.val s' := by
  have loop (left : Nat) : ∀ (i : Usize) s, i.val + left = s.reasm.count.val → holds i.val s → ∃ s',
      Ip.expire_loop mem s clock i = ok (s'.host, s'.reasm.memory, s'.reasm.slots, s'.reasm.count,
        s'.reasm.data_max, s'.reasm.holding, s'.reasm.earliest, s'.deferred_at, s'.retry, s'.failed_v6) ∧
      holds s'.reasm.count.val s' := by
    induction left with
    | zero =>
      intro i s all before
      refine ⟨s, ?_, by rwa [← all]⟩
      rw [Ip.expire_loop, ite_eq_right (show ¬ i < s.reasm.count from Nat.not_lt.mpr (by omega))]
    | succ left ih =>
      intro i s all before
      have below : i.val < s.reasm.count.val := by omega
      obtain ⟨s1, ran, count, after⟩ := slot i s below before
      obtain ⟨due, read, ended⟩ := Library.bind_ok_inv ran
      obtain ⟨next, add, value⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have value : next.val = i.val + 1 := value
      obtain ⟨s', rest, last⟩ := ih next s1 (by rw [count]; omega) (by rwa [value])
      refine ⟨s', ?_, last⟩
      rw [Ip.expire_loop, ite_eq_left (show i < s.reasm.count from below), read, bind_ok, ended, bind_ok, add, bind_ok, rest]
  obtain ⟨s', ran, last⟩ := loop s.reasm.count.val 0#usize s (by simp) start
  refine ⟨s', ?_, last⟩
  have same : core.cmp.impls.OrdU64.max (callNow now) s.host.now = clock :=
    UScalar.eq_of_val_eq (by rw [core.cmp.impls.OrdU64.max_val, is])
  rw [Ip.expire, call_time_eq, bind_ok, lift, bind_ok, same, ran, bind_ok]
  rfl

end IpLayerReassemble
