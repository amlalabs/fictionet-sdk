import FictionetLayerIp.Groups.Host_room_for_answer
import FictionetLayerIp.Groups.icmp_Icmp_waiting
import Library

/-! # `Host::room_for_answer` and `Icmp::waiting`: the places of the ICMP messages

Replies, and errors about packets, take the first `most` places. Those past them are for the Time Exceeded
of reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem is_full_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    icmp.Icmp.is_full mem ring = ok (decide (ring.len >= ring.most)) := rfl

/-- How many messages wait past the places of the replies. -/
theorem waiting_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    ∃ n : Usize, icmp.Icmp.waiting mem ring = ok n ∧ n.val = ring.len.val - ring.most.val :=
  ⟨_, rfl, Library.usize_saturating_sub_val _ _⟩

/-- A reply has room when the ring is not full, or no longer is once its outgrown heads are gone. -/
theorem room_for_answer_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Host.room_for_answer mem host now = (do
      let settled ← if host.icmp.len >= host.icmp.most then Host.settle_owed mem host now else ok host
      ok (decide (settled.icmp.len < settled.icmp.most), settled)) := by
  unfold Host.room_for_answer
  have least (settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
      (¬ settled.icmp.len >= settled.icmp.most) = (settled.icmp.len < settled.icmp.most) := propext not_le
  simp only [is_full_eq, bind_ok, decide_eq_true_eq, least]

theorem room_for_answer_free {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (free : host.icmp.len < host.icmp.most) :
    Host.room_for_answer mem host now = ok (true, host) := by
  rw [room_for_answer_eq, ite_eq_right (not_le.mpr free), bind_ok, decide_eq_true free]

theorem room_for_answer_full {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (full : host.icmp.len >= host.icmp.most)
    (settles : Host.settle_owed mem host now = ok settled) :
    Host.room_for_answer mem host now = ok (decide (settled.icmp.len < settled.icmp.most), settled) := by
  rw [room_for_answer_eq, ite_eq_left full, settles, bind_ok]

end IpEffect
