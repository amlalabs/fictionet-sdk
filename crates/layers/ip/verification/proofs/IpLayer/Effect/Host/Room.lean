import FictionetLayerIp.Groups.Host_room_for_answer
import FictionetLayerIp.Groups.icmp_Icmp_waiting
import Library

/-! # `Host::room_for_answer` and `Icmp::waiting`: the places of the ICMP messages

Replies, and errors about packets, take the first `most` places. Those past them are for the Time Exceeded
of reassemblies. An answer needs a place (`Host::place_for_answer`) and then room for its octets. -/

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

/-- A reply has a place when the ring is not full, or no longer is once its outgrown heads are gone. -/
theorem place_for_answer_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Host.place_for_answer mem host now = (do
      let settled ← if host.icmp.len >= host.icmp.most then Host.settle_owed mem host now else ok host
      ok (decide (settled.icmp.len < settled.icmp.most), settled)) := by
  unfold Host.place_for_answer
  have least (settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
      (¬ settled.icmp.len >= settled.icmp.most) = (settled.icmp.len < settled.icmp.most) := propext not_le
  simp only [is_full_eq, bind_ok, decide_eq_true_eq, least]

theorem place_for_answer_free {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (free : host.icmp.len < host.icmp.most) :
    Host.place_for_answer mem host now = ok (true, host) := by
  rw [place_for_answer_eq, ite_eq_right (not_le.mpr free), bind_ok, decide_eq_true free]

theorem place_for_answer_full {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host settled : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (full : host.icmp.len >= host.icmp.most)
    (settles : Host.settle_owed mem host now = ok settled) :
    Host.place_for_answer mem host now = ok (decide (settled.icmp.len < settled.icmp.most), settled) := by
  rw [place_for_answer_eq, ite_eq_left full, settles, bind_ok]

/-- An answer of `len` octets has room when it has a place and the ring has room for the octets, beside those it keeps. -/
theorem room_for_answer_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (len : Usize) :
    Host.room_for_answer mem host now len = (do
      let (place, placed) ← Host.place_for_answer mem host now
      if place then do
        let (room, ring) ← icmp.Icmp.make_room mem placed.icmp placed.icmp.kept len
        ok (room, { placed with icmp := ring })
      else ok (false, placed)) := rfl

/-- An answer with a place asks for its octets. -/
theorem room_for_answer_placed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host placed : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (runs : Host.place_for_answer mem host now = ok (true, placed))
    (len : Usize) :
    Host.room_for_answer mem host now len = (do
      let (room, ring) ← icmp.Icmp.make_room mem placed.icmp placed.icmp.kept len
      ok (room, { placed with icmp := ring })) := by
  simp only [room_for_answer_eq, runs, bind_ok, Std.uncurry_apply_pair, ↓reduceIte]

/-- One without a place has no room. -/
theorem room_for_answer_unplaced {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host placed : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} (runs : Host.place_for_answer mem host now = ok (false, placed))
    (len : Usize) : Host.room_for_answer mem host now len = ok (false, placed) := by
  simp only [room_for_answer_eq, runs, bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]

/-- An answer with a place and its octets free takes nothing from the memory. -/
theorem room_for_answer_free {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {len : Usize} (free : host.icmp.len < host.icmp.most)
    (room : icmp.Icmp.has_room mem host.icmp host.icmp.kept len = ok true) :
    Host.room_for_answer mem host now len = ok (true, host) := by
  simp only [room_for_answer_placed (place_for_answer_free free), icmp.Icmp.make_room, room, ↓reduceIte, bind_ok, Std.uncurry_apply_pair]

end IpEffect
