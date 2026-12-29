import FictionetLayerIp.Groups.memory_reply_bytes
import IpLayer.Effect.Constants
import IpLayer.Top.HeaderSizes
import Library

/-! # `memory::reply_bytes`, the one place proofs read it

An owed ICMP message has the place of the longest datagram a reassembly slot
puts back together: the data of the slot and the IPv6 header, 40 octets. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- `reply_bytes` answers the data and 40 octets, or `usize::MAX` when a `usize` does not hold them. -/
theorem reply_bytes_sat (data : Usize) :
    ∃ place, memory.reply_bytes data = ok place ∧ place.val = min (data.val + 40) Usize.max := by
  have most : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  obtain ⟨least, leastRun, leastVal⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := core.num.Usize.MAX) (y := 40#usize) (by scalar_tac))
  unfold memory.reply_bytes
  rw [IpLayerTop.v6_header_eq, leastRun, Std.bind_ok]
  by_cases over : data > least
  · exact ⟨_, by simp only [over, ↓reduceIte]; rfl, by scalar_tac⟩
  · obtain ⟨place, placeRun, placeVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := data) (y := 40#usize) (by scalar_tac))
    exact ⟨place, by simp only [over, ↓reduceIte, placeRun], by scalar_tac⟩

/-- `reply_bytes` answers the data and 40 octets, if a `usize` holds them. -/
theorem reply_bytes_val (data : Usize) (room : data.val + 40 ≤ Usize.max) :
    ∃ place, memory.reply_bytes data = ok place ∧ place.val = data.val + 40 := by
  obtain ⟨place, run, value⟩ := reply_bytes_sat data
  exact ⟨place, run, value.trans (Nat.min_eq_left room)⟩

end IpEffect
