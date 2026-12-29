import FictionetLayerIp.Groups.memory_data_answered
import FictionetLayerIp.Groups.memory_reply_bytes
import IpLayer.Effect.Constants
import IpLayer.Top.HeaderSizes
import Library

/-! # `memory::reply_bytes` and `memory::data_answered`, the one place proofs read them

An owed ICMP message has the place of the longest datagram a reassembly slot
puts back together: the data of the slot and the IPv6 header, 40 octets.
`data_answered` reads the same the other way: the data, in whole blocks of
eight octets, that each of the places of an arena answers. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

/-- `reply_bytes` answers the data and 40 octets, if a `usize` holds them. -/
theorem reply_bytes_val (data : Usize) (room : data.val + 40 ≤ Usize.max) :
    ∃ place, memory.reply_bytes data = ok place ∧ place.val = data.val + 40 := by
  have most : core.num.Usize.MAX.val = Usize.max := by simp [core.num.Usize.MAX]
  obtain ⟨least, leastRun, leastVal⟩ := Library.ok_of_spec
    (Usize.sub_spec (x := core.num.Usize.MAX) (y := 40#usize) (by scalar_tac))
  obtain ⟨place, placeRun, placeVal⟩ := Library.ok_of_spec (Usize.add_spec (x := data) (y := 40#usize) room)
  have fits : ¬ data > least := by scalar_tac
  unfold memory.reply_bytes
  rw [IpLayerTop.v6_header_eq]
  exact ⟨place, by simp only [leastRun, Std.bind_ok, fits, ↓reduceIte, placeRun], placeVal⟩

/-- The data octets each of the `places` message places of an arena of `arena` octets answers. -/
def dataAnswered (arena places : Nat) : Nat := (arena / places - 40) / 8 * 8

theorem dataAnswered_whole (arena places : Nat) : dataAnswered arena places % 8 = 0 := by unfold dataAnswered; omega

/-- `data_answered` always answers, and answers `dataAnswered`. -/
theorem data_answered_val (arena : Usize) {places : Usize} (some : places.val ≠ 0) :
    ∃ data, memory.data_answered arena places = ok data ∧ data.val = dataAnswered arena.val places.val := by
  obtain ⟨place, placeRun, placeVal⟩ := Library.ok_of_spec (Usize.div_spec (x := arena) (y := places) some)
  replace placeVal : place.val = arena.val / places.val := placeVal
  unfold memory.data_answered dataAnswered
  rw [IpLayerTop.v6_header_eq]
  simp only [show ¬ places = 0#usize from fun none_ => some (by simp [none_]), ↓reduceIte, placeRun, Std.bind_ok, ← placeVal]
  by_cases small : place ≤ 40#usize
  · have small' : place.val ≤ 40 := small
    exact ⟨0#usize, by simp only [small, ↓reduceIte], by simp; omega⟩
  · have big : 40 < place.val := by have : ¬ place.val ≤ 40 := small; omega
    obtain ⟨past, pastRun, pastVal⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := place) (y := 40#usize) (by scalar_tac))
    obtain ⟨blocks, blocksRun, blocksVal⟩ := Library.ok_of_spec
      (Usize.div_spec (x := past) (y := 8#usize) (by decide))
    replace pastVal : past.val = place.val - 40 := pastVal.1
    replace blocksVal : blocks.val = past.val / 8 := blocksVal
    obtain ⟨data, dataRun, dataVal⟩ := Library.ok_of_spec (Usize.mul_spec (x := blocks) (y := 8#usize)
      (by have := place.hBounds; scalar_tac))
    replace dataVal : data.val = blocks.val * 8 := dataVal
    exact ⟨data, by simp only [small, ↓reduceIte, pastRun, blocksRun, dataRun, Std.bind_ok],
      by rw [dataVal, blocksVal, pastVal]⟩

end IpEffect
