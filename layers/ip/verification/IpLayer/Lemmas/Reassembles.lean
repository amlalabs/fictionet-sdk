import FictionetLayerIp.Groups.memory_Limits
import FictionetLayerIp.Groups.memory_reassembly_data
import Library

/-! # `memory::emtu_r`, `memory::reassembly_data` and `memory::reassembles`

`emtu_r` is EMTU_R (RFC 1122 3.3.2): the larger of the MTU and 576 octets.
`reassembly_data` is the data of a datagram of EMTU_R octets with a 20-octet
header, rounded up to whole eight-octet blocks (RFC 791 3.2).
`reassembles` holds when the limits give at least one slot and the layout's
data room plus 20 header octets covers EMTU_R; `Ip::build` refuses limits
for which it does not. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassembles

/-- `emtu_r` is the `if` it is written as. -/
theorem emtu_r_eq (mtu : Usize) :
    memory.emtu_r mtu = if mtu > 576#usize then ok mtu else ok 576#usize := by
  unfold memory.emtu_r; rfl

/-- `emtu_r` answers the larger of the MTU and 576 octets. -/
theorem emtu_r_val (mtu : Usize) :
    ∃ e, memory.emtu_r mtu = ok e ∧ e.val = max mtu.val 576 := by
  rw [emtu_r_eq]
  by_cases h : mtu > 576#usize
  · refine ⟨mtu, by simp [h], ?_⟩
    have : 576 < mtu.val := by scalar_tac
    omega
  · refine ⟨576#usize, by simp [h], ?_⟩
    have : mtu.val ≤ 576 := by scalar_tac
    have h576 : (576#usize : Usize).val = 576 := rfl
    rw [h576]; omega

/-- `reassembly_data` answers the data octets of an `EMTU_R`-octet datagram with
a 20-octet header, rounded up to a multiple of 8. -/
theorem reassembly_data_val (mtu : Usize) (hmtu : mtu.val ≤ 65535) :
    ∃ d, memory.reassembly_data mtu = ok d ∧ d.val = (max mtu.val 576 - 20 + 7) / 8 * 8 := by
  obtain ⟨e, he, hev⟩ := emtu_r_val mtu
  have hhdr : v4.HEADER = 20#usize := by
    unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  unfold memory.reassembly_data
  rw [he, Std.bind_ok, hhdr]
  obtain ⟨i, hi, hiv, -⟩ := Library.ok_of_spec
    (UScalar.sub_spec (x := e) (y := 20#usize) (by scalar_tac))
  rw [hi, Std.bind_ok]
  obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec
    (core.num.Usize.div_ceil.spec_bounds i 8#usize (by scalar_tac))
  rw [hc, Std.bind_ok]
  have h8 : (8#usize : Usize).val = 8 := rfl
  have h20 : (20#usize : Usize).val = 20 := rfl
  rw [h8] at hcv
  rw [h20] at hiv
  obtain ⟨d, hd, hdv⟩ := Library.ok_of_spec
    (UScalar.mul_spec (x := c) (y := 8#usize) (by rw [h8]; scalar_tac))
  refine ⟨d, hd, ?_⟩
  rw [hdv, h8]
  omega

/-- A run of `reassembles` through its three calls answers whether there is a
slot and the data room plus the header covers `EMTU_R`. -/
theorem reassembles_of_layout {limits : memory.Limits} {mtu : Usize}
    {layout : memory.Layout} {dataPlusHdr e : Usize}
    (layoutCall : memory.layout limits = ok layout)
    (dataPlusHdrCall : layout.data_max + v4.HEADER = ok dataPlusHdr)
    (emtuCall : memory.emtu_r mtu = ok e) :
    memory.reassembles limits mtu = ok ((limits.slots != 0#usize) && (dataPlusHdr >= e)) := by
  unfold memory.reassembles
  rw [layoutCall, Std.bind_ok, dataPlusHdrCall, Std.bind_ok, emtuCall, Std.bind_ok]

/-- A run of `reassembles` that answered ran its three calls. -/
theorem reassembles_inv {limits : memory.Limits} {mtu : Usize} {b : Bool}
    (h : memory.reassembles limits mtu = ok b) :
    ∃ layout dataPlusHdr e, memory.layout limits = ok layout ∧
      layout.data_max + v4.HEADER = ok dataPlusHdr ∧ memory.emtu_r mtu = ok e ∧
      b = ((limits.slots != 0#usize) && (dataPlusHdr >= e)) := by
  unfold memory.reassembles at h
  obtain ⟨layout, hl, h⟩ := Library.bind_ok_inv h
  obtain ⟨dp, hdp, h⟩ := Library.bind_ok_inv h
  obtain ⟨e, he, h⟩ := Library.bind_ok_inv h
  exact ⟨layout, dp, e, hl, hdp, he, (Result.ok_injective h).symm⟩

/-- The answer of `reassembles` is the negation of `Ip::build`'s old refusal
`slots == 0 || data_max + HEADER < emtu_r`. -/
theorem reassembles_bool (slots dataPlusHdr e : Usize) :
    ((slots != 0#usize) && (dataPlusHdr >= e)) =
      !((decide (slots = 0#usize)) || (decide (dataPlusHdr < e))) := by
  by_cases h1 : slots = 0#usize
  · subst h1; simp
  · by_cases h2 : dataPlusHdr < e
    · have h3 : ¬ (dataPlusHdr ≥ e) := by scalar_tac
      simp [h1, h2, h3]
    · have h3 : dataPlusHdr ≥ e := by scalar_tac
      simp [h1, h2, h3]

end IpLayerReassembles
