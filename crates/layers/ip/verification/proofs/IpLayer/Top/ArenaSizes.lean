import CoreProofs.Effect.Sizes.SatMulUsize
import FictionetLayerIp.Groups.reasm_reassembly_bytes
import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import IpLayer.Lemmas.Reassembles
import IpLayer.Top.DataIn

/-! # How long the reassembly octets of a host are

`packetData mtu`: the data octets of the longest datagram a host of an MTU puts back together, in whole blocks of eight.
`slotsBytes data`: the octets of the reassembly for such data: four slots, and a place of the same size for a packet that
stays inside the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

/-- The data octets of a datagram as long as the MTU, or 576 octets (RFC 1122 section 3.3.2), after a header of 20; or of
an IPv6 packet of 1500 octets where IPv6 runs (RFC 8200 section 5); in whole blocks of eight. -/
def packetData (mtu : Nat) : Nat := (max (max mtu 576 - 20) (if mtu < 1280 then 0 else 1460) + 7) / 8 * 8

/-- `reassembly_data` always answers, and answers `packetData`. -/
theorem reassembly_data_answers (mtu : Usize) : ∃ data, memory.reassembly_data mtu = ok data ∧ data.val = packetData mtu.val :=
  IpLayerReassembles.reassembly_data_val mtu

/-- The octets of four slots and of the place for a packet that stays inside the host: each has a head of 128, the data, and
a bit for each eight octets of data. -/
def slotsBytes (data : Nat) : Nat := 5 * (128 + data + (data + 7) / 8)

/-- `reassembly_bytes` always answers: `slotsBytes`, or `usize::MAX` when a `usize` does not hold them. -/
theorem reassembly_bytes_answers (data : Usize) :
    ∃ octets, reasm.reassembly_bytes data = ok octets ∧ octets.val = min (slotsBytes data.val) Usize.max := by
  obtain ⟨slot, slotRun, slotVal⟩ := IpLayerReassemble.slot_bytes_sat data
  unfold reasm.reassembly_bytes
  obtain ⟨places, added, five⟩ := IpLayerWire.ok_of_spec (UScalar.add_spec (x := 4#usize) (y := 1#usize) (by scalar_tac))
  rw [IpEffect.reasm_SLOTS_eq, added, Std.bind_ok, slotRun, Std.bind_ok, CoreEffect.sat_mul_usize_eq]
  refine ⟨_, rfl, ?_⟩
  rw [CoreEffect.satMul_val, five, slotVal, slotsBytes, IpLayerReassemble.slotBytesNat, IpLayerReassemble.ceilDiv8]
  simp
  omega

/-- Such octets hold datagrams with that data, or of 65,536 octets. -/
theorem dataIn_slotsBytes {data : Nat} (whole : data % 8 = 0) : IpEffect.dataIn (slotsBytes data) = min data 65536 := by
  unfold IpEffect.dataIn slotsBytes
  omega

end IpLayerTop
