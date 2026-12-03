import TcpLayerArrive

/-! # Small facts about the output plan

`data_mss_le`: `Conn::data_mss` (the octets of text one segment carries,
after the room SACK blocks take) is at most Eff.snd.MSS, `agreed.send_mss`.
`max64_val`: `seq::max64` is the larger of its two positions. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem data_mss_cold_le (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss_cold iR iM eR eM c = ok dm) : dm.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss_cold at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact Nat.le_refl _
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨extra, _, h⟩ := bind_ok_inv h
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (sub0_spec c.incarnation.agreed.send_mss extra)
    rw [h] at hz; obtain rfl := ok_inj hz; omega

theorem data_mss_le (c : conn.Conn B E) (dm : U64)
    (h : output.Conn.data_mss iR iM eR eM c = ok dm) : dm.val ≤ c.incarnation.agreed.send_mss.val := by
  unfold output.Conn.data_mss at h
  simp only [lift, bind_ok] at h
  split at h
  · obtain rfl := ok_inj h; exact Nat.le_refl _
  · exact data_mss_cold_le iR iM eR eM c dm h

theorem max64_val (a b v : U64) (h : seq.max64 a b = ok v) : v.val = max a.val b.val := by
  unfold seq.max64 at h
  split at h
  · rename_i hlt
    have : a.val < b.val := hlt
    rw [← ok_inj h]; omega
  · rename_i hge
    have : ¬ a.val < b.val := hge
    rw [← ok_inj h]; omega

end plan

end TcpLayerSegmentOut
