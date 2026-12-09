import FictionetLayerTcp.Groups.cookie_EPOCH_MS
import FictionetLayerTcp.Groups.cookie_MSS_BITS
import FictionetLayerTcp.Groups.cookie_MSS_V4
import FictionetLayerTcp.Groups.cookie_MSS_V6
import Library

/-! # The constants of `cookie.rs`: the epoch, the MSS bits and the two MSS tables

Each constant has its value as the translation writes it (`C_eq`) and, where
proofs compare it, as a number (`C_val`). The epoch division and the cookie's
120 s life are stated once here (`epoch_eq`, `life_eq`), since both
`CookieCodec::issue`, `CookieCodec::validate` and `Tcp::cookie_of` read them.
These are the only proofs that unfold the constants. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem cookie.EPOCH_MS_eq : cookie.EPOCH_MS = 60000#u64 := by unfold cookie.EPOCH_MS; rfl

theorem cookie.EPOCH_MS_val : cookie.EPOCH_MS.val = 60000 := by rw [cookie.EPOCH_MS_eq]; rfl

theorem cookie.MSS_BITS_eq : cookie.MSS_BITS = 2#u32 := by unfold cookie.MSS_BITS; rfl

/-- `MSS_MASK`, `(1 << MSS_BITS) - 1`, is `3`. -/
theorem cookie.MSS_MASK_eq : cookie.MSS_MASK = ok 3#u32 := by
  unfold cookie.MSS_MASK cookie.MSS_BITS
  have shifted : (1#u32 <<< 2#u32 : Result U32) = ok 4#u32 := by
    simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft]; rfl
  rw [shifted, bind_ok]
  exact (Library.sub_iff _ _ _).mpr (by simp)

/-- The IPv4 MSS table: 536, 1300, 1440, 1460. -/
theorem cookie.MSS_V4_val : cookie.MSS_V4.val = [536#u16, 1300#u16, 1440#u16, 1460#u16] := by
  unfold cookie.MSS_V4; rfl

/-- The IPv6 MSS table: 1220, 1420, 1440, 8940. -/
theorem cookie.MSS_V6_val : cookie.MSS_V6.val = [1220#u16, 1420#u16, 1440#u16, 8940#u16] := by
  unfold cookie.MSS_V6; rfl

end fictionet_layer_tcp

namespace TcpEffect.Cookie

open fictionet_layer_tcp

/-- The 60 s epoch `now` falls in: `now / EPOCH_MS`. -/
def epochOf (now : U64) : U64 := ⟨BitVec.udiv now.bv (60000#u64).bv⟩

/-- The epoch division always answers `epochOf now`. -/
theorem epoch_eq (now : U64) : now / cookie.EPOCH_MS = ok (epochOf now) := by
  unfold cookie.EPOCH_MS epochOf
  show UScalar.div _ _ = _
  simp only [UScalar.div]; rfl

theorem epochOf_val (now : U64) : (epochOf now).val = now.val / 60000 := by
  obtain ⟨z, run, value⟩ := UScalar.div_spec now (y := cookie.EPOCH_MS) (by rw [cookie.EPOCH_MS_val]; omega)
  rw [epoch_eq] at run
  cases Library.ok_inj run
  rw [value, cookie.EPOCH_MS_val]

/-- A cookie's life, `2 * EPOCH_MS`, is 120,000 ms. -/
theorem life_eq : 2#u64 * cookie.EPOCH_MS = ok 120000#u64 := by unfold cookie.EPOCH_MS; rfl

end TcpEffect.Cookie
