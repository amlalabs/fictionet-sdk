import FictionetLayerTcp.Groups.cookie_mss_table
import TcpLayer.Effect.Cookie.Constants

/-! # `cookie::mss_table`, the one place proofs read it

`mss_table` answers the four peer MSS values a cookie's two MSS bits can name
for the address family of `network` (`tableOf`): 536, 1300, 1440 and 1460 for
IPv4 (`tableOf_v4`), 1220, 1420, 1440 and 8940 for IPv6 (`tableOf_v6`).

`mss_table_eq` states the call. It is the only proof that unfolds
`cookie.mss_table`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Cookie

/-- The MSS table of the address family of `network`. -/
def tableOf : fictionet_proto_tcp.segment.Network → Array U16 4#usize
  | .V4 _ _ => cookie.MSS_V4
  | .V6 _ _ => cookie.MSS_V6

/-- The effect lemma of `cookie::mss_table`. -/
theorem mss_table_eq (network : fictionet_proto_tcp.segment.Network) :
    cookie.mss_table network = ok (tableOf network) := by
  unfold cookie.mss_table tableOf
  cases network <;> rfl

theorem tableOf_v4 (source destination : U32) :
    (tableOf (.V4 source destination)).val = [536#u16, 1300#u16, 1440#u16, 1460#u16] :=
  cookie.MSS_V4_val

theorem tableOf_v6 (source destination : U128) :
    (tableOf (.V6 source destination)).val = [1220#u16, 1420#u16, 1440#u16, 8940#u16] :=
  cookie.MSS_V6_val

/-- Every table has four entries. -/
theorem tableOf_length (network : fictionet_proto_tcp.segment.Network) :
    (tableOf network).val.length = 4 := by
  cases network
  · rw [tableOf_v4]; rfl
  · rw [tableOf_v6]; rfl

/-- Reading entry `i < 4` of a table answers it. -/
theorem tableOf_index (network : fictionet_proto_tcp.segment.Network) (i : Usize)
    (below : i.val < 4) :
    Array.index_usize (tableOf network) i = ok (tableOf network).val[i.val]! := by
  have hl := tableOf_length network
  obtain ⟨x, run, value⟩ := Library.ok_of_spec
    (Array.index_usize_spec (tableOf network) i (by simp only [Array.length]; omega))
  rw [run, value]
  simp [getElem!_pos, hl, below]

end TcpEffect.Cookie
