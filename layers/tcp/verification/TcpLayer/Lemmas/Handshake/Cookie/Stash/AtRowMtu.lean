import TcpLayer.Lemmas.Handshake.Cookie.Stash.Run
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Keep

/-! # The row step of the general path reads no MTU for a segment without SYN

`AtRow` reads the device MTU only for a <SYN> (`time_wait_handoff`,
`syn_would_owe_reset`, a row in LISTEN). So for a segment without SYN an
`AtRow` at one MTU is an `AtRow` at any other (`atRow_mtu`): `atRow_stash`
with the host's own stash, which `AtRow` keeps (`atRow_keep`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- For a segment without SYN, `AtRow` at `mtu` is `AtRow` at `mtu'`. -/
theorem atRow_mtu {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    AtRow mem h at_ network bytes decoded sg ce eff mtu' r t := by
  obtain ⟨t0, a0, e0⟩ := atRow_stash mem (m := h.cookie_ack_mtu) (mtu' := mtu') noSyn run
  have same : t = t0 := by rw [e0, ← atRow_keep mem a0]
  rw [same]; exact a0

end TcpLayerCookieStash
