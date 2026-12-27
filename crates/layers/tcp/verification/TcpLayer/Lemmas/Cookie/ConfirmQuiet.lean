import TcpLayer.Effect.Cookie.OpenCookieListener

/-!
# When `open_cookie_listener` leaves the host as it is, at any key

`take_general` runs `open_cookie_listener` on the row it found before the row
takes the segment. It seats a connection only on a host with a cookie key,
for a segment with ACK and neither SYN nor RST, on a row in LISTEN (RFC 4987
§3.6). `ConfirmQuiet` says one of these fails; then the host is left as it
was (`open_cookie_listener_quiet`), whatever the key.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieQuiet

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `open_cookie_listener` cannot seat: no key, a row not in LISTEN, or a
segment that is not an ACK without SYN and RST. -/
def ConfirmQuiet (s : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (sg : arrive.Seg) : Prop :=
  s.cookies = none ∨ row.incarnation.state ≠ .Listen ∨ TcpEffect.confirmBits sg.flags ≠ arrive.ACK

/-- With `ConfirmQuiet`, `open_cookie_listener` on the slot holding `row`
leaves the host as it is. -/
theorem open_cookie_listener_quiet {s : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32} {row : conn.Conn Bf Rn}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (quiet : ConfirmQuiet s row sg) :
    fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok s := by
  apply TcpEffect.open_cookie_listener_of_run
  cases key : s.cookies with
  | none => exact .noKey key
  | some codec =>
    by_cases bits : TcpEffect.confirmBits sg.flags = arrive.ACK
    · have state : row.incarnation.state ≠ .Listen := by
        rcases quiet with none | state | notBits
        · rw [key] at none; cases none
        · exact state
        · exact absurd bits notBits
      exact .notListen key bits slot state
    · exact .flags key bits

/-- A row not in LISTEN never seats a cookie connection. -/
theorem quiet_of_state {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} {sg : arrive.Seg}
    (state : row.incarnation.state ≠ .Listen) : ConfirmQuiet s row sg :=
  Or.inr (Or.inl state)

/-- A host without a key never seats a cookie connection. -/
theorem quiet_of_no_key {s : Tcp M Bf Rn Rw Ow} {row : conn.Conn Bf Rn} {sg : arrive.Seg}
    (key : s.cookies = none) : ConfirmQuiet s row sg :=
  Or.inl key

end TcpLayerCookieQuiet
