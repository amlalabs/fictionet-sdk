import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.Handshake.Cookie.Path.ConfirmTotal

/-!
# The confirm hook on a slot that holds a row: seated or quiet

`open_cookie_listener` on a slot holding a row either leaves the host as it
was or seats the connection the cookie stood for (`SeatedRun`): its run
(`TcpEffect.OpenCookieListenerRun`) has no other case, since the slot cannot
be found empty for writing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- The confirm hook at `mtu` on a slot holding a row leaves the host as it
was, or seats a connection. -/
theorem confirm_cases_with_mtu {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {eff : U64}
    {mtu : U32} {row : conn.Conn Bf Rn}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ net decoded sg syns eff mtu = ok s ∨
      SeatedRun mem s at_ net decoded sg syns eff mtu := by
  obtain ⟨s3, confirm⟩ :=
    TcpLayerCookieConfirmTotal.open_cookie_listener_total mem laws s at_ net decoded sg syns eff mtu
  have run := TcpEffect.open_cookie_listener_to_run mem confirm
  cases run with
  | noKey _ => exact .inl confirm
  | flags _ _ => exact .inl confirm
  | noRow _ _ _ => exact .inl confirm
  | notListen _ _ _ _ => exact .inl confirm
  | noCookie _ _ _ _ _ _ => exact .inl confirm
  | noRoute _ _ _ _ _ _ _ => exact .inl confirm
  | synIgnored _ _ _ _ _ _ _ _ => exact .inl confirm
  | vacant _ _ _ _ _ _ _ _ slotMut =>
    exfalso
    obtain ⟨o, b, read, write⟩ := laws.rows.1 s.rows at_
    rw [slot] at read
    obtain rfl := TcpLayerScoreboard.ok_inj read
    rw [slotMut] at write
    cases (Prod.mk.inj (TcpLayerScoreboard.ok_inj write)).1
  | seated key bits slot state readEnds cookie route admitted slotMut acceptSyn room seatIss
      synAckEnd =>
    exact .inr ⟨key, bits, slot, state, readEnds, cookie, route, admitted, slotMut, acceptSyn, room,
      seatIss, synAckEnd⟩

/-- `confirm_cases_with_mtu` at MTU 0. -/
theorem confirm_cases {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {eff : U64}
    {row : conn.Conn Bf Rn}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ net decoded sg syns eff 0#u32 = ok s ∨
      SeatedRun mem s at_ net decoded sg syns eff 0#u32 :=
  confirm_cases_with_mtu laws slot

end TcpLayerCookieListenSplit
