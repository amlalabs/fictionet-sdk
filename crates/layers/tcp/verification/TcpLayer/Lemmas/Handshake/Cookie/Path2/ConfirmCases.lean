import TcpLayer.Lemmas.Handshake.Cookie.Path2.SeatStep
import TcpLayer.Lemmas.Handshake.Cookie.Path.ConfirmTotal
import TcpLayer.Lemmas.Cookie.Advertised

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


/-- At a device MTU of 0 or 68 to 65535 octets, on a host with no MTU in
`cookie_ack_mtu`, the confirm hook at `mtu` on a slot holding a row seats a
connection, or leaves the host as it was both at `mtu` and at MTU 0: the
route check passes at both, so no other case reads the MTU. -/
theorem confirm_cases_both {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {net : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {eff : U64}
    {mtu : U32} {row : conn.Conn Bf Rn}
    (range : mtu = 0#u32 ∨ (68 ≤ mtu.val ∧ mtu.val ≤ 65535))
    (cam : s.cookie_ack_mtu = 0#u32)
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row)) :
    (fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ net decoded sg syns eff mtu = ok s ∧
      fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem s at_ net decoded sg syns eff 0#u32 = ok s) ∨
      SeatedRun mem s at_ net decoded sg syns eff mtu := by
  have zeroMtu : TcpEffect.confirmMtu s 0#u32 = 0#u32 := by
    unfold TcpEffect.confirmMtu; simp [cam]
  have atMtu : TcpEffect.confirmMtu s mtu = mtu := by
    unfold TcpEffect.confirmMtu; split <;> simp_all
  have route0 : ∀ n, TcpEffect.deviceMss n (TcpEffect.confirmMtu s 0#u32) ≠ 0#u64 := by
    intro n zero
    have pos := TcpLayerCookieAdvertised.deviceMss_pos n 0#u32 (.inl rfl)
    rw [zeroMtu] at zero
    rw [zero] at pos
    simp at pos
  have routeM : ∀ n, TcpEffect.deviceMss n (TcpEffect.confirmMtu s mtu) ≠ 0#u64 := by
    intro n zero
    have pos := TcpLayerCookieAdvertised.deviceMss_pos n mtu range
    rw [atMtu] at zero
    rw [zero] at pos
    simp at pos
  obtain ⟨s3, confirm⟩ :=
    TcpLayerCookieConfirmTotal.open_cookie_listener_total mem laws s at_ net decoded sg syns eff mtu
  have back := fun run =>
    (TcpEffect.open_cookie_listener_effect mem s at_ net decoded sg syns eff 0#u32 s).mpr run
  have run := TcpEffect.open_cookie_listener_to_run mem confirm
  cases run with
  | noKey k => exact .inl ⟨confirm, back (.noKey k)⟩
  | flags k b => exact .inl ⟨confirm, back (.flags k b)⟩
  | noRow k b sl => exact .inl ⟨confirm, back (.noRow k b sl)⟩
  | notListen k b sl st => exact .inl ⟨confirm, back (.notListen k b sl st)⟩
  | noCookie k b sl st e c => exact .inl ⟨confirm, back (.noCookie k b sl st e c)⟩
  | noRoute k b sl st e c r => exact absurd r (routeM _)
  | synIgnored k b sl st e c r i => exact .inl ⟨confirm, back (.synIgnored k b sl st e c (route0 _) i)⟩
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

end TcpLayerCookieListenSplit
