import TcpLayer.Lemmas.Handshake.Cookie.Stash.Reads
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Arrive.Has

/-! # The device MTU off a <SYN>, and the cookie confirmation's MTU

For a segment without SYN, the general path reads the device MTU only where
`confirm_cookie` seats a cookie: `time_wait_handoff` and `syn_would_owe_reset`
answer as for no hand-off and no reset, and a row in LISTEN (`listen_with_mtu`)
accepts nothing, so `arrive_row_with_mtu` answers alike at every MTU.

`confirm_cookie` reads the MTU as `confirmMtu`: on the host with `m` in the
stash at MTU 0 it is `m`, the same as on the host with the stash at 0 at MTU
`m` (`confirm_cookie_stash`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type}

theorem has_syn_false {sg : arrive.Seg} (noSyn : sg.flags &&& arrive.SYN = 0#u8) :
    arrive.has sg.flags arrive.SYN = ok false := by
  rw [TcpLayerHas.has_eq, noSyn]; rfl

theorem time_wait_handoff_noSyn (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (sg : arrive.Seg)
    (mss : Option U16) (mtu mtu' : U32) (noSyn : sg.flags &&& arrive.SYN = 0#u8) :
    Tcp.time_wait_handoff mem s at_ net sp dp sg mss mtu =
      Tcp.time_wait_handoff mem s at_ net sp dp sg mss mtu' := by
  rw [TcpEffect.time_wait_handoff_eq, TcpEffect.time_wait_handoff_eq, noSyn]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]

theorem syn_would_owe_reset_noSyn (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (sg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network)
    (mtu mtu' : U32) (noSyn : sg.flags &&& arrive.SYN = 0#u8) :
    Tcp.syn_would_owe_reset mem s at_ sg mss net mtu =
      Tcp.syn_would_owe_reset mem s at_ sg mss net mtu' := by
  unfold Tcp.syn_would_owe_reset
  simp only [has_syn_false noSyn, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem listen_with_mtu_noSyn {B E : Type} (i1 : core.convert.AsRef B (Slice U8))
    (i2 : core.convert.AsMut B (Slice U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Std.Array U8 32#usize) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (sg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (mtu : U32) (noSyn : sg.flags &&& arrive.SYN = 0#u8) :
    listen_with_mtu i1 i2 i3 i4 row key mss ws sack sg ends now mtu =
      listen_with_mtu i1 i2 i3 i4 row key mss ws sack sg ends now 0#u32 := by
  unfold listen_with_mtu
  simp only [has_syn_false noSyn, bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem arrive_row_with_mtu_noSyn {B E : Type} (i1 : core.convert.AsRef B (Slice U8))
    (i2 : core.convert.AsMut B (Slice U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E)
    (key : Std.Array U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (network : fictionet_proto_tcp.segment.Network)
    (sp dp : U16) (ce twOffers : Bool) (now : U64) (mtu mtu' : U32)
    (noSyn : sg.flags &&& arrive.SYN = 0#u8) :
    arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp ce twOffers now mtu =
      arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded sg bytes network sp dp ce twOffers now mtu' := by
  have toMtu : ∀ (r : conn.Conn B E) (ends : conn.Ends),
      fictionet_layer_tcp.listen i1 i2 i3 i4 r key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends now =
      listen_with_mtu i1 i2 i3 i4 r key decoded.options.mss decoded.options.window_scale
        decoded.options.sack_permitted sg ends now 0#u32 := fun _ _ => rfl
  unfold arrive_row_with_mtu
  simp only [toMtu, listen_with_mtu_noSyn i1 i2 i3 i4 _ key _ _ _ sg _ now _ noSyn, ite_self]

/-- `confirm_cookie` on the host with `m` in the stash at MTU `mtu` is the one
on the host with the stash `c` at MTU `mtu'` when both read the same MTU, with
the stash put on the host it leaves. -/
theorem confirm_cookie_stash (mem : memory.Memory M Bf Rn Rw Ow) {s : Tcp M Bf Rn Rw Ow} {m : U32}
    {at_ : Usize} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {now : U64}
    {mtu mtu' : U32} {t : Tcp M Bf Rn Rw Ow}
    (same : TcpEffect.confirmMtu (stash m s) mtu = TcpEffect.confirmMtu s mtu')
    (h : cookie.Tcp.confirm_cookie mem (stash m s) at_ network decoded sg syns now mtu = ok t) :
    ∃ t0, cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu' = ok t0 ∧
      t = stash m t0 := by
  have back := fun t0 run =>
    (TcpEffect.open_cookie_listener_effect mem s at_ network decoded sg syns now mtu' t0).mpr run
  cases (TcpEffect.open_cookie_listener_effect mem _ at_ network decoded sg syns now mtu t).mp h with
  | noKey k => exact ⟨s, back _ (.noKey k), rfl⟩
  | flags k b => exact ⟨s, back _ (.flags k b), rfl⟩
  | noRow k b sl => exact ⟨s, back _ (.noRow k b sl), rfl⟩
  | notListen k b sl st => exact ⟨s, back _ (.notListen k b sl st), rfl⟩
  | noCookie k b sl st e c => exact ⟨s, back _ (.noCookie k b sl st e c), rfl⟩
  | noRoute k b sl st e c r =>
    exact ⟨s, back _ (.noRoute k b sl st e c (same ▸ r)), rfl⟩
  | synIgnored k b sl st e c r i =>
    exact ⟨s, back _ (.synIgnored k b sl st e c (same ▸ r) i), rfl⟩
  | vacant k b sl st e c r a sm =>
    exact ⟨_, back _ (.vacant k b sl st e c (same ▸ r) a sm), rfl⟩
  | seated k b sl st e c r a sm acc room seat synAck =>
    exact ⟨_, back _ (.seated k b sl st e c (same ▸ r) a sm (same ▸ acc) room seat synAck), rfl⟩

/-- The two MTUs a confirmation reads agree: MTU 0 with `m` in the stash, and
MTU `m` (not 0) with the stash at 0. -/
theorem confirmMtu_stash (s : Tcp M Bf Rn Rw Ow) {m : U32} (nonzero : m ≠ 0#u32) :
    TcpEffect.confirmMtu (stash m s) 0#u32 = TcpEffect.confirmMtu s m := by
  simp [TcpEffect.confirmMtu, nonzero]

end TcpLayerCookieStash
