import TcpLayer.Lemmas.Handshake.Cookie.Stash.Run
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Keep
import TcpLayer.Effect.Cookie.CookieOf

/-! # The general path reads no device MTU for a segment that confirms no cookie

For a segment without SYN, the general path reads the device MTU only in
`confirm_cookie`, and that call reads it only when the segment is an ACK
without SYN and RST on a host that has sent a cookie SYN,ACK
(`confirm_cookie_mtu_free`). On a host that has sent none, or for a segment
with other flags, a run at one MTU is the run at any other (`run_mtu_free`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral TcpLayerCookieStash

set_option autoImplicit false

namespace TcpLayerTimeWaitRoute

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- What makes a confirmation read no MTU: no cookie SYN,ACK sent, or flags
other than ACK without SYN and RST. -/
def ConfirmsNone (s : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg) : Prop :=
  s.cookie_sent_at = none ∨ TcpEffect.confirmBits sg.flags ≠ arrive.ACK

theorem confirm_cookie_mtu_free {g : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu mtu' : U32} {t : Tcp M Bf Rn Rw Ow}
    (free : ConfirmsNone g sg)
    (h : cookie.Tcp.confirm_cookie mem g at_ network decoded sg syns now mtu = ok t) :
    cookie.Tcp.confirm_cookie mem g at_ network decoded sg syns now mtu' = ok t := by
  have back := fun t0 run =>
    (TcpEffect.open_cookie_listener_effect mem g at_ network decoded sg syns now mtu' t0).mpr run
  have none_of {ends : conn.Ends} {peer : U16}
      (b : TcpEffect.confirmBits sg.flags = arrive.ACK)
      (c : cookie.Tcp.cookie_of mem g ends sg now = ok (some peer)) : False := by
    rcases free with never | bits
    · cases (TcpEffect.Cookie.cookie_of_effect mem g ends sg now _).mp c with
      | validated sent => rw [never] at sent; cases sent
    · exact bits b
  cases (TcpEffect.open_cookie_listener_effect mem g at_ network decoded sg syns now mtu t).mp h with
  | noKey k => exact back _ (.noKey k)
  | flags k b => exact back _ (.flags k b)
  | noRow k b sl => exact back _ (.noRow k b sl)
  | notListen k b sl st => exact back _ (.notListen k b sl st)
  | noCookie k b sl st e c => exact back _ (.noCookie k b sl st e c)
  | noRoute k b sl st e c => exact (none_of b c).elim
  | synIgnored k b sl st e c => exact (none_of b c).elim
  | vacant k b sl st e c => exact (none_of b c).elim
  | seated k b sl st e c => exact (none_of b c).elim

theorem tick_row_for_take_sent {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, t)) : t.cookie_sent_at = s.cookie_sent_at := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b t).mp h <;> rfl

theorem confirmsNone_of_tick {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    {sg : arrive.Seg} (h : Tcp.tick_row_for_take mem s at_ now = ok (b, t))
    (free : ConfirmsNone s sg) : ConfirmsNone t sg := by
  unfold ConfirmsNone; rw [tick_row_for_take_sent mem h]; exact free

/-- `AtRow` for a segment without SYN reads no MTU. -/
theorem atRow_mtu_free {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    AtRow mem h at_ network bytes decoded sg ce eff mtu' r t := by
  obtain ⟨t0, run0, e0⟩ := atRow_stash mem (h := h) (m := h.cookie_ack_mtu) (mtu' := mtu') noSyn run
  have keep : t0.cookie_ack_mtu = h.cookie_ack_mtu := atRow_keep mem run0
  have same : t = t0 := by rw [e0, ← keep]
  rw [same]; exact run0

theorem found_mtu_free {s1 : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {ce : Bool}
    {eff : U64} {mtu mtu' : U32} {look : Result (Option Usize)} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8) (free : ConfirmsNone s1 sg)
    (run : Found mem s1 network bytes decoded sg syns ce eff mtu look r t) :
    Found mem s1 network bytes decoded sg syns ce eff mtu' look r t := by
  have notSyn := synOnly_ne_of_noSyn noSyn
  have ov := fun {g : Tcp M Bf Rn Rw Ow} {x : Option Arrived} {t' : Tcp M Bf Rn Rw Ow}
      (e : cookie.Tcp.cookie_overflow mem g network decoded sg eff mtu = ok (x, t')) =>
    cookie_overflow_mtu mem (mtu' := mtu') notSyn e
  cases run with
  | untaken find overflow view full => exact .untaken find (ov overflow) view full
  | closed find overflow view room readEnds resetFor owe =>
    exact .closed find (ov overflow) view room readEnds resetFor owe
  | cookie find overflow => exact .cookie find (ov overflow)
  | row find tick confirm atRow =>
    exact .row find tick (confirm_cookie_mtu_free mem (confirmsNone_of_tick mem tick free) confirm)
      (atRow_mtu_free mem noSyn atRow)
  | gone find tick findAgain overflow view readRst full noRst =>
    exact .gone find tick findAgain (ov overflow) view readRst full noRst
  | goneClosed find tick findAgain overflow view readRst room readEnds resetFor owe =>
    exact .goneClosed find tick findAgain (ov overflow) view readRst room readEnds resetFor owe
  | goneCookie find tick findAgain overflow => exact .goneCookie find tick findAgain (ov overflow)
  | moved find tick findAgain confirm atRow =>
    exact .moved find tick findAgain
      (confirm_cookie_mtu_free mem (confirmsNone_of_tick mem tick free) confirm)
      (atRow_mtu_free mem noSyn atRow)

/-- **A segment without SYN that confirms no cookie takes the same general
path at every device MTU.** -/
theorem run_mtu_free {s : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : ∀ decoded sg,
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → sg.flags &&& arrive.SYN = 0#u8)
    (free : ∀ decoded sg,
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → ConfirmsNone s sg)
    (run : Run mem s network bytes syns ce now mtu r t) :
    Run mem s network bytes syns ce now mtu' r t := by
  cases run with
  | dropped c decode => exact .dropped c decode
  | ignored c decode seg ignore => exact .ignored c decode seg ignore
  | @kept _ _ decoded sg _ _ c decode seg keep found =>
    have sent0 := free _ _ decode seg
    rw [TcpLayerStepClock.step_clock_eq] at c
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj c)
    have sent : ConfirmsNone (TcpLayerStepClock.stepped s now) sg := by
      unfold ConfirmsNone TcpLayerStepClock.stepped; split <;> exact sent0
    exact .kept (TcpLayerStepClock.step_clock_eq mem s now) decode seg keep
      (found_mtu_free mem (noSyn _ _ decode seg) sent found)

end TcpLayerTimeWaitRoute
