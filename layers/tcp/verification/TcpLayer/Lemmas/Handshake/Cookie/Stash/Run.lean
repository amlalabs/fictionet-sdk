import TcpLayer.Lemmas.Handshake.Cookie.Stash.Writes
import TcpLayer.Lemmas.Handshake.Cookie.Stash.NoSyn
import TcpLayer.Effect.Tcp.TakeGeneral

/-! # The general path with the stash is the general path at the device MTU

`take_cookie_ack` takes a segment without SYN through `take` with the device
MTU `m` in `cookie_ack_mtu`; `take` reaches the general path at MTU 0. For a
segment without SYN, that run (`Run` at MTU 0 on `stash m s`) is the general
path at MTU `m` on `s` (`Run` at `m`), with the stash put on the host it
leaves (`run_stash`): only `confirm_cookie` reads the stash, and it reads
`m` either way (`confirmMtu_stash`); every other read of the MTU is a <SYN>'s
(`time_wait_handoff`, `syn_would_owe_reset`, a row in LISTEN).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A segment without SYN is no bare <SYN>. -/
theorem synOnly_ne_of_noSyn {sg : arrive.Seg} (noSyn : sg.flags &&& arrive.SYN = 0#u8) :
    TcpEffect.Cookie.synOnly sg ≠ arrive.SYN := by
  intro bits
  have hv : sg.flags.val &&& 23 = 2 := by
    have := congrArg UScalar.val bits
    unfold TcpEffect.Cookie.synOnly at this
    rw [UScalar.val_and] at this
    simpa [TcpEffect.Cookie.synOnly, arrive.SYN_eq, arrive.ACK_eq, arrive.RST_eq, arrive.FIN_eq]
      using this
  have hz : sg.flags.val &&& 2 = 0 := by
    have := congrArg UScalar.val noSyn
    rw [UScalar.val_and] at this
    simpa [arrive.SYN_eq] using this
  have b1 := congrArg (·.testBit 1) hv
  have b2 := congrArg (·.testBit 1) hz
  simp only [Nat.testBit_and] at b1 b2
  revert b1 b2
  cases sg.flags.val.testBit 1 <;> decide

theorem owe_stash {g : Tcp M Bf Rn Rw Ow} {m : U32} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsVal : U32} {t : Tcp M Bf Rn Rw Ow}
    (run : Owe mem (stash m g) network decoded sg reply tos hop tsVal t) :
    ∃ t0, Owe mem g network decoded sg reply tos hop tsVal t0 ∧ t = stash m t0 := by
  cases run with
  | none e => exact ⟨g, .none e, rfl⟩
  | reset replied readEnds owe =>
    obtain ⟨t0, owe0, e0⟩ := owe_with_ts_stash mem owe
    exact ⟨t0, .reset replied readEnds owe0, e0⟩

theorem handOff_stash {h : Tcp M Bf Rn Rw Ow} {m : U32} {at_ : Usize} {handed : Option Usize}
    {h1 : Tcp M Bf Rn Rw Ow} {prevMax : Option U64}
    (run : HandOff mem (stash m h) at_ handed h1 prevMax) :
    ∃ t0, HandOff mem h at_ handed t0 prevMax ∧ h1 = stash m t0 := by
  cases run with
  | none e => exact ⟨h, .none e, rfl⟩
  | vacant hand slot => exact ⟨_, .vacant hand slot, rfl⟩
  | live hand slot ended => exact ⟨_, .live hand slot ended, rfl⟩

theorem arrive_stash {h : Tcp M Bf Rn Rw Ow} {m : U32} {at1 : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {twOffers : Bool} {prevMax : Option U64} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (run : Arrive mem (stash m h) at1 network bytes decoded sg ce eff mtu twOffers prevMax t) :
    ∃ t0, Arrive mem h at1 network bytes decoded sg ce eff mtu' twOffers prevMax t0 ∧
      t = stash m t0 := by
  cases run with
  | vacant slot => exact ⟨_, .vacant slot, rfl⟩
  | @live row row1 row2 back reply tos hop tsVal owed slot arrived finish fields owe =>
    have key : ((if row2.reports.pending
        then { stash m h with rows := back (some row2), reports_owed := true }
        else { stash m h with rows := back (some row2) }) : Tcp M Bf Rn Rw Ow) =
        stash m ((if row2.reports.pending
          then { h with rows := back (some row2), reports_owed := true }
          else { h with rows := back (some row2) }) : Tcp M Bf Rn Rw Ow) := by
      split <;> rfl
    rw [key] at owe
    obtain ⟨t0, owe0, e0⟩ := owe_stash mem owe
    refine ⟨t0, .live slot ?_ finish fields owe0, e0⟩
    rw [arrive_row_with_mtu_noSyn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtu' mtu noSyn]
    exact arrived

theorem atRow_stash {h : Tcp M Bf Rn Rw Ow} {m : U32} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (run : AtRow mem (stash m h) at_ network bytes decoded sg ce eff mtu r t) :
    ∃ t0, AtRow mem h at_ network bytes decoded sg ce eff mtu' r t0 ∧ t = stash m t0 := by
  have tw := fun {x : Bool × Option Usize}
      (e : Tcp.time_wait_handoff mem (stash m h) at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss mtu = ok x) =>
    (time_wait_handoff_noSyn mem h at_ network _ _ sg _ mtu' mtu noSyn).trans
      ((time_wait_handoff_stash mem h m at_ network _ _ sg _ mtu).symm.trans e)
  have sw := fun {at1 : Usize} {x : Bool}
      (e : Tcp.syn_would_owe_reset mem (stash m h) at1 sg decoded.options.mss network mtu = ok x) =>
    (syn_would_owe_reset_noSyn mem h at1 sg _ network mtu' mtu noSyn).trans e
  cases run with
  | refused handoff view full would => exact ⟨h, .refused (tw handoff) view full would, rfl⟩
  | refusedSyn handoff view full noRow would =>
    exact ⟨h, .refusedSyn (tw handoff) view full noRow (sw would), rfl⟩
  | taken handoff view room hand arrive =>
    obtain ⟨h1, hand0, rfl⟩ := handOff_stash mem hand
    obtain ⟨t0, arrive0, e0⟩ := arrive_stash mem (mtu' := mtu') noSyn arrive
    exact ⟨t0, .taken (tw handoff) view (fun full => ⟨(room full).1, sw (room full).2⟩) hand0
      arrive0, e0⟩

theorem found_stash {s1 : Tcp M Bf Rn Rw Ow} {m : U32} (nonzero : m ≠ 0#u32)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {ce : Bool}
    {eff : U64} {look : Result (Option Usize)} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (run : Found mem (stash m s1) network bytes decoded sg syns ce eff 0#u32 look r t) :
    ∃ t0, Found mem s1 network bytes decoded sg syns ce eff m look r t0 ∧ t = stash m t0 := by
  have notSyn := synOnly_ne_of_noSyn noSyn
  have ov := fun {g : Tcp M Bf Rn Rw Ow} {x : Option Arrived} {t' : Tcp M Bf Rn Rw Ow}
      (e : cookie.Tcp.cookie_overflow mem (stash m g) network decoded sg eff 0#u32 = ok (x, t')) =>
    let ⟨t0, e0, q⟩ := cookie_overflow_stash mem e
    (⟨t0, cookie_overflow_mtu mem (mtu' := m) notSyn e0, q⟩ :
      ∃ t0, cookie.Tcp.cookie_overflow mem g network decoded sg eff m = ok (x, t0) ∧ t' = stash m t0)
  have cf := fun {g : Tcp M Bf Rn Rw Ow} {at1 : Usize} {t' : Tcp M Bf Rn Rw Ow}
      (e : cookie.Tcp.confirm_cookie mem (stash m g) at1 network decoded sg syns eff 0#u32 = ok t') =>
    confirm_cookie_stash mem (confirmMtu_stash g nonzero) e
  cases run with
  | untaken find overflow view full =>
    obtain ⟨t0, o0, rfl⟩ := ov overflow
    exact ⟨t0, .untaken find o0 view full, rfl⟩
  | closed find overflow view room readEnds resetFor owe =>
    obtain ⟨t0, o0, rfl⟩ := ov overflow
    obtain ⟨t1, w1, e1⟩ := owe_with_ts_stash mem owe
    exact ⟨t1, .closed find o0 view room readEnds resetFor w1, e1⟩
  | cookie find overflow =>
    obtain ⟨t0, o0, e0⟩ := ov overflow
    exact ⟨t0, .cookie find o0, e0⟩
  | row find tick confirm atRow =>
    obtain ⟨t1, k1, rfl⟩ := tick_row_for_take_stash mem tick
    obtain ⟨t2, c2, rfl⟩ := cf confirm
    obtain ⟨t3, a3, e3⟩ := atRow_stash mem (mtu' := m) noSyn atRow
    exact ⟨t3, .row find k1 c2 a3, e3⟩
  | gone find tick findAgain overflow view readRst full noRst =>
    obtain ⟨t1, k1, rfl⟩ := tick_row_for_take_stash mem tick
    obtain ⟨t2, o2, rfl⟩ := ov overflow
    exact ⟨t2, .gone find k1 ((find_for_stash mem _ m _ _ _).symm.trans findAgain) o2 view readRst full noRst, rfl⟩
  | goneClosed find tick findAgain overflow view readRst room readEnds resetFor owe =>
    obtain ⟨t1, k1, rfl⟩ := tick_row_for_take_stash mem tick
    obtain ⟨t2, o2, rfl⟩ := ov overflow
    obtain ⟨t3, w3, e3⟩ := owe_with_ts_stash mem owe
    exact ⟨t3, .goneClosed find k1 ((find_for_stash mem _ m _ _ _).symm.trans findAgain) o2 view readRst room readEnds resetFor w3, e3⟩
  | goneCookie find tick findAgain overflow =>
    obtain ⟨t1, k1, rfl⟩ := tick_row_for_take_stash mem tick
    obtain ⟨t2, o2, e2⟩ := ov overflow
    exact ⟨t2, .goneCookie find k1 ((find_for_stash mem _ m _ _ _).symm.trans findAgain) o2, e2⟩
  | moved find tick findAgain confirm atRow =>
    obtain ⟨t1, k1, rfl⟩ := tick_row_for_take_stash mem tick
    obtain ⟨t2, c2, rfl⟩ := cf confirm
    obtain ⟨t3, a3, e3⟩ := atRow_stash mem (mtu' := m) noSyn atRow
    exact ⟨t3, .moved find k1 ((find_for_stash mem _ m _ _ _).symm.trans findAgain) c2 a3, e3⟩

/-- **The general path at MTU 0 with `m` in the stash is the general path at
`m`**, for a segment without SYN, with the stash put on the host it leaves. -/
theorem run_stash {s : Tcp M Bf Rn Rw Ow} {m : U32} (nonzero : m ≠ 0#u32)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : ∀ decoded sg,
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → sg.flags &&& arrive.SYN = 0#u8)
    (run : Run mem (stash m s) network bytes syns ce now 0#u32 r t) :
    ∃ t0, Run mem s network bytes syns ce now m r t0 ∧ t = stash m t0 := by
  have clock := fun {e : U64} {s1 : Tcp M Bf Rn Rw Ow}
      (c : Tcp.step_clock mem (stash m s) now = ok (e, s1)) =>
    (show Tcp.step_clock mem s now = ok (e, TcpLayerStepClock.stepped s now) ∧
        s1 = stash m (TcpLayerStepClock.stepped s now) by
      rw [step_clock_stash] at c
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj c)
      exact ⟨TcpLayerStepClock.step_clock_eq mem s now, rfl⟩)
  cases run with
  | dropped c decode =>
    obtain ⟨c0, rfl⟩ := clock c
    exact ⟨_, .dropped c0 decode, rfl⟩
  | ignored c decode seg ignore =>
    obtain ⟨c0, rfl⟩ := clock c
    exact ⟨_, .ignored c0 decode seg ignore, rfl⟩
  | kept c decode seg keep found =>
    obtain ⟨c0, rfl⟩ := clock c
    obtain ⟨t0, f0, e0⟩ := found_stash mem nonzero (noSyn _ _ decode seg) found
    rw [find_for_stash] at f0
    exact ⟨t0, .kept c0 decode seg keep f0, e0⟩

end TcpLayerCookieStash
