import TcpLayer.Lemmas.Handshake.Cookie.Stash.Run

/-! # The general path at the device MTU is the general path with the stash

The converse of `TcpLayerCookieStash.run_stash`: for a segment without SYN
and a device MTU `m` other than 0, a run of the general path at `m` on `s`
(`Run` at `m`) is the run at MTU 0 on the host with `m` in the stash
(`stash m s`), and it leaves the host it left with `m` in the stash
(`run_unstash`). No call on the path reads `cookie_ack_mtu` but
`confirm_cookie`, which reads `m` either way (`confirmMtu_stash`); every other
read of the MTU is a <SYN>'s.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral TcpLayerCookieStash

set_option autoImplicit false

namespace TcpLayerTimeWaitRoute

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem queueOwedRun_unstash {s : Tcp M Bf Rn Rw Ow} {m : U32} {o : Owed}
    {r : Bool × Tcp M Bf Rn Rw Ow}
    (run : TcpEffect.QueueOwedRun mem s o r) :
    TcpEffect.QueueOwedRun mem (stash m s) o (r.1, stash m r.2) := by
  cases run with
  | full asMut noRoom => exact .full asMut noRoom
  | queued asMut room sum wrap write grow => exact .queued asMut room sum wrap write grow

theorem queue_owed_unstash {s : Tcp M Bf Rn Rw Ow} {m : U32} {o : Owed} {b : Bool}
    {t : Tcp M Bf Rn Rw Ow}
    (h : Tcp.queue_owed mem s o = ok (b, t)) :
    Tcp.queue_owed mem (stash m s) o = ok (b, stash m t) :=
  (TcpEffect.queue_owed_effect mem _ o _).mpr
    (queueOwedRun_unstash mem ((TcpEffect.queue_owed_effect mem s o (b, t)).mp h))

theorem owe_with_ts_unstash {s : Tcp M Bf Rn Rw Ow} {m : U32} {ends : conn.Ends}
    {reply : arrive.Reply} {tos : U8} {hop : Option U8} {tsp : Bool} {tsv tse : U32}
    {t : Tcp M Bf Rn Rw Ow}
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsp tsv tse = ok t) :
    Tcp.owe_with_ts mem (stash m s) ends reply tos hop tsp tsv tse = ok (stash m t) := by
  have back := fun t0 run =>
    (TcpEffect.owe_with_ts_effect mem (stash m s) ends reply tos hop tsp tsv tse t0).mpr run
  cases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop tsp tsv tse t).mp h with
  | none e => exact back _ (.none e)
  | advise e => exact back _ (.advise e)
  | reset e q => exact back _ (.reset e (queueOwedRun_unstash mem q))
  | resetAck e q => exact back _ (.resetAck e (queueOwedRun_unstash mem q))

theorem tick_row_for_take_unstash {s : Tcp M Bf Rn Rw Ow} {m : U32} {at_ : Usize} {now : U64}
    {b : Bool} {t : Tcp M Bf Rn Rw Ow}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, t)) :
    Tcp.tick_row_for_take mem (stash m s) at_ now = ok (b, stash m t) := by
  have back := fun b0 t0 run =>
    (TcpLayerTickRowForTake.tick_row_for_take_effect mem (stash m s) at_ now b0 t0).mpr run
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b t).mp h with
  | vacant slot => exact back _ _ (.vacant slot)
  | live slot run => exact back _ _ (.live slot run)

theorem persistent_listener_slot_unstash {s : Tcp M Bf Rn Rw Ow} {m : U32}
    (net : fictionet_proto_tcp.segment.Network) (dp : U16) {out : Option Usize}
    (h : Tcp.persistent_listener_slot mem s net dp = ok out) :
    Tcp.persistent_listener_slot mem (stash m s) net dp = ok out :=
  TcpLayerCookieCongr.persistent_listener_slot_congr (s1 := s) (s2 := stash m s) rfl (fun _ => rfl) h

theorem cookie_overflow_unstash {s : Tcp M Bf Rn Rw Ow} {m : U32}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {now : U64} {mtu : U32} {x : Option Arrived} {t : Tcp M Bf Rn Rw Ow}
    (h : cookie.Tcp.cookie_overflow mem s network decoded sg now mtu = ok (x, t)) :
    cookie.Tcp.cookie_overflow mem (stash m s) network decoded sg now mtu = ok (x, stash m t) := by
  have back := fun r run =>
    (TcpEffect.Cookie.cookie_overflow_effect mem (stash m s) network decoded sg now mtu r).mpr run
  have slotS := fun {o : Option Usize} (e : Tcp.persistent_listener_slot mem s network
      decoded.fields.destination_port = ok o) => persistent_listener_slot_unstash mem (m := m) network _ e
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded sg now mtu (x, t)).mp h with
  | noKey k => exact back _ (.noKey k)
  | unbound k slot => exact back _ (.unbound k (slotS slot))
  | held k slot e ns c => exact back _ (.held k (slotS slot) e ns c)
  | stray k slot e ns c => exact back _ (.stray k (slotS slot) e ns c)
  | noRoute k slot e sy d sm => exact back _ (.noRoute k (slotS slot) e sy d sm)
  | noBucket k slot e sy d r a => exact back _ (.noBucket k (slotS slot) e sy d r a)
  | queued k slot e sy d r a q => exact back _ (.queued k (slotS slot) e sy d r a (queue_owed_unstash mem q))
  | full k slot e sy d r a q => exact back _ (.full k (slotS slot) e sy d r a (queue_owed_unstash mem q))

/-- `confirm_cookie` on `s` at MTU `mtu` is the one on the host with `m` in the
stash at MTU `mtu'` when both read the same MTU, with the stash put on the
host it leaves. -/
theorem confirm_cookie_unstash {s : Tcp M Bf Rn Rw Ow} {m : U32}
    {at_ : Usize} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {now : U64}
    {mtu mtu' : U32} {t : Tcp M Bf Rn Rw Ow}
    (same : TcpEffect.confirmMtu s mtu = TcpEffect.confirmMtu (stash m s) mtu')
    (h : cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok t) :
    cookie.Tcp.confirm_cookie mem (stash m s) at_ network decoded sg syns now mtu' = ok (stash m t) := by
  have back := fun t0 run =>
    (TcpEffect.open_cookie_listener_effect mem (stash m s) at_ network decoded sg syns now mtu' t0).mpr run
  cases (TcpEffect.open_cookie_listener_effect mem s at_ network decoded sg syns now mtu t).mp h with
  | noKey k => exact back _ (.noKey k)
  | flags k b => exact back _ (.flags k b)
  | noRow k b sl => exact back _ (.noRow k b sl)
  | notListen k b sl st => exact back _ (.notListen k b sl st)
  | noCookie k b sl st e c => exact back _ (.noCookie k b sl st e c)
  | noRoute k b sl st e c r => exact back _ (.noRoute k b sl st e c (same ▸ r))
  | synIgnored k b sl st e c r i => exact back _ (.synIgnored k b sl st e c (same ▸ r) i)
  | vacant k b sl st e c r a sm => exact back _ (.vacant k b sl st e c (same ▸ r) a sm)
  | seated k b sl st e c r a sm acc room seat synAck =>
    exact back _ (.seated k b sl st e c (same ▸ r) a sm (same ▸ acc) room seat synAck)

theorem owe_unstash {g : Tcp M Bf Rn Rw Ow} {m : U32} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsVal : U32} {t : Tcp M Bf Rn Rw Ow}
    (run : Owe mem g network decoded sg reply tos hop tsVal t) :
    Owe mem (stash m g) network decoded sg reply tos hop tsVal (stash m t) := by
  cases run with
  | none e => exact .none e
  | reset replied readEnds owe => exact .reset replied readEnds (owe_with_ts_unstash mem owe)

theorem handOff_unstash {h : Tcp M Bf Rn Rw Ow} {m : U32} {at_ : Usize} {handed : Option Usize}
    {h1 : Tcp M Bf Rn Rw Ow} {prevMax : Option U64}
    (run : HandOff mem h at_ handed h1 prevMax) :
    HandOff mem (stash m h) at_ handed (stash m h1) prevMax := by
  cases run with
  | none e => exact .none e
  | vacant hand slot => exact .vacant hand slot
  | live hand slot ended => exact .live hand slot ended

theorem arrive_unstash {h : Tcp M Bf Rn Rw Ow} {m : U32} {at1 : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {twOffers : Bool} {prevMax : Option U64} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (run : Arrive mem h at1 network bytes decoded sg ce eff mtu twOffers prevMax t) :
    Arrive mem (stash m h) at1 network bytes decoded sg ce eff mtu' twOffers prevMax (stash m t) := by
  cases run with
  | vacant slot => exact .vacant slot
  | @live row row1 row2 back reply tos hop tsVal owed slot arrived finish fields owe =>
    have key : ((if row2.reports.pending
        then { stash m h with rows := back (some row2), reports_owed := true }
        else { stash m h with rows := back (some row2) }) : Tcp M Bf Rn Rw Ow) =
        stash m ((if row2.reports.pending
          then { h with rows := back (some row2), reports_owed := true }
          else { h with rows := back (some row2) }) : Tcp M Bf Rn Rw Ow) := by
      split <;> rfl
    refine .live slot ?_ finish fields (by rw [key]; exact owe_unstash mem owe)
    rw [arrive_row_with_mtu_noSyn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mtu' mtu noSyn]
    exact arrived

theorem atRow_unstash {h : Tcp M Bf Rn Rw Ow} {m : U32} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu mtu' : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    AtRow mem (stash m h) at_ network bytes decoded sg ce eff mtu' r (stash m t) := by
  have tw := fun {x : Bool × Option Usize}
      (e : Tcp.time_wait_handoff mem h at_ network decoded.fields.source_port
        decoded.fields.destination_port sg decoded.options.mss mtu = ok x) =>
    (time_wait_handoff_noSyn mem h at_ network _ _ sg _ mtu' mtu noSyn).trans e
  have sw := fun {at1 : Usize} {x : Bool}
      (e : Tcp.syn_would_owe_reset mem h at1 sg decoded.options.mss network mtu = ok x) =>
    (syn_would_owe_reset_noSyn mem h at1 sg _ network mtu' mtu noSyn).trans e
  cases run with
  | refused handoff view full would => exact .refused (tw handoff) view full would
  | refusedSyn handoff view full noRow would =>
    exact .refusedSyn (tw handoff) view full noRow (sw would)
  | taken handoff view room hand arrive =>
    exact .taken (tw handoff) view (fun full => ⟨(room full).1, sw (room full).2⟩)
      (handOff_unstash mem hand) (arrive_unstash mem (mtu' := mtu') noSyn arrive)

theorem found_unstash {s1 : Tcp M Bf Rn Rw Ow} {m : U32} (nonzero : m ≠ 0#u32)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {ce : Bool}
    {eff : U64} {look : Result (Option Usize)} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : sg.flags &&& arrive.SYN = 0#u8)
    (run : Found mem s1 network bytes decoded sg syns ce eff m look r t) :
    Found mem (stash m s1) network bytes decoded sg syns ce eff 0#u32 look r (stash m t) := by
  have notSyn := synOnly_ne_of_noSyn noSyn
  have ov := fun {g : Tcp M Bf Rn Rw Ow} {x : Option Arrived} {t' : Tcp M Bf Rn Rw Ow}
      (e : cookie.Tcp.cookie_overflow mem g network decoded sg eff m = ok (x, t')) =>
    cookie_overflow_unstash mem (m := m) (cookie_overflow_mtu mem (mtu' := 0#u32) notSyn e)
  have cf := fun {g : Tcp M Bf Rn Rw Ow} {at1 : Usize} {t' : Tcp M Bf Rn Rw Ow}
      (e : cookie.Tcp.confirm_cookie mem g at1 network decoded sg syns eff m = ok t') =>
    confirm_cookie_unstash mem (confirmMtu_stash g nonzero).symm e
  cases run with
  | untaken find overflow view full => exact .untaken find (ov overflow) view full
  | closed find overflow view room readEnds resetFor owe =>
    exact .closed find (ov overflow) view room readEnds resetFor (owe_with_ts_unstash mem owe)
  | cookie find overflow => exact .cookie find (ov overflow)
  | row find tick confirm atRow =>
    exact .row find (tick_row_for_take_unstash mem tick) (cf confirm)
      (atRow_unstash mem (mtu' := 0#u32) noSyn atRow)
  | gone find tick findAgain overflow view readRst full noRst =>
    exact .gone find (tick_row_for_take_unstash mem tick) findAgain (ov overflow) view readRst full noRst
  | goneClosed find tick findAgain overflow view readRst room readEnds resetFor owe =>
    exact .goneClosed find (tick_row_for_take_unstash mem tick) findAgain (ov overflow) view readRst
      room readEnds resetFor (owe_with_ts_unstash mem owe)
  | goneCookie find tick findAgain overflow =>
    exact .goneCookie find (tick_row_for_take_unstash mem tick) findAgain (ov overflow)
  | moved find tick findAgain confirm atRow =>
    exact .moved find (tick_row_for_take_unstash mem tick) findAgain (cf confirm)
      (atRow_unstash mem (mtu' := 0#u32) noSyn atRow)

/-- **The general path at `m` is the general path at MTU 0 with `m` in the
stash**, for a segment without SYN, with the stash put on the host it leaves. -/
theorem run_unstash {s : Tcp M Bf Rn Rw Ow} {m : U32} (nonzero : m ≠ 0#u32)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (noSyn : ∀ decoded sg,
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → sg.flags &&& arrive.SYN = 0#u8)
    (run : Run mem s network bytes syns ce now m r t) :
    Run mem (stash m s) network bytes syns ce now 0#u32 r (stash m t) := by
  have clock := fun {e : U64} {s1 : Tcp M Bf Rn Rw Ow}
      (c : Tcp.step_clock mem s now = ok (e, s1)) =>
    (show Tcp.step_clock mem (stash m s) now = ok (e, stash m s1) by
      rw [TcpLayerStepClock.step_clock_eq] at c
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj c)
      exact step_clock_stash mem s m now)
  cases run with
  | dropped c decode => exact .dropped (clock c) decode
  | ignored c decode seg ignore => exact .ignored (clock c) decode seg ignore
  | kept c decode seg keep found =>
    refine .kept (clock c) decode seg keep ?_
    exact found_unstash mem nonzero (noSyn _ _ decode seg) found

end TcpLayerTimeWaitRoute
