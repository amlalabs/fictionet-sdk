import TcpLayer.Lemmas.Handshake.Cookie.Stash.Unstash
import TcpLayer.Lemmas.Handshake.Arrive.Base.SynMtuFree

/-! # The general path at one MTU, with and without the stash

`confirm_cookie` reads `cookie_ack_mtu` only on a row in LISTEN, and only
when its own MTU is 0 (`confirmMtu`); no other call of the general path reads
it. So a run of the general path whose row the tick keeps open and not in
LISTEN (`RowKept`, which a row that reads no MTU gives, `RowQuiet`) is, at
the same MTU, a run on the host with any MTU in the stash, with the stash
put on the host it leaves (`run_same`, `take_general_stash`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerArriveSynMtu (RowKept RowQuiet rowKept_of_rowQuiet)

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `confirm_cookie` on a row that is not LISTEN reads past the stash, at any MTU. -/
theorem confirm_cookie_same {g t : Tcp M Bf Rn Rw Ow} {m : U32} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32} {row1 : conn.Conn Bf Rn}
    (rowAt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row g.rows at_ = ok (some row1))
    (nl : row1.incarnation.state ≠ .Listen)
    (h : cookie.Tcp.confirm_cookie mem g at_ network decoded sg syns now mtu = ok t) :
    cookie.Tcp.confirm_cookie mem (stash m g) at_ network decoded sg syns now mtu = ok (stash m t) := by
  have back := fun t0 run =>
    (TcpEffect.open_cookie_listener_effect mem (stash m g) at_ network decoded sg syns now mtu t0).mpr
      run
  have same : ∀ {x : conn.Conn Bf Rn},
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row g.rows at_ = ok (some x) →
      x = row1 := fun e => Option.some.inj (Library.ok_inj (e.symm.trans rowAt))
  cases (TcpEffect.open_cookie_listener_effect mem g at_ network decoded sg syns now mtu t).mp h with
  | noKey k => exact back _ (.noKey k)
  | flags k b => exact back _ (.flags k b)
  | noRow k b sl => exact absurd (Library.ok_inj (sl.symm.trans rowAt)) (by simp)
  | notListen k b sl st => exact back _ (.notListen k b sl st)
  | noCookie k b sl st => exact absurd (same sl ▸ st) nl
  | noRoute k b sl st => exact absurd (same sl ▸ st) nl
  | synIgnored k b sl st => exact absurd (same sl ▸ st) nl
  | vacant k b sl st => exact absurd (same sl ▸ st) nl
  | seated k b sl st => exact absurd (same sl ▸ st) nl

theorem arrive_same {h : Tcp M Bf Rn Rw Ow} {m : U32} {at1 : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu : U32} {twOffers : Bool} {prevMax : Option U64} {t : Tcp M Bf Rn Rw Ow}
    (run : Arrive mem h at1 network bytes decoded sg ce eff mtu twOffers prevMax t) :
    Arrive mem (stash m h) at1 network bytes decoded sg ce eff mtu twOffers prevMax (stash m t) := by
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
    refine .live slot arrived finish fields ?_
    rw [key]
    exact owe_unstash mem owe

/-- An `AtRow` run reads past the stash, at any MTU. -/
theorem atRow_same {h : Tcp M Bf Rn Rw Ow} {m : U32} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    AtRow mem (stash m h) at_ network bytes decoded sg ce eff mtu r (stash m t) := by
  have tw := time_wait_handoff_stash mem h m at_ network decoded.fields.source_port
    decoded.fields.destination_port sg decoded.options.mss mtu
  cases run with
  | refused handoff view full would => exact .refused (tw.trans handoff) view full would
  | refusedSyn handoff view full noRow would =>
    exact .refusedSyn (tw.trans handoff) view full noRow would
  | taken handoff view room hand arrive =>
    exact .taken (tw.trans handoff) view room (handOff_unstash mem hand) (arrive_same mem arrive)

/-- **The general path after the lookup reads past the stash** when the tick
keeps the found row open and not in LISTEN (`RowKept`). -/
theorem found_same {s1 : Tcp M Bf Rn Rw Ow} {m : U32}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {ce : Bool}
    {eff : U64} {mtu : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (kept : RowKept mem s1 network decoded eff)
    (run : Found mem s1 network bytes decoded sg syns ce eff mtu
      (Tcp.find_for mem s1 network decoded.fields.source_port decoded.fields.destination_port) r t) :
    Found mem (stash m s1) network bytes decoded sg syns ce eff mtu
      (Tcp.find_for mem (stash m s1) network decoded.fields.source_port
        decoded.fields.destination_port) r (stash m t) := by
  obtain ⟨at0, find0, ticked⟩ := kept
  cases run with
  | untaken find => rw [find0] at find; exact absurd find (by simp)
  | closed find => rw [find0] at find; exact absurd find (by simp)
  | cookie find => rw [find0] at find; exact absurd find (by simp)
  | row find tick confirm atRow =>
    rw [find0] at find
    obtain rfl := Option.some.inj (Library.ok_inj find).symm
    obtain ⟨-, row1, rowAt1, nl1, -, -⟩ := ticked _ _ tick
    exact .row ((find_for_stash mem s1 m _ _ _).trans find0) (tick_row_for_take_unstash mem tick) (confirm_cookie_same mem rowAt1 nl1 confirm)
      (atRow_same mem atRow)
  | gone find tick =>
    rw [find0] at find
    obtain rfl := Option.some.inj (Library.ok_inj find).symm
    cases (ticked _ _ tick).1
  | goneClosed find tick =>
    rw [find0] at find
    obtain rfl := Option.some.inj (Library.ok_inj find).symm
    cases (ticked _ _ tick).1
  | goneCookie find tick =>
    rw [find0] at find
    obtain rfl := Option.some.inj (Library.ok_inj find).symm
    cases (ticked _ _ tick).1
  | moved find tick =>
    rw [find0] at find
    obtain rfl := Option.some.inj (Library.ok_inj find).symm
    cases (ticked _ _ tick).1

/-- **The general path reads past the stash** for a segment whose row reads
no MTU (`RowQuiet`), at any MTU, with the stash put on the host it leaves. -/
theorem run_same (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {m : U32}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded eff)
    (run : Run mem s network bytes syns ce now mtu r t) :
    Run mem (stash m s) network bytes syns ce now mtu r (stash m t) := by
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
    exact .kept (clock c) decode seg keep
      (found_same mem (rowKept_of_rowQuiet laws (quiet _ _ _ _ c decode seg)) found)

/-- **`take_general` reads past the stash** for a segment whose row reads no
MTU, with the stash put on the host it leaves. -/
theorem take_general_stash (laws : TcpStorageLaws mem) {s t : Tcp M Bf Rn Rw Ow} (m : U32)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {r : Arrived}
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded eff)
    (h : Tcp.take_general mem s network bytes syns ce now = ok (r, t)) :
    Tcp.take_general mem (stash m s) network bytes syns ce now = ok (r, stash m t) :=
  of_run mem (run_same mem laws quiet (to_run mem h))

end TcpLayerCookieStash
