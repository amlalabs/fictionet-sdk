import TcpLayer.Lemmas.Handshake.Cookie.Stash.Run
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Inv
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Keep
import TcpLayer.Lemmas.Handshake.Cookie.TakeCookieAck
import TcpLayer.Lemmas.Data.Take.PredictedRev

/-! # A cookie confirmation at the device MTU is the general path at that MTU

At a nonzero device MTU `m`, on a host that sent a cookie SYN,ACK, an
unmarked segment without SYN whose flags are ACK without RST is taken by
`take_cookie_ack`: `take` with `m` in the stash, then the stash back at 0
(`take_with_mtu_cookie_ack`). When no ESTABLISHED row is found for it,
`take` is the general path at MTU 0 on a host that reads as the clocked one
(`take_route_rev`), and that run with the stash is the general path at `m`
without it (`run_stash`). So `take_cookie_ack_general`: the arrival is
`take_general_with_mtu` at `m` from a host that reads as the clocked host,
and it leaves a host that reads as the arrival's.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralDefs

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem obsEq_stash {a b : Tcp M Bf Rn Rw Ow} (c : U32) (h : TcpObsEq mem a b) :
    TcpObsEq mem (stash c a) (stash c b) :=
  ⟨congrArg (stash c) h.1, h.2.1, h.2.2⟩

theorem stash_eta (a : Tcp M Bf Rn Rw Ow) : stash a.cookie_ack_mtu a = a := rfl

theorem stash_stash (a : Tcp M Bf Rn Rw Ow) (c d : U32) : stash c (stash d a) = stash c a := rfl

/-- **A confirmation at the device MTU, as the general path at that MTU.** -/
theorem take_cookie_ack_general {laws : TcpStorageLaws mem} {config : TcpHostConfig}
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l) (hq : HostQueueInv mem laws s l)
    (zero : s.cookie_ack_mtu = 0#u32)
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns} {now : U64}
    {m : U32} (nonzero : m ≠ 0#u32) {b : U8}
    (long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes)
    (flags : Slice.index_usize bytes 13#usize = ok b) (noSynByte : b &&& arrive.SYN = 0#u8)
    (ack : (b &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK)
    (cookie : s.cookie_sent_at.isSome)
    (d : fictionet_proto_tcp.segment.Decoded)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (noSyn : ∀ sg, arrive.seg_of d (Slice.len bytes) = ok sg → sg.flags &&& arrive.SYN = 0#u8)
    (hne : ∀ at_ row, Tcp.find_for mem s net d.fields.source_port d.fields.destination_port =
      ok (some at_) → SlotSome mem s at_ row → row.state ≠ .Established)
    {r : Arrived} (h : Tcp.take_with_mtu mem s net bytes sy false now m = ok (r, s')) :
    ∃ s0 t0, TcpObsEq mem s0 (TcpLayerStepClock.stepped s now) ∧
      Tcp.take_general_with_mtu mem s0 net bytes sy false (TcpLayerStepClock.effNow s now) m =
        ok (r, t0) ∧
      TcpObsEq mem { s' with flows := t0.flows } t0 := by
  rw [TcpLayerCookieTakeAck.take_with_mtu_cookie_ack s net bytes sy now m nonzero long flags
    noSynByte ack cookie] at h
  obtain ⟨⟨r1, s1⟩, ht, hfin⟩ := Library.bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hfin)
  obtain ⟨s0, sg, obs0, tg, obs1⟩ := TcpLayerTopDataTakePredicted.take_route_rev
    (rowsInv_stash (m := m) hRows) (notBeforeInv_stash hNB) (hostQueueInv_stash hq) net bytes sy now
    d hdec (fun a r find => hne a r ((find_for_stash mem s m net _ _).symm.trans find)) r1 s1 ht
  -- The clocked host with the stash.
  have clocked : (if TcpLayerStepClock.clockAt now > (stash m s).clock
      then { stash m s with clock := TcpLayerStepClock.clockAt now } else stash m s) =
      stash m (TcpLayerStepClock.stepped s now) := by
    unfold TcpLayerStepClock.stepped; split <;> rfl
  have effEq : (if TcpLayerStepClock.clockAt now > (stash m s).clock
      then TcpLayerStepClock.clockAt now else (stash m s).clock) = TcpLayerStepClock.effNow s now := by
    unfold TcpLayerStepClock.effNow; rfl
  rw [clocked] at obs0
  rw [effEq] at tg
  -- The general path's host carries the stash `m`.
  have cam : s0.cookie_ack_mtu = m := congrArg Tcp.cookie_ack_mtu obs0.1
  have s0eq : s0 = stash m (stash 0#u32 s0) := by rw [stash_stash, ← cam]
  rw [s0eq] at tg
  obtain ⟨t0, run0, rfl⟩ := run_stash mem nonzero
    (fun d' sg' dec' seg' => by
      rw [hdec] at dec'
      cases Library.ok_inj dec'
      exact noSyn sg' seg')
    ((TcpLayerTakeGeneral.take_general_effect mem _ net bytes sy false _ r1 _).mp tg)
  refine ⟨stash 0#u32 s0, t0, ?_, TcpLayerTakeGeneral.of_run_with_mtu mem run0, ?_⟩
  · have e := obsEq_stash 0#u32 obs0
    rw [stash_stash, stash_stash] at e
    have back : stash 0#u32 (TcpLayerStepClock.stepped s now) = TcpLayerStepClock.stepped s now := by
      rw [← zero]; unfold TcpLayerStepClock.stepped; split <;> rfl
    rwa [back] at e
  · have e := obsEq_stash 0#u32 obs1
    have keep : stash 0#u32 t0 = t0 := by
      have k := run_keep mem run0
      rw [show (stash 0#u32 s0).cookie_ack_mtu = 0#u32 from rfl] at k
      rw [← k]
    rw [stash_stash, keep] at e
    exact e
