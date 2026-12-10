import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow stepped effNow_val stepped_clock)
open TcpLayerTopTimersTickSlot (SlotInv ActiveAt slotInv_of_invs)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersOfferRow

variable {cookieKey : Option TcpCookieKey}

section Helpers

variable {cookieKey : Option TcpCookieKey}

variable {B E : Type}
  (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem plan_ack_not_occupies (row : conn.Conn B E) (plan : output.Plan)
    (h : output.Conn.plan_ack bR bM eR eM row = ok (some plan)) :
    ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false := by
  obtain rfl := TcpEffect.plan_ack_some _ _ _ _ h
  exact ack_not_occupies

end Helpers

section OfferDischarge

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Receipt for the idle-restart congestion reduction step (`restart_after_idle = ok (true, restarted)`
→ `plan_row = ok (PLAN_AGAIN, restarted, built)`), parameterized over the RFC
`CongestionStepOk` after IPv4 Source Quench. -/
def IdleRestartReceipt (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {plan : output.Plan} (now : U64),
    TcpTopRel mem laws config key cookieKey s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i row →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back) →
    s.clock = effNow s now →
    row.owes = true → row.reset = .None →
    user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false →
    output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) →
    plan.text > 0#u64 →
    output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (effNow s now) = ok (true, restarted) →
    let s' : Tcp M Bf Rn Rw Ow := { s with rows := back (some restarted) }
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ esIdle cs',
      TcpTopRel mem laws config key cookieKey s' (l ++ esIdle) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey s' cs' (l ++ esIdle) ∧
      NotBeforeInv mem laws s' cs' (l ++ esIdle) ∧
      DueInv mem laws s' cs' (l ++ esIdle) ∧
      r.At (effNow s now).val esIdle ∧
      OnTime r l esIdle (effNow s now).val (effNow s now).val

/-- Receipt for the due non-deferred branch of `Tcp.offer` before `offerTail`,
discharged directly by `TcpLayerTopTimersTickRtoOk.offer_due_records`. -/
def DueOfferReceipt (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} (now : U64),
    TcpTopRel mem laws config key cookieKey s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey s cs l →
    NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s i row →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back) →
    (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 →
    let eff := effNow s now
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let clockEvents : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    ∃ ticked planned planBack esTick cs',
      Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = TcpLayerTopTimersProgress.offerTail mem ticked i (TcpLayerStepClock.clockAt now) planned planBack ∧
      SlotSome mem ticked i planned ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows i = ok (some planned, planBack) ∧
      ticked.clock = eff ∧
      TcpTopRel mem laws config key cookieKey ticked ((l ++ clockEvents) ++ esTick) h ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog ((l ++ clockEvents) ++ esTick)) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      NotBeforeInv mem laws ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      DueInv mem laws ticked cs' ((l ++ clockEvents) ++ esTick) ∧
      r.At eff.val esTick ∧
      OnTime r (l ++ clockEvents) esTick eff.val eff.val ∧
      r.At (r.clock l now) clockEvents ∧
      OnTime r l clockEvents (r.clock l now) (r.clock l now)

end OfferDischarge
end TcpLayerTopTimersOfferRow
