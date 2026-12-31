import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Timers.Tick.TimerMade
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Cubic.CubicTargetIncreaseLeLargestWindow
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowTickOfferAndPreparePlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- `RowsInvPlus` upgrade of `TcpLayerTopTimersOfferRow.IdleRestartReceipt`. -/
def IdleRestartReceiptPlus (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    {plan : output.Plan} (now : U64),
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInvPlus mem laws config key cookieKey deviceMtu s cs l →
    NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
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
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ esIdle cs',
      TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ esIdle) h ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ esIdle)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu s' cs' (l ++ esIdle) ∧
      NotBeforeInv deviceMtu mem laws s' cs' (l ++ esIdle) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ esIdle) ∧
      MadeAt r (effNow s now).val esIdle ∧
      OnTime r l esIdle (effNow s now).val (effNow s now).val

theorem restart_after_idle_total_local
    (row : conn.Conn Bf Rn) (now : U64)
    (hmss : row.incarnation.congestion.mss.val ≤ 65535) :
    ∃ (reduced : Bool) (row2 : conn.Conn Bf Rn),
      output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row now = ok (reduced, row2) ∧
      (reduced = false → ∃ cc, row2 = { row with incarnation.cc := cc } ∧
        (cc.cubic.epoch_active = true → cc.cubic = row.cc.cubic)) ∧
      (reduced = true →
        row2.incarnation.congestion.cwnd.val = initialWindow row2.incarnation.congestion.mss.val ∧
        row2.incarnation.congestion.mss = row.incarnation.congestion.mss ∧
        row2.owes = row.owes ∧ row2.reset = row.reset ∧ row2.now = row.now) ∧
      (row.incarnation.congestion.cwnd.val ≤ initialWindow row.incarnation.congestion.mss.val →
        reduced = false) := by
  cases first : row.incarnation.retrans.first_handoff with
  | Deferred =>
    exact ⟨false, row, (TcpEffect.restart_after_idle_effect ..).mpr (.put_off first),
      fun _ => ⟨row.cc, rfl, fun _ => rfl⟩, nofun, fun _ => rfl⟩
  | None =>
  obtain ⟨initial, hinitial, _⟩ :=
    TcpLayerTopTimersEmitSent.initial_window_spec row.incarnation.congestion.mss hmss
  by_cases small : row.incarnation.congestion.cwnd ≤ initial
  · refine ⟨false, row, ?_, fun _ => ⟨row.cc, rfl, fun _ => rfl⟩,
      fun yes => by contradiction, fun _ => rfl⟩
    exact (TcpEffect.restart_after_idle_effect
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row now _).mpr (.unchanged first hinitial small)
  obtain ⟨idle, hidle, _⟩ := TcpLayerTopTimersPlan.sub0_exists now row.incarnation.last_send
  obtain ⟨rto, hrto, _⟩ := TcpEffect.rto_ms_exists
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  cases halg : row.settings.algorithm with
  | Reno =>
    obtain ⟨c2, hc2, hcwnd, hss, hmss', hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.idle_restart_spec row.incarnation.congestion idle rto hmss
    have hrun := (TcpEffect.restart_after_idle_effect
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row now _).mpr (.reno first hinitial small hidle hrto halg hc2)
    refine ⟨decide (c2.cwnd < row.incarnation.congestion.cwnd),
      { row with incarnation.congestion := c2, incarnation.cc := row.incarnation.cc }, hrun, ?_, ?_, ?_⟩
    · intro hfalse
      have hnotlt : ¬ c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_false_iff_not] using hfalse
      have hle : c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.min_le_right _ _; exact Nat.le_refl _]
      have hcwndEq : c2.cwnd = row.incarnation.congestion.cwnd := UScalar.eq_of_val_eq (by omega)
      have hcEq : c2 = row.incarnation.congestion := by
        have hhy := TcpLayerTopTimersEmitSent.idle_restart_hystart hc2
        cases c2; cases hc0 : row.incarnation.congestion
        simp only [hc0] at hcwndEq hss hmss' hrec hrv hda hrp hre hhy
        subst hcwndEq hss hmss' hrec hrv hda hrp hre hhy; rfl
      exact ⟨row.incarnation.cc, by rw [hcEq], fun _ => rfl⟩
    · intro htrue
      have hlt : c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using htrue
      have hiw : c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
        rw [hcwnd] at hlt ⊢
        split at hlt
        · rename_i hgt; rw [ite_eq_left hgt]; omega
        · omega
      exact ⟨by simpa [hmss'] using hiw, hmss', rfl, rfl, rfl⟩
    · intro hleIw
      have hge : row.incarnation.congestion.cwnd.val ≤ c2.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.le_min.mpr ⟨hleIw, Nat.le_refl _⟩; exact Nat.le_refl _]
      exact decide_eq_false (by change ¬ (c2.cwnd.val < row.incarnation.congestion.cwnd.val); omega)
  | Cubic =>
    obtain ⟨c2, cb2, hc2, hcwnd, hss, hmss', hrec, hrv, hda, hrp, hre⟩ :=
      TcpLayerTopTimersEmitSent.cubic_idle_restart_spec
        row.incarnation.congestion row.incarnation.cc.cubic idle rto hmss
    have hrun := (TcpEffect.restart_after_idle_effect
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row now _).mpr (.cubic first hinitial small hidle hrto halg hc2)
    refine ⟨decide (c2.cwnd < row.incarnation.congestion.cwnd),
      { row with incarnation.congestion := c2, incarnation.cc := { cubic := cb2 } }, hrun, ?_, ?_, ?_⟩
    · intro hfalse
      have hnotlt : ¬ c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_false_iff_not] using hfalse
      have hle : c2.cwnd.val ≤ row.incarnation.congestion.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.min_le_right _ _; exact Nat.le_refl _]
      have hcwndEq : c2.cwnd = row.incarnation.congestion.cwnd := UScalar.eq_of_val_eq (by omega)
      have hcEq : c2 = row.incarnation.congestion := by
        have hhy := TcpLayerTopTimersEmitSent.cubic_idle_restart_hystart hc2
        cases c2; cases hc0 : row.incarnation.congestion
        simp only [hc0] at hcwndEq hss hmss' hrec hrv hda hrp hre hhy
        subst hcwndEq hss hmss' hrec hrv hda hrp hre hhy; rfl
      refine ⟨{ cubic := cb2 }, by rw [hcEq], ?_⟩
      intro active
      change cb2.epoch_active = true at active
      obtain ⟨_, stopped, kept⟩ := TcpLayerCubic.cubic_idle_restart_rfc _ _ _ _ _ _ hc2
      by_cases gap : idle.val > rto.val
      · rw [(stopped gap).1] at active
        cases active
      · exact (kept (Nat.le_of_not_gt gap)).2
    · intro htrue
      have hlt : c2.cwnd.val < row.incarnation.congestion.cwnd.val := by
        simpa [decide_eq_true_eq] using htrue
      have hiw : c2.cwnd.val = initialWindow row.incarnation.congestion.mss.val := by
        rw [hcwnd] at hlt ⊢
        split at hlt
        · rename_i hgt; rw [ite_eq_left hgt]; omega
        · omega
      exact ⟨by simpa [hmss'] using hiw, hmss', rfl, rfl, rfl⟩
    · intro hleIw
      have hge : row.incarnation.congestion.cwnd.val ≤ c2.cwnd.val := by
        rw [hcwnd]; split <;> [exact Nat.le_min.mpr ⟨hleIw, Nat.le_refl _⟩; exact Nat.le_refl _]
      exact decide_eq_false (by change ¬ (c2.cwnd.val < row.incarnation.congestion.cwnd.val); omega)

end RowTickOfferAndPreparePlus
end TcpLayerTopRowsInvPlusPrepare
