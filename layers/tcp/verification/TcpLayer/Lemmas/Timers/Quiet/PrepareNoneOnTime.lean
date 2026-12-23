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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Quiet.ProgressClause4Quiet
import TcpLayer.Lemmas.Timers.Wake.AcksQuiet
import TcpLayer.Lemmas.Timers.Wake.Step.RecoverableOfRelDueAtSync
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRecoverable TcpLayerTopTimersWake TcpLayerTopTimersChosen
open TcpLayerStepClock
  TcpLayerTopTimersWakeStep TcpLayerTopTimersProgress TcpLayerTopTimersBurstRows
  TcpLayerTopTimersBurstHost TcpLayerTopTimersReset TcpLayerTopTimersDeferred
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec sub0_val)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `prepare` that gives nothing leaves no ACK due at its time. -/
theorem prepare_none_acks {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l l' : List (CallsEv Msg)} {h : List LayerEv} {cs' : Nat → List (Inc Msg)}
    (now : U64) (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (queue : HostQueueInv mem laws s' l') (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs' l') :
    AcksQuiet deviceMtu laws s' cs' l' (max s.clock.val (callTime now) + 1) := by
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
  obtain ⟨_, _, _, hnone⟩ := choose_len_facts mem laws.rows s s' now none count hcnt
    hRel.clock_inv.clock_lt_far hcl
  obtain ⟨_, _, hdef_clk', _, _⟩ := hnone rfl
  intro i row inc hact
  by_cases hdef : isDefRow ((s'.deferred_mask &&& DEFERRED_ROWS) != 0#u8) row
  · left
    have hdm_ne : s'.deferred_mask ≠ 0#u8 := by
      intro h0; have := hdef.1; rw [h0] at this
      have h0' : (0#u8 &&& DEFERRED_ROWS) = 0#u8 := by
        apply UScalar.eq_of_val_eq; rw [UScalar.val_and]; change (0 &&& DEFERRED_ROWS.val) = 0; simp
      rw [h0'] at this; simp at this
    rw [← (hdef_clk' hdm_ne).2]
    exact queue.deferred_row_logged i row hact.1 hact.2.1 hdef.2
  · right
    obtain ⟨how, _, hack⟩ := prepare_none_quiet mem now hRel hprep i row hact.1 hdef
    refine ⟨fun hcl _ _ ⟨_, ready⟩ => ?_, fun hne => hack hne⟩
    have ho := ready.resolve_right fun bit =>
      hdef ⟨bne_iff_ne.mpr (queue.deferred_rows_sync ⟨i, row, hact.1, hcl, bit⟩), bit⟩
    rcases how with how | hreset
    · rw [how] at ho; cases ho
    · -- A row that owes its abort reset is CLOSED.
      exact absurd (rows.live_no_reset i row hact.1 hcl) hreset.1

/-- For the `o = none` branch of `prepare_step`: `OnTime r l es (r.clock l now + 1) (r.clock l now)`
follows directly from `prepare_none_quiet` + `recoverable_of_rel_due_at_sync`. -/
theorem prepare_none_onTime {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (none, s'))
    (hRel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h)
    (hot0 : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)) :
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l es
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now + 1)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  intro hrec
  have hrec' := hot0 hrec
  obtain ⟨cs', hR', hRows', _, hDue'⟩ := hRel'.witness
  obtain ⟨_, _, hRows, _, _⟩ := hRel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  have hcl := prepare_none_inv mem laws.rows s s' now count hcnt hRel.clock_inv.clock_lt_far hprep
  obtain ⟨_, _, _, hnone⟩ := choose_len_facts mem laws.rows s s' now none count hcnt
    hRel.clock_inv.clock_lt_far hcl
  obtain ⟨hclk'_le, _, _, _, _⟩ := hnone rfl
  have hrclk : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max s.clock.val (callTime now) := by
    unfold Machines.Rfc.clock; rw [← hRel.clock_inv.clock_eq]; omega
  have hclk'_le_r : s'.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
    rw [hrclk]; exact hclk'_le
  have hrec_lat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable (l ++ es)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) :=
    recoverable_mono_le (by rw [← hRel'.clock_inv.clock_eq]; exact hclk'_le_r) hrec'
  apply recoverable_of_rel_due_at_sync hRel'.clock_inv hRel'.host_queue hR' hRows' hDue'
    (by omega) hrec_lat
  rw [hrclk]
  exact (prepare_none_acks now hRel hprep hRel'.host_queue hRows').rows

#print axioms prepare_none_onTime
end TcpLayerTopTimersQuiet
