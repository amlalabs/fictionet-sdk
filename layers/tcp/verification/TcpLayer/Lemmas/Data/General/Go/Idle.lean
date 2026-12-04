import TcpLayer.Lemmas.Data.General.Proc.Host
import TcpLayer.Lemmas.Data.General.Go.TakesText
import TcpLayer.Lemmas.Data.General.Classify.Run
import TcpLayer.Lemmas.Data.General.OpenBranch
import TcpLayer.Lemmas.Data.General.Go.Text.Open
import TcpLayer.Lemmas.Data.General.Go.Text.Recv
import TcpLayer.Lemmas.Data.General.Go.Text.Urg
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.Arrive.Ack
import TcpLayer.Lemmas.Data.Proc.Burst
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Handshake.Reclaim
import TcpLayer.Lemmas.Data.General.Go.Syns
import TcpLayer.Lemmas.Data.Arrive.Prep
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Specs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Handshake.StatusSet.ArmIdle
import TcpLayer.Lemmas.Calls
import TcpLayer.Lemmas.Close.Arrive.Untaken
import TcpLayer.Lemmas.Data.General.Go.Text.Zero
import TcpLayer.Lemmas.Data.General.Go.Text.Bounds
import TcpLayer.Lemmas.Data.General.Go.Out
/-! # TcpLayerTopDataGeneralGo: IdleView and IdleClauses -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section SliceTsSync
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopFrame (Fld)
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The fields of a row that the retransmission, idle and clock clauses of `ProcRowOk`
read, equal in `c` and `d`: the steps of the slice's run after `heard` keep them. -/
structure IdleView (c d : conn.Conn B E) : Prop where
  state : d.state = c.state
  idle : d.idle = c.idle
  keep_alive_owed : d.keep_alive_owed = c.keep_alive_owed
  keep_alive_ms : d.keep_alive_ms = c.keep_alive_ms
  user_timeout_ms : d.user_timeout_ms = c.user_timeout_ms
  send : d.send = c.send
  keep_alive_from : d.keep_alive_from = c.keep_alive_from
  probes_unanswered : d.probes_unanswered = c.probes_unanswered
  rtt : d.rtt = c.rtt
  probe_answered : d.probe_answered = c.probe_answered
  outstanding_since : d.outstanding_since = c.outstanding_since
  last_heard : d.last_heard = c.last_heard
  keep_alive_at : d.keep_alive_at = c.keep_alive_at
  user_timeout_at : d.user_timeout_at = c.user_timeout_at
  now : d.now = c.now
  idle_timer : d.timers.idle = c.timers.idle
  retransmit : d.timers.retransmit = c.timers.retransmit
  reopen : d.reopen = c.reopen
  retrans : d.retrans = c.retrans
  send_cold : d.send_cold = c.send_cold
  last_keep_alive : d.last_keep_alive = c.last_keep_alive

theorem IdleView.trans {c d e : conn.Conn B E} (h1 : IdleView c d) (h2 : IdleView d e) :
    IdleView c e :=
  ⟨h2.state.trans h1.state, h2.idle.trans h1.idle, h2.keep_alive_owed.trans h1.keep_alive_owed,
    h2.keep_alive_ms.trans h1.keep_alive_ms, h2.user_timeout_ms.trans h1.user_timeout_ms,
    h2.send.trans h1.send, h2.keep_alive_from.trans h1.keep_alive_from,
    h2.probes_unanswered.trans h1.probes_unanswered, h2.rtt.trans h1.rtt,
    h2.probe_answered.trans h1.probe_answered, h2.outstanding_since.trans h1.outstanding_since,
    h2.last_heard.trans h1.last_heard, h2.keep_alive_at.trans h1.keep_alive_at,
    h2.user_timeout_at.trans h1.user_timeout_at, h2.now.trans h1.now,
    h2.idle_timer.trans h1.idle_timer, h2.retransmit.trans h1.retransmit,
    h2.reopen.trans h1.reopen, h2.retrans.trans h1.retrans, h2.send_cold.trans h1.send_cold,
    h2.last_keep_alive.trans h1.last_keep_alive⟩

/-- The idle-timer clauses of `ProcRowOk` (`NotBeforeInv.idle_deadlines_exact` on an
idle row, `user_timeout_valid`, `idle_positive_and_eligible`) for the row `d`. -/
structure IdleClauses (d : conn.Conn B E) : Prop where
  idle_min : d.timers.idle.val = min d.keep_alive_at.val d.user_timeout_at.val
  ka_exact : d.keep_alive_at.val = keepAliveDeadline d
  ut_exact : d.user_timeout_at.val = userTimeoutDeadline d
  ut_valid : d.user_timeout_at ≠ seq.FAR →
    d.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple d.state ∧
    (d.send.una.val < d.send.max.val ∨ (d.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ d.probes_unanswered.val))
  idle_pos : d.timers.idle ≠ seq.FAR →
    IdleEligibleOrUserTimeoutActive d ∧ ∃ t_arm, t_arm ≤ d.now.val ∧ t_arm < d.timers.idle.val

theorem IdleClauses.congr {c d : conn.Conn B E} (v : IdleView c d) (h : IdleClauses c) :
    IdleClauses d := by
  have hka : keepAliveDeadline d = keepAliveDeadline c := by
    simp only [keepAliveDeadline, v.state, v.keep_alive_owed, v.keep_alive_ms, v.send,
      v.keep_alive_from, v.probes_unanswered, v.rtt, v.last_keep_alive]
  have hut : userTimeoutDeadline d = userTimeoutDeadline c := by
    simp only [userTimeoutDeadline, v.state, v.user_timeout_ms, v.send, v.probe_answered,
      v.outstanding_since, v.keep_alive_ms, v.probes_unanswered, v.last_heard, v.keep_alive_from,
      v.rtt]
  have hel : IdleEligibleOrUserTimeoutActive d ↔ IdleEligibleOrUserTimeoutActive c := by
    simp only [IdleEligibleOrUserTimeoutActive, v.idle, v.keep_alive_at, v.keep_alive_ms,
      v.keep_alive_owed, v.state, v.send, v.user_timeout_at, v.user_timeout_ms, v.probe_answered,
      v.probes_unanswered]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [v.idle_timer, v.keep_alive_at, v.user_timeout_at]; exact h.idle_min
  · rw [hka, v.keep_alive_at]; exact h.ka_exact
  · rw [hut, v.user_timeout_at]; exact h.ut_exact
  · rw [v.user_timeout_at, v.user_timeout_ms, v.state, v.send, v.keep_alive_ms,
      v.probes_unanswered]
    exact h.ut_valid
  · rw [hel, v.idle_timer, v.now]; exact h.idle_pos

/-- `heard` on an idle row (`layers/tcp/src/alive.rs`): it clears the keep-alive debt,
sets the last-heard and keep-alive times to now and re-arms the idle timer
(`arm_idle_full_spec`), which then meets the idle-timer clauses. -/
theorem heard_on_clauses {c2 c3 : conn.Conn B E}
    (hka_ms : c2.keep_alive_ms = seq.FAR ∨
      (1 ≤ c2.keep_alive_ms.val ∧ c2.keep_alive_ms.val ≤ seq.FAR.val / 4))
    (hut_ms : c2.user_timeout_ms = seq.FAR ∨
      (1 ≤ c2.user_timeout_ms.val ∧ c2.user_timeout_ms.val ≤ seq.FAR.val / 4))
    (hon : c2.idle = .On) (hnboth : ¬ (c2.keep_alive_ms = seq.FAR ∧ c2.user_timeout_ms = seq.FAR))
    (hiss : c2.send.iss.val ≤ c2.send.una.val) (hos : c2.outstanding_since.val ≤ c2.now.val)
    (hrun : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3) :
    c3.keep_alive_owed = .No ∧ c3.keep_alive_from = c2.now ∧ c3.last_heard = c2.now ∧
    IdleClauses c3 := by
  let heardRow : conn.Conn B E :=
    { c2 with incarnation := {
        c2.incarnation with
        keep_alive_owed := .No
        probes_unanswered := 0#u8
        last_heard := c2.now
        keep_alive_from := c2.now } }
  have hheard : alive.Conn.heard iR iM eR eM c2 c2.now =
      alive.Conn.arm_idle iR iM eR eM heardRow := by
    unfold alive.Conn.heard
    rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok]
    simp only [hon, ↓reduceIte, heardRow]
  rw [hheard] at hrun
  obtain ⟨ka, ut, idle1, w, harm, hmin, -, -, -, -, hka, hut, hutv, hidle⟩ :=
    TcpLayerTopHandshakeStatusSet.arm_idle_full_spec iR iM eR eM heardRow
      hka_ms hut_ms ⟨fun h => (nomatch hon.symm.trans h), fun h => absurd h hnboth⟩
      (fun _ => rfl) (fun _ => hiss) (fun _ => ⟨Nat.le_refl _, hos, Nat.le_refl _⟩)
  rw [harm] at hrun
  obtain rfl := TcpLayerArrive.ok_inj hrun
  exact ⟨rfl, rfl, rfl, ⟨hmin, hka, hut, hutv, hidle⟩⟩

end SliceTsSync

end TcpLayerTopDataGeneralGo
