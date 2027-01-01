import UdpLayer.Top.Join.ReportPullMeets
import UdpLayer.Top.Join.Learned
import UdpLayer.Top.Join.Resolution

/-! UDP resolution and lesson callbacks preserve the addressed report
history while using the original UDP events. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}
variable {c : Cfg} {facts : Facts} {n : Usize}

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem
local notation "UdpLayer" => Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal mem

abbrev UdpReportPullRel (mem : memory.Memory X M P R AD) (c : Cfg) (facts : Facts) (n : Usize) :=
  UdpPullRel facts (fun s l h => ∃ q tagged, StableCallRel mem c facts n s l h q tagged)

private theorem udp_report_pull_append {s next : Udp X M P R AD}
    {log : List UdpPullEvent} {history : List UdpPullHistoryItem}
    {events : UdpBaseLog} {step : List UdpBaseHistoryItem}
    (before : UdpReportPullRel mem c facts n s log history)
    {q tagged} (nextRelated : StableCallRel mem c facts n next
      (udpPullLog log ++ events) (projectUdpHistory history ++ step) q tagged) :
    UdpReportPullRel mem c facts n next (log ++ events.map .base) (history ++ step.map liftUdpHistory) := by
  obtain ⟨kept, _, _, prior⟩ := before
  refine ⟨kept_append_udp_base kept prior.1.kept nextRelated.1.kept, q, tagged, ?_⟩
  simpa only [udpPullLog_append, udpPullLog_map_base, projectUdpHistory_append, projectUdpHistory_lift] using nextRelated

/-- The native failure callback takes the original failure notice and
refills the same report slot in the enlarged history. -/
theorem udp_report_pull_failed
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s : Udp X M P R AD} {history : List UdpPullHistoryItem} (now : U64) (token : U128)
    (related : ∃ log, UdpReportPullRel mem c facts n s log history) :
    ∃ next, (UdpLayer).failed_v6 s now token = ok next ∧
      ∃ log, UdpReportPullRel mem c facts n next log (history ++ [.failed token.val]) := by
  obtain ⟨log, before⟩ := related
  obtain ⟨_, _, stable⟩ := before.2
  obtain ⟨next, after, tagged, es, run, advanced, _, noDebt⟩ := stable.1.failed metaLaw payload rows now token
  have preserves : after.ReportSlotSound := by
    intro empty
    apply noDebt
    cases slot : next.send_error with
    | none => rfl
    | some reason => rw [advanced.sim.errs, slot] at empty; cases empty
  refine ⟨next, run, log ++ (.notice (.failed token.val) :: es).map .base, ?_⟩
  exact udp_report_pull_append before (step := [.failed token.val]) ⟨advanced, preserves⟩

/-- The native wait and defer mark exactly the IPv6 output of the prepare
and extend the projection by the original waiting notice. -/
theorem udp_report_pull_waiting
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s₀ s : Udp X M P R AD} {h₀ h : List UdpPullHistoryItem} {now : U64} {hd : layer.Header Rd}
    (token : U128)
    (before : ∃ log, UdpReportPullRel mem c facts n s₀ log h₀)
    (prepare : (UdpLayer).prepare s₀ now = ok (some hd, s))
    (ipv6 : ∃ address, hd.requested.destination = .V6 address)
    (related : ∃ log, UdpReportPullRel mem c facts n s log h) :
    ∃ marked deferred, (UdpLayer).waiting_for_v6 s token = ok marked ∧
      (UdpLayer).deferred marked now = ok deferred ∧
      ∃ log, UdpReportPullRel mem c facts n deferred log
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨_, _, _, _, before, _⟩ := before
  obtain ⟨log, ready⟩ := related
  obtain ⟨_, _, current, stable⟩ := ready.2
  obtain ⟨_, family⟩ := ipv6
  obtain ⟨marked, deferred, q, tagged, wait, defer, after, preserved⟩ :=
    current.waiting_after_prepare before.sim metaLaw payload rows prepare family token
  refine ⟨marked, deferred, wait, defer, log ++ [.base (.notice (.waiting token.val))], ?_⟩
  exact udp_report_pull_append ready (step := [.waiting token.val, .deferred (callTime now)])
    ⟨after, preserved stable⟩

/-- Reading a Too Big lesson keeps the complete addressed history. -/
theorem udp_report_pull_learns_quiet
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (good : ∀ s l h q tagged, StableCallRel mem c facts n s l h q tagged →
      ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet UdpTakes (udpLearns mem)
      (fun s h => ∃ log, UdpReportPullRel mem c facts n s log h)
      valid (fun s => s.too_big) (fun s => { s with too_big := none }) := by
  have prior := udp_resolution_learns_quiet good
  exact
    { learned := prior.learned
      keeps := fun ⟨log, kept, q, tagged, related, stable⟩ => by
        refine ⟨log, kept, q, tagged, { related with sim := ?_ }, stable⟩
        cases related.sim
        constructor <;> assumption
      valid_of := fun ⟨_, _, _, _, related⟩ read => good _ _ _ _ _ related _ read
      held := prior.held
      held_refused := prior.held_refused
      release := prior.release
      refused := prior.refused }

#print axioms udp_report_pull_failed
#print axioms udp_report_pull_waiting
#print axioms udp_report_pull_learns_quiet

end UdpLayerTop
