import StackProofs.Top.Glue.PollNetTraceReached
import StackProofs.Top.Glue.PollSegmentsPlaced

/-! # The segments of one native step, from the records of the layers

`SegmentsPlaced.of_step` at the records of a reached state: what one native step adds to them places its segments. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open StackHeadlineJoin StackIpTold
open IpLayerTop LinkLayerForm
open TcpLayerTopJoin (project LayerEvSettle TcpSettleEv)
open TcpProtoSpec.HostCalls (CallsEv)

set_option autoImplicit false

namespace StackGlue.Poll

/-- TCP's log hands up and down what its events do, settlements and report pulls aside. -/
private theorem flatMap_project {C : Type} (f : CallsEv fictionet_interface_datagrams.IcmpMessage → List C)
    (flush : ∀ t nm, f (.flushAbort t nm) = []) (log : List TcpSettleEv) :
    (project log).flatMap f = log.flatMap fun | .base e => f e | _ => [] := by
  rw [project, List.flatMap_assoc]
  refine List.flatMap_congr fun e _ => ?_
  cases e <;> simp [TcpLayerTopJoin.TcpSettleEv.toBase, flush]

variable {p : PublicProfile} {m : PublicModel p}

/-- **What one step adds** to the records of a reached state places its segments. -/
theorem PublicCrossed.segments_placed {Ab Rq Ur Q A : Type} (crossed : PublicCrossed p m)
    {linkLog link ipLog ip tcpLog tcp H} {udp : List (Calls.Ev _ Ab Rq Ur _ _ Q A _)}
    (linkKept : Kept m.base.link.r₁ _root_.Link.Calls.linkReading (m.linkLog ++ linkLog) (m.linkEvents ++ link))
    (ipKept : Kept (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix) RfcFormIpReading.ipReading
      (m.ipLog ++ ipLog) (m.ipEvents ++ ip))
    (tcpKept : Kept (TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu m.base.tcpKey m.base.cookieKey)
      TcpLayerTopJoin.tcpReadingWithSettle (m.tcpLog ++ tcpLog) (m.tcpEvents ++ tcp))
    (lower : LinkedRecords link ip) (upper : LinkedRecords (unlesson ipLessonCall ipLessonAnswer ip) H)
    (merged : Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL H tcp udp)
    (answered : ∀ asked, .down (.request asked) ∈ tcp → ∃ why, .unsent why ∈ tcp)
    (one : NoUnitAbove ip ∨ (downs H).length ≤ 1) :
    SegmentsPlaced m.base.ipCfg m.base.linkCfg tcpLog tcp ipLog linkLog := by
  have linkWas := crossed.lower.lower
  rw [m.base.linkRfc] at linkWas linkKept
  obtain ⟨tcpBelow, -, -, tcpDown⟩ := crossed.tcp.step tcpKept
  obtain ⟨ipBelow, ipAbove, ipUp, ipDown⟩ := crossed.ip.step ipKept
  obtain ⟨-, linkAbove, linkUp, -⟩ := linkWas.step linkKept
  obtain ⟨_, ipRuns⟩ := ipKept.allowed
  obtain ⟨_, linkRuns⟩ := linkKept.allowed
  refine .of_step ((flatMap_project _ (fun _ _ => rfl) _).trans tcpBelow)
    ((flatMap_project _ (fun _ _ => rfl) tcpLog).symm ▸ tcpDown) (fun e here => ?_) (fun e here => ?_)
    ipBelow ipAbove ipUp ipDown linkAbove linkUp lower upper merged answered one
  · obtain ⟨_, _, _, before, step⟩ := LinkMtu.runs_mem ipRuns (List.mem_append_right _ here)
    exact ⟨_, _, fun least => ipNativeRoutedRuns_atLeast68 least before, step⟩
  · obtain ⟨_, _, _, before, step⟩ := LinkMtu.runs_mem linkRuns (List.mem_append_right _ here)
    exact ⟨_, _, runs_owe_notices before, step⟩

end StackGlue.Poll
