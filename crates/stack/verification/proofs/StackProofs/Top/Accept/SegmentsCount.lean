import StackProofs.Acceptance.ResetsFirst
import StackProofs.Lemmas.TookMem
import StackProofs.Top.Accept.TcpUnits

/-! # IP's record has one packet for each segment that TCP handed down

`segments_counted`: also for those that IP refused. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {m : PublicModel p}

private def numberOf : FictionetSpec.Ip.Host.Whole.FromTransport → Option Nat
  | .send packet | .request packet => some packet.protocol
  | _ => none

theorem segments_counted (crossed : PublicCrossed p m) {s : Settings} (is : s.ip = m.base.ipCfg) :
    segmentsIn s m.ipLog = (m.tcpLog.flatMap (TcpLayerTopJoin.openResolutionFormWithSettle m.base.tcpCfg m.base.mtu
      m.base.tcpKey m.base.cookieKey).down).length := by
  have all : (requestsDown m.tcpEvents).length = (downs m.tcpEvents).length := by
    refine List.filterMap_length_eq_length.mpr fun item handed => ?_
    obtain ⟨o, _, read⟩ := LinkMtu.forall₂_mem_left crossed.tcp.down handed
    cases item <;> first | rfl | exact (read : False).elim
  refine Eq.trans ?_ (all.trans crossed.tcp.down.length_eq)
  have protocols := tookAbove_filterMap (rd := RfcFormIpReading.ipReading) (f := numberOf)
    (g := fun asked => asked.request?.map (·.protocol.val)) (fun _ x => by
      rcases x with _ | (((_ | _) | _) | _) | (_ | _ | _ | _ | _ | _ | _) | _ <;> rfl) rfl [] m.ipEvents
  rw [← crossed.ip.above] at protocols
  have counted := congrArg (List.countP (· == 6)) protocols
  rw [← tcp_requests crossed, ← List.countP_eq_length_filter]
  unfold segmentsIn requestsAbove
  rw [← is, List.countP_filterMap, List.countP_filterMap] at counted
  rw [List.countP_filterMap]
  refine Eq.trans (List.countP_congr fun x _ => ?_) (counted.trans (List.countP_congr fun x _ => ?_))
  · cases x <;> simp [numberOf]
  · cases x <;> simp [Asked.request?, UScalar.eq_equiv]

end StackAccept
