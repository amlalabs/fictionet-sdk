import StackProofs.Acceptance.Written.Windows

/-! # TCP's rules allow a log of steps

`allowed`: when each step follows from those before it, and the log keeps what `Kept` says, then the log keeps every rule of one
connection. So to show that a log written by hand could stand in a record, Lean has only to decide these two. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses
open TcpProtoSpec.Satisfiable (lp rp ackCountOk_of_bounded)

set_option autoImplicit false

namespace StackAccept.Written

open HeldBack (Msg host key agreed)

variable {steps : List Move}

theorem entry_of_event {l : Log} {pe : List Event × Event} (mem : pe ∈ withPrefix (proj l)) :
    ∃ i e, l[i]? = some e ∧ e.event? = some pe.2 ∧ pe.1 = proj (l.take i) := by
  obtain ⟨rest, is⟩ := prefix_split (withPrefix_is _ ▸ mem)
  obtain ⟨front, back, rfl, old, new⟩ := List.filterMap_eq_append_iff.mp (show List.filterMap Entry.event? l = _ from is)
  obtain ⟨quiet, e, after, rfl, none_, found, -⟩ := List.filterMap_eq_cons_iff.mp new
  refine ⟨(front ++ quiet).length, e, by simp, found, ?_⟩
  rw [← List.append_assoc, List.take_left, proj, List.filterMap_append, old, List.filterMap_eq_nil_iff.mpr none_, List.append_nil]

theorem events (fits : Follows steps) : ∀ pe ∈ withPrefix (proj (logOf steps)), EventOk exNet (host key) agreed pe := by
  intro pe mem
  obtain ⟨i, e, found, is, before⟩ := entry_of_event mem
  obtain ⟨_, _⟩ := pe
  cases before
  obtain ⟨s, at_, rfl⟩ := from_move found
  have fit := fits i (List.getElem?_eq_some_iff.mp at_).1 s at_
  cases s <;> cases is <;> exact fit

theorem ports : ConnectionPortsOk (proj (logOf steps)) := by
  have all {x : UInt16 × UInt16} (mem : x ∈ (proj (logOf steps)).filterMap fun
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none) : x = (lp, rp) := by
    obtain ⟨_, mem, is⟩ := List.mem_filterMap.mp mem
    obtain ⟨_, mem, found⟩ := List.mem_filterMap.mp mem
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp mem
    cases s <;> cases found <;> simp only [goes_ports, comes_ports, Option.some.injEq, reduceCtorEq] at is <;> exact is.symm
  exact fun x first y second => (all first).trans (all second).symm

theorem isnKeyed : IsnKeyedOk host := by
  refine ⟨fun _ _ => rfl, ⟨key, Std.Array.repeat 32#usize 1#u8, exNet, lp, rp, by decide +kernel⟩,
    ⟨key, exNet, exNet, lp, rp, lp, rp + 1, by decide +kernel, by decide +kernel⟩⟩

private theorem valid : tcpEndpointConfig.Valid := by
  simp [EndpointConfig.Valid, tcpEndpointConfig, Threshold.lt]
  norm_num

/-- **TCP's rules allow the log of the steps** when each step follows and the log keeps what `Kept` says. -/
theorem allowed (fits : Follows steps) (k : Kept (logOf steps)) :
    EndpointTraceUntimed host key exNet 0 tcpEndpointConfig agreed (logOf steps) :=
  ⟨shape, k.in_order, valid, rfl,
    ⟨ports, by decide, by decide, nofun, by decide, by decide, k.eventTimes, nofun, fun _ => ⟨isnClockOk_exact 0, isnKeyed⟩,
      ackCountOk_of_bounded _ _ k.acks, events fits⟩,
    rttClear, ⟨k.retransmitTiming, k.expiry⟩, k.timeoutResend, k.rttSamples, k.rttPerRtt.withCookie false, k.r1Ok, k.r2Ok,
    timeoutClose, k.keepAlive, k.congestion, k.caPerRtt, k.window, k.eceTimer, k.ecnResponse, k.cwndReduced, closeReport,
    k.urgentReport, k.sendUrgent, k.windowUpdate, k.calls, opened_ok, k.push, icmp, k.ipFields, k.lossRecovery, localAddress,
    returnRoute, k.sends, k.afterClose.1, k.afterClose.2.1, k.afterClose.2.2, receiveData, abortClose, refused, closeCall,
    lossDetected, k.opened, k.userTimeout, k.reportSound, k.timestampOffer, challengeThrottle, fun _ _ => k.isnClock, orphanClose⟩

end StackAccept.Written
