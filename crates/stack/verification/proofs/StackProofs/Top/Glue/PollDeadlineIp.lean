import IpLayer.Top.FirstFragment
import IpLayer.Top.Waiting
import IpLayer.Top.Rfc.IpRelClose
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollNativeUnifiedIpControl
import StackProofs.Top.Glue.PollNetTraceReached

/-! # IP has a deadline while a datagram waits for its rest

`PublicReached.ip_deadline`: at a state public calls reach with no time after 0 on IP's record and a datagram of
which a fragment is missing, IP's log can still meet its RFC, and no longer can from some time on.

`IpNativeUnifiedRel.takes_fragment`: an idle IP the calls reach takes a fragment, and waits. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerTop Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}

/-- At time 0 nothing is late, and past some time the datagram that waits is. -/
theorem IpNativeUnifiedRel.waiting_deadline (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (latest : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l = 0) (waits : s.reasm.earliest ≠ core.num.U64.MAX) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).latest l) ∧
      ∃ t, ¬ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have inv := atSt.inv
  have never (q : Whole.State) : ¬ q.Overdue 0 := fun ⟨_, _, _, _, late⟩ => Nat.not_lt_zero _ late
  constructor
  · rw [latest]
    refine ipNativeRouted_recoverable_of_not_overdue atSt.floor atSt.runs (fun pre e post q t split _ timed => ?_) inv.heldNone
      (inv.owedFits atSt.mtu_eq_base) atSt.reportsGo 0 (never _)
    have early := IpLayerTop.le_latest_of_mem (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) t l ⟨e, by rw [split]; simp, timed⟩
    obtain rfl : t = 0 := by omega
    exact never _
  · obtain ⟨_, reasm⟩ := inv.reasm
    obtain ⟨⟨k, r⟩, here⟩ := IpLayerTop.waiting_entry reasm waits
    refine ⟨r.deadline + 1, ipNativeRouted_overdue_not_recoverable atSt.runsInit (fun k r here _ => inv.sound k r here)
      ⟨k, r, here, fun ⟨n, z, whole⟩ => ?_, Nat.lt_succ_self _⟩⟩
    have held := (ipNativeRoutedRuns_specInv atSt.runsInit).2 k r n z here whole
    have none_ : st.q.held = none := inv.heldNone
    rw [none_] at held
    simp at held

/-- An idle IP takes a fragment that fits its table, and its table has a timer. -/
theorem IpNativeUnifiedRel.takes_fragment (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (idle : IpLayerTop.Idle s) (free : 0 < s.reasm.count.val) {p data : Slice U8} {header : fictionet_proto_ip.ipv4.Header}
    {start : Usize} (fragment : IpLayerTop.MiddleFragment p header start data) (fits : start.val + data.length ≤ 556)
    (now : U64) (link : fictionet_interface_packets.LinkCast) :
    ∃ r, v4.fragment (ipMem im) s now link p =
        ok (.Done, { s with host := { s.host with now := if now > s.host.now then now else s.host.now }, reasm := r }) ∧
      r.earliest ≠ core.num.U64.MAX := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have inv := atSt.inv
  obtain ⟨_, reasm⟩ := inv.reasm
  have empty : st.q.reasm = [] := by
    by_contra some_
    obtain ⟨e, here⟩ := List.exists_mem_of_ne_nil _ some_
    have late := (ipNativeEvolvedInv_earliest_le_first_timeout inv e here).2
    change s.reasm.earliest.val < _ at late
    have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
    rw [idle.reassembly, top] at late
    exact lt_irrefl _ late
  have room := IpNativeEvolvedInv.data_max_ge_556 inv
  have half := inv.timeoutHalf
  rw [← show s.host.config.reassembly_timeout_ms = c.reassembly_timeout_ms from by
    have := inv.cfgEq; exact congrArg Config.reassembly_timeout_ms this] at half
  rw [empty] at reasm
  exact IpLayerTop.takes_fragment (s := s) reasm inv.holdNone
    (by rw [(IpEffect.owes_none_val.mp idle.owes).2]; exact Nat.zero_le _) free half fragment (fits.trans room) now link

section Reached

variable {p : PublicProfile} {state : p.State} {m : PublicModel p}

/-- IP is at its log. -/
theorem PublicReached.ipRel (reached : PublicReached p state m) :
    IpNativeUnifiedRel m.base.ipCfg [] [] [] publicInitialSix m.base.ipStart state.ifaceState.stack.ip m.ipLog m.ipEvents ∧
      state.ifaceState.stack.ip.host.now.val ≤ Machines.callTime state.ifaceState.stack.last_now := by
  rcases reached.lower.lower with ⟨_, _, ip, clock⟩ | ⟨_, ip, clock⟩ <;> exact ⟨ip, clock⟩

/-- A datagram that waits at time 0 is a deadline of IP's log. -/
theorem PublicReached.ip_deadline (reached : PublicReached p state m)
    (zero : (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).latest m.ipLog = 0)
    (waits : state.ifaceState.stack.ip.reasm.earliest ≠ core.num.U64.MAX) :
    (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).Recoverable m.ipLog
        ((ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).latest m.ipLog) ∧
      ∃ t, ¬ (ipNativeRoutedRfc m.base.ipCfg [] [] [] publicInitialSix).Recoverable m.ipLog t :=
  reached.ipRel.1.waiting_deadline zero waits

end Reached

#print axioms PublicReached.ip_deadline
#print axioms IpNativeUnifiedRel.takes_fragment

end StackGlue.Poll
