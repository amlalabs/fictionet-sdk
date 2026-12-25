import StackProofs.Top.Glue.PollIpReasmDue
import StackProofs.Top.Glue.PollPublicReachedSettingsIpEgress
import StackProofs.Top.Glue.PollPublicPollJoinStackDrain
import StackProofs.Top.Glue.PollRankComposeCore
import StackProofs.Top.Glue.PollRankLower
import StackProofs.Effect.Tx.NeedsIpDrain

/-! # The egress loop leaves no reassembly past its deadline

Its first drain ends with nothing to send, and then IP looked at its reassemblies. Or it ends
with a device that takes no frame, and then the loop ends the overdue ones itself. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

variable {R MB : Usize}

/-- IP's part of a preparation that offers no frame. -/
private theorem prepare_lower_ip_due_after {s next : Stack R MB} {o : Option tx.LowerStep}
    (slots : ReasmSlotsConsistent s.ip.reasm) (clock : s.ip.host.now.val ≤ s.last_now.val)
    (bound : s.last_now.val < U64.max - 1) (run : tx.Stack.prepare_lower_ip s = ok (o, next)) :
    ReasmDueAfter s.last_now next.ip := by
  have keep := reasmDueAfterKeeper (R := R) (MB := MB) s.last_now
  unfold tx.Stack.prepare_lower_ip at run
  obtain ⟨⟨step, mid⟩, asked, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have first : ReasmDueAfter s.last_now mid.ip := by
    unfold tx.Stack.prepare_ip at asked
    obtain ⟨⟨offer, ip⟩, prepared, asked⟩ := Library.bind_ok_inv asked
    simp only [Std.uncurry_apply_pair] at asked
    have due := ip_prepare_due_after slots clock bound prepared
    cases offer with
    | none => cases (Library.ok_pair_inj asked).2; exact due
    | some _ =>
      obtain ⟨⟨sending, _⟩, -, asked⟩ := Library.bind_ok_inv asked
      simp only [Std.uncurry_apply_pair] at asked
      obtain ⟨⟨_, ip2, _⟩, branch, asked⟩ := Library.bind_ok_inv asked
      simp only [Std.uncurry_apply_pair] at asked
      have due : ReasmDueAfter s.last_now ip2 := by
        cases sending with
        | Now _ =>
          dsimp only at branch; pop branch; pop branch
          simp only [ok.injEq, Prod.mk.injEq] at branch
          obtain ⟨-, rfl, -⟩ := branch; exact due
        | Later =>
          dsimp only at branch; pop2 branch
          simp only [ok.injEq, Prod.mk.injEq] at branch
          obtain ⟨-, rfl, -⟩ := branch; exact due
        | Never why =>
          dsimp only at branch
          obtain ⟨_, unsent, branch⟩ := Library.bind_ok_inv branch
          simp only [ok.injEq, Prod.mk.injEq] at branch
          obtain ⟨-, rfl, -⟩ := branch
          exact keep.unsent (now := s.last_now) (why := why) unsent due
      obtain ⟨_, synced, asked⟩ := Library.bind_ok_inv asked
      cases (Library.ok_pair_inj asked).2
      rw [(sync_link_due_frame synced).2.1]
      exact due
  cases step with
  | none => cases (Library.ok_pair_inj run).2; exact first
  | some step =>
    cases step with
    | Emit _ => cases (Library.ok_pair_inj run).2; exact first
    | DrainLink retry =>
      obtain ⟨⟨offer, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have same : afterLink.ip = mid.ip := (prepare_link_spec link).2.1
      obtain ⟨last, told, run⟩ := Library.bind_ok_inv run
      have due : ReasmDueAfter s.last_now last.ip := by
        cases retry with
        | none => cases Library.ok_inj told; exact same ▸ first
        | some _ =>
          obtain ⟨⟨waited, _⟩, waits, told⟩ := Library.bind_ok_inv told
          have kept : waited = afterLink := by
            split_ifs at waits
            · pop waits; split_ifs at waits
              · pop waits; pop waits; exact (Library.ok_pair_inj waits).1.symm
              · exact (Library.ok_pair_inj waits).1.symm
            · exact (Library.ok_pair_inj waits).1.symm
          obtain ⟨_, deferred, told⟩ := Library.bind_ok_inv told
          cases Library.ok_inj told
          exact keep.deferred_for deferred (by rw [kept, same]; exact first)
      cases offer <;> (cases (Library.ok_pair_inj run).2; exact due)

/-- IP had nothing to do, so no reassembly was due. -/
private theorem no_ip_drain_due_after {s : Stack R MB} (slots : ReasmSlotsConsistent s.ip.reasm)
    (idle : tx.Stack.needs_ip_drain s = ok false) : ReasmDueAfter s.last_now s.ip := by
  refine ⟨slots, ?_⟩
  by_contra due
  have due : s.ip.reasm.earliest ≤ s.last_now := Nat.le_of_not_lt due
  rw [StackEffect.Tx.needs_ip_drain_eq] at idle
  obtain ⟨wake, waked, idle⟩ := Library.bind_ok_inv idle
  obtain rfl : s.ip.reasm.earliest = wake := Library.ok_inj waked
  obtain ⟨_, _, idle⟩ := Library.bind_ok_inv idle
  simp [due] at idle

/-- A preparation that offers no frame leaves no reassembly due. -/
private theorem prepare_lower_none_due_after {s next : Stack R MB} (slots : ReasmSlotsConsistent s.ip.reasm)
    (clock : s.ip.host.now.val ≤ s.last_now.val) (bound : s.last_now.val < U64.max - 1)
    (run : tx.Stack.prepare_lower s = ok (none, next)) : ReasmDueAfter s.last_now next.ip := by
  have aged {s : Stack R MB} {host} (due : ReasmDueAfter s.last_now s.ip)
      (_ : Host.path_mtu_clock (ipMem R MB) s.ip.host s.last_now = ok host) :
      ReasmDueAfter s.last_now { s.ip with host } := ⟨due.slots, due.later⟩
  unfold tx.Stack.prepare_lower at run
  obtain ⟨drainLink, _, run⟩ := Library.bind_ok_inv run
  cases drainLink with
  | true =>
    simp only [↓reduceIte] at run
    unfold tx.Stack.prepare_lower_link at run
    obtain ⟨⟨offer, afterLink⟩, link, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨now, same, _⟩ := prepare_link_spec link
    cases offer with
    | some _ => cases (Library.ok_pair_inj run).1
    | none =>
      rw [← now] at bound clock ⊢
      rw [← same] at slots clock
      obtain ⟨drainIp, asked, run⟩ := Library.bind_ok_inv run
      cases drainIp with
      | true => exact prepare_lower_ip_due_after slots clock bound run
      | false =>
        obtain ⟨_, old, run⟩ := Library.bind_ok_inv run
        cases Library.ok_inj run
        exact aged (no_ip_drain_due_after slots asked) old
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨link, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨drainIp, asked, run⟩ := Library.bind_ok_inv run
    cases drainIp with
    | true => exact prepare_lower_ip_due_after (s := { s with link }) slots clock bound run
    | false =>
      obtain ⟨_, old, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact aged (s := { s with link }) (no_ip_drain_due_after (s := { s with link }) slots asked) old

variable {D TM UM TE UE B G C O U P Rows Addr : Type}

private theorem lower_drain_slots {driver : device.Device D} {now : time.Instant} {s out : Stack R MB} {dev outDev : D}
    {before continues marked : Bool} (run : LowerDrain driver now s dev before out outDev continues marked)
    (slots : ReasmSlotsConsistent s.ip.reasm) : ReasmSlotsConsistent out.ip.reasm := by
  induction run with
  | idle step | blocked step | retry step => exact native_lower_step_keeps_ip_property reasmSlotsKeeper step slots
  | sent step _ ih => exact ih (native_lower_step_keeps_ip_property reasmSlotsKeeper step slots)

/-- A drain that goes on leaves no reassembly due. -/
private theorem lower_drain_due_after {driver : device.Device D} {now : time.Instant} {s out : Stack R MB} {dev outDev : D}
    {before marked : Bool} (run : LowerDrain driver now s dev before out outDev true marked)
    (slots : ReasmSlotsConsistent s.ip.reasm) (ready : LowerStackReady s) (bound : s.last_now.val < U64.max - 1) :
    ReasmDueAfter s.last_now out.ip := by
  generalize going : true = continued at run
  induction run with
  | idle step => exact prepare_lower_none_due_after slots ready.ipClock bound (lower_step_nothing_prepared step)
  | retry step => exact absurd rfl (lower_step_ne_retry step)
  | blocked => cases going
  | sent step _ ih =>
    obtain ⟨next, clock⟩ := lower_step_keeps_ready step ready
    rw [← clock] at bound ⊢
    exact ih (native_lower_step_keeps_ip_property reasmSlotsKeeper step slots) next bound going

/-- **After the egress loop every reassembly is within its deadline**, whether or not the device
took the frames. -/
theorem egress_loop_reasm_due_after {isIp udpEmpty : Bool} {driver : device.Device D} {now : time.Instant}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {start out : EgressState R MB D TM UM TE UE B G C O U P Rows Addr} {before changed : Bool}
    (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed)
    (slots : ReasmSlotsConsistent start.ifaceState.stack.ip.reasm) (ready : LowerStackReady start.ifaceState.stack)
    (bound : start.ifaceState.stack.last_now.val < U64.max - 1) :
    ReasmDueAfter start.ifaceState.stack.last_now out.ifaceState.stack.ip := by
  have keep := reasmDueAfterKeeper (R := R) (MB := MB) start.ifaceState.stack.last_now
  obtain ⟨tcpIdle, mid, resume, _, phase, rest⟩ := run
  have first : ReasmDueAfter start.ifaceState.stack.last_now mid.ifaceState.stack.ip := by
    cases phase with
    | full lower ended =>
      have clock := lower_drain_keeps_last_now_of_step (fun _ _ _ _ _ ran => (lower_step_keeps_last_now _ _ ran).1) lower
      rw [← clock] at bound ⊢
      exact ip_expire_due_after (lower_drain_slots lower slots) bound ended
    | ready lower turns =>
      exact (egress_rounds_keep_ip_property keep turns).1 (lower_drain_due_after lower slots ready bound)
  cases resume with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at rest
    rw [rest]; exact first
  | true =>
    simp only [↓reduceIte] at rest
    exact (resume_egress_keeps_ip_property keep rest).1 first

#print axioms egress_loop_reasm_due_after

end StackGlue.Poll
