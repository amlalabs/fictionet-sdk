import IpLayer.Lemmas.Multicast.WriteReport
import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.Multicast.ReportsAt
import IpLayer.Top.PutOff
import IpLayer.Top.Ready

/-! # IP waits with the packet it has to send next

`wake_put_off`: IP's wake is later than `t`, so at `t` it waits with the packet that goes next. `WaitsAfter.put_off`: so it does
with no packet ready. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpLayerWire Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s done : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now t : U64} {hop : List UInt8} {due : List MulticastCall}
  {owed : List StackBoundary.Frame}

/-- Where the packets that a host has to send go, in order: the reports of the group calls `due`, then the messages `owed`. -/
def nextHops (due : List MulticastCall) (owed : List StackBoundary.Frame) : List (List UInt8) :=
  due.map (addrOf ·.hop) ++ owed.map (·.nextHop)

private theorem front_of_next (at_ : ReportsAt s.host due) (owes : IpLayerQueue.Owes mem s.host.icmp owed)
    (next : hop ∈ (nextHops due owed).head?) :
    ∃ unit, Host.front mem s.host = ok (some unit) ∧ addrOf unit.requested.next_hop = hop := by
  by_cases none_ : s.host.reports.len = 0#usize
  · obtain rfl := at_.none_due none_
    obtain ⟨_, read, -, some_⟩ := IpLayerQueue.front_spec mem _ _ owes
    cases owed with
    | nil => cases next
    | cons f more =>
      cases next
      obtain ⟨unit, rfl, -, to_, -⟩ := some_ f more rfl
      exact ⟨unit, IpEffect.host_front_message mem none_ ▸ read, to_⟩
  · obtain ⟨report, first, head⟩ := IpLayerMulticast.first_due none_
    rw [at_.reports] at head
    cases due with
    | nil => cases head
    | cons =>
      cases head
      cases next
      exact ⟨_, IpEffect.host_front_report first, congrArg addrOf (IpLayerMulticast.reportHop_eq report)⟩

/-- IP's wake is later than `t`: it waits at `t` with the packet that goes next. -/
theorem wake_put_off {wake : U64} (at_ : ReportsAt s.host due) (owes : IpLayerQueue.Owes mem s.host.icmp owed)
    (named : ¬ PutOffUnnamed s)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wake mem s = ok wake)
    (later : t < wake) : ∀ hop ∈ (nextHops due owed).head?, PutOff s t hop := by
  intro hop next
  obtain ⟨unit, read, rfl⟩ := front_of_next at_ owes next
  obtain ⟨timers, run, upTo, -⟩ := IpEffect.ip_wake_timers run
  have some_ : ¬ IpEffect.OwesNone s.host := mt (IpEffect.host_front_none read).mpr nofun
  have never (zero : (ok 0#u64 : Result U64) = ok timers) : False := by
    cases Library.ok_inj zero
    scalar_tac
  rw [IpEffect.ipWake, ite_eq_right some_] at run
  cases waits : s.retry with
  | none =>
    refine (named ⟨waits, fun cleared => never ?_⟩).elim
    simpa [waits, cleared] using run
  | some held =>
    obtain ⟨to_, retry⟩ := held
    simp only [waits, read, bind_ok, IpLayerDropTo.same_hop_spec, decide_eq_true_eq] at run
    split at run
    · next same =>
      refine ⟨to_, retry, waits, same, ?_⟩
      rintro a rfl
      have value := IpEffect.wake_at_value s _ _ run
      simp only [IpEffect.wakeRetryAt] at value
      scalar_tac
    · exact (never run).elim

/-- With no packet ready, IP waits with the one that goes next. -/
theorem put_off_of_not_ready (at_ : ReportsAt s.host due) (owes : IpLayerQueue.Owes mem s.host.icmp owed)
    (quiet : Ip.ready mem s now = ok false)
    (named : ¬ PutOffUnnamed s) (early : max (callNow now).val s.host.now.val < U64.max)
    (before : t.val ≤ max (callNow now).val s.host.now.val) : ∀ hop ∈ (nextHops due owed).head?, PutOff s t hop := by
  intro hop next
  obtain ⟨unit, read, rfl⟩ := front_of_next at_ owes next
  have waits := (IpEffect.not_ready_iff read).mp quiet unit rfl
  unfold IpLayerExpire.FrontWaits at waits
  cases kept : s.retry with
  | none =>
    simp only [kept] at waits
    refine (named ⟨kept, fun cleared => ?_⟩).elim
    rw [cleared, IpLayerReassemble.u64_max_val] at waits
    exact early.ne waits.symm
  | some held =>
    obtain ⟨to_, retry⟩ := held
    simp only [kept] at waits
    exact ⟨to_, retry, kept, waits.1, by rintro a rfl; exact before.trans_lt waits.2⟩

/-- Of a host that waits with nothing, `prepare` offers nothing only when nothing is owed. -/
theorem NoWait.owes_none (free : NoWait done) (early : done.host.now.val < U64.max)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare mem s now = ok (none, done)) :
    IpEffect.OwesNone done.host := by
  obtain ⟨front, read, waits⟩ := IpLayerExpire.ip_prepare_none run
  cases front with
  | none => exact (IpEffect.host_front_none read).mp rfl
  | some unit =>
    have waits := waits unit rfl
    simp only [IpLayerExpire.FrontWaits, free.1, free.2, IpLayerReassemble.u64_max_val] at waits
    have := callNow_val now
    omega

end IpLayerTop
