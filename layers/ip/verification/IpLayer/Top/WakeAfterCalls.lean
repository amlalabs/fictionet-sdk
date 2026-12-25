import IpLayer.Effect.Ip.Wrap
import IpLayer.Top.Ready
import IpLayer.Top.Rfc.IpProgressAux

/-! # IP's wake is later than the clock when no message is ready

`WaitsAfter` holds after `prepare` (`RoutedAt.prepare_waits`), and `deferred_for`, `unsent` and `wrap` at the
same time keep it. With it, and no message ready, `wake` answers a time after the clock of the call. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerExpire Machines
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64}

/-- IP owes the messages of `q`, each of its other timers and each static route that has not
ended ends after the clock of a call at `now`, and a retry
held names the next hop of the first message and is not over. -/
structure WaitsAfter (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) : Prop where
  owes : Owes mem s.host.icmp q.owed
  want : max (callNow now).val s.host.now.val < s.host.want_wake.val
  reassembly : max (callNow now).val s.host.now.val < s.reasm.earliest.val
  identification : max (callNow now).val s.host.now.val < IpEffect.identificationWake s.host.ident4_wake
  readable : IpEffect.RoutesReadable mem s.host
  routes : max (callNow now).val s.host.now.val < IpEffect.routeEnd mem s.host
  retry : ∀ unit hop retry, icmp.Icmp.front mem s.host.icmp = ok (some unit) → s.retry = some (hop, retry) →
    addrOf hop = addrOf unit.requested.next_hop ∧ RetryPending s now retry

/-- When no message is ready, IP's wake is after the clock. -/
theorem WaitsAfter.wake_later (waits : WaitsAfter mem s q now) (quiet : IpEffect.ipReady s now = false)
    (early : max (callNow now).val s.host.now.val < U64.max - 1) {w : U64}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w) :
    max (callNow now).val s.host.now.val < w.val := by
  have put : q.owed ≠ [] → DeferredNow s now := fun some_ => by
    rcases IpEffect.of_ipReady_false quiet with none_ | held | off
    · exact absurd (List.eq_nil_of_length_eq_zero (waits.owes.frames_len.trans none_)) some_
    · exact .inl (Option.isSome_iff_ne_none.mp held)
    · exact .inr off
  obtain ⟨timers, run, -, least⟩ := IpEffect.ip_wake_timers run
  obtain ⟨value, front⟩ := wake_after_prepare mem s q now timers waits.owes put early waits.retry run
  have := waits.want; have := waits.reassembly; have := waits.identification; have := waits.routes
  have := least waits.readable
  omega

/-- The layer below put the first message off until after the clock. -/
theorem WaitsAfter.deferred_for (waits : WaitsAfter mem s q now) {retry : fictionet_core.layer.Retry}
    (later : ∀ target, retry = .At target → max (callNow now).val s.host.now.val < target.val)
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for mem s now retry = ok s') :
    WaitsAfter mem s' q now := by
  obtain ⟨_, front, put, read, rfl⟩ := IpEffect.ip_deferred_for_effect run
  obtain ⟨_, ran, -⟩ := IpEffect.ip_deferred_effect mem s now
  cases Library.ok_inj (put.symm.trans ran)
  refine { waits with retry := fun unit hop held first kept => ?_ }
  cases Library.ok_inj (read.symm.trans first)
  cases kept
  refine ⟨rfl, ?_⟩
  cases retry with
  | At target => exact later target rfl
  | OnLowerProgress => trivial

/-- The first message is dropped, with no retry held. -/
theorem WaitsAfter.unsent (waits : WaitsAfter mem s q now) (free : s.retry = none) (some_ : q.owed ≠ [])
    {why : fictionet_interface_datagrams.SendRefusal}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent mem s now why = ok s') :
    WaitsAfter mem s' { q with owed := q.owed.tail } now := by
  obtain ⟨f, rest, owed⟩ := List.exists_cons_of_ne_nil some_
  obtain ⟨_, popped⟩ := pop_spec mem s.host.icmp f rest (owed ▸ waits.owes)
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent at run
  rw [popped.run, bind_ok] at run
  cases Library.ok_inj run
  exact { waits with
    owes := by rw [owed]; exact popped.owes
    retry := fun _ _ _ _ held => by rw [free] at held; cases held }

/-- A transport's unit goes out through IP. -/
theorem WaitsAfter.wrap (waits : WaitsAfter mem s q now)
    {request : fictionet_interface_datagrams.IpSend U32 Unit} {out out' : Slice U8}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem s now request out =
      ok (s', out')) :
    WaitsAfter mem s' q now := by
  obtain ⟨at_, _, _, _, _, _, clock, _, rfl⟩ := IpEffect.wrap_writes run
  have same : max (callNow now).val at_.val = max (callNow now).val s.host.now.val := by omega
  exact {
    owes := waits.owes
    want := same ▸ waits.want
    reassembly := same ▸ waits.reassembly
    identification := same ▸ waits.identification
    readable := waits.readable
    routes := same ▸ IpEffect.lt_routeEnd_of_later (by omega) waits.routes
    retry := fun unit hop held first kept => by
      obtain ⟨hopSame, pending⟩ := waits.retry unit hop held first kept
      refine ⟨hopSame, ?_⟩
      cases held with
      | At target => exact lt_of_eq_of_lt same pending
      | OnLowerProgress => trivial }

end IpLayerTop
