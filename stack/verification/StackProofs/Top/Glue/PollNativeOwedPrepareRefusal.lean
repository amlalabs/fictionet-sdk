import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeOwedJournal
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Effect.Tx.Memory

/-! The two native branches that lead from preparing owed IP to draining Link. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams fictionet_interface_packets
open StackEffect (StackIp)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Link refused the exact prepared IP header. The native IP callback takes
that same prepared state and returns the IP state kept by the stack. -/
structure NativeOwedPrepareNever (entry staged : Stack R MB) (prepared : StackIp R MB)
    (hd : layer.Header (Frame U32)) (why : SendRefusal) : Prop where
  header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    linkMem entry.link hd.requested = ok (.Never why, staged.link)
  unsent : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unsent
    (ipMem R MB) prepared entry.last_now why = ok staged.ip

/-- A Link wait can return an empty retry. The result alone does not identify
an unsent IP message. -/
inductive NativeOwedPrepareDrain (entry staged : Stack R MB) (prepared : StackIp R MB)
    (hd : layer.Header (Frame U32)) : Option layer.Retry → Prop where
  | never (why : SendRefusal) (refused : NativeOwedPrepareNever entry staged prepared hd why) :
      NativeOwedPrepareDrain entry staged prepared hd none
  | later (headed : LinkLayerState.ArrayLink) (retry : Option layer.Retry)
      (header : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
        linkMem entry.link hd.requested = ok (.Later, headed))
      (wanted : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry
        linkMem headed entry.last_now hd.requested = ok (retry, staged.link))
      (ip : staged.ip = prepared) :
      NativeOwedPrepareDrain entry staged prepared hd retry

/-- Invert the actual successful prepare and read the exact IP head and
the Link refusal or wait at that same point in the call. -/
theorem native_prepare_ip_drain {entry staged : Stack R MB} {retry : Option layer.Retry}
    (run : tx.Stack.prepare_ip entry = ok (some (.DrainLink retry), staged)) :
    ∃ prepared hd,
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
        (ipMem R MB) entry.ip entry.last_now = ok (some hd, prepared) ∧
      fictionet_layer_ip.icmp.Icmp.front (ipMem R MB) prepared.host.icmp = ok (some hd) ∧
      staged.last_now = entry.last_now ∧ NativeOwedPrepareDrain entry staged prepared hd retry := by
  unfold tx.Stack.prepare_ip at run
  obtain ⟨⟨unit, prepared⟩, ipPrepare, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases unit with
  | none => cases (Library.ok_pair_inj run).1
  | some hd =>
    obtain ⟨⟨sending, headed⟩, header, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨⟨nextLink, nextIp, step⟩, branch, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    obtain ⟨returned, sync, run⟩ := Library.bind_ok_inv run
    obtain ⟨stepEq, stateEq⟩ := Library.ok_pair_inj run
    have stepEq := Option.some.inj stepEq
    subst returned
    have recache : staged.link = nextLink ∧ staged.ip = nextIp ∧ staged.last_now = entry.last_now := by
      rw [StackEffect.sync_link_due_eq] at sync
      split_ifs at sync <;> (cases Library.ok_inj sync; exact ⟨rfl, rfl, rfl⟩)
    obtain ⟨afterLink, afterIp, clock⟩ := recache
    refine ⟨prepared, hd, ipPrepare, ip_prepare_some_front ipPrepare, clock, ?_⟩
    cases sending with
    | Now _ =>
      obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
      obtain ⟨_, _, branch⟩ := Library.bind_ok_inv branch
      rw [stepEq] at branch
      cases (Prod.mk.inj (Library.ok_pair_inj branch).2).2
    | Never why =>
      obtain ⟨refused, unsent, branch⟩ := Library.bind_ok_inv branch
      rw [stepEq] at branch
      obtain ⟨linkEq, tailEq⟩ := Library.ok_pair_inj branch
      obtain ⟨ipEq, retryEq⟩ := Prod.mk.inj tailEq
      cases retryEq
      refine .never why ⟨?_, ?_⟩
      · rw [afterLink, ← linkEq]
        exact header
      · rw [afterIp, ← ipEq]
        exact unsent
    | Later =>
      obtain ⟨⟨waiting, wanted⟩, wantRetry, branch⟩ := Library.bind_ok_inv branch
      simp only [Std.uncurry_apply_pair] at branch
      rw [stepEq] at branch
      obtain ⟨linkEq, tailEq⟩ := Library.ok_pair_inj branch
      obtain ⟨ipEq, retryEq⟩ := Prod.mk.inj tailEq
      cases retryEq
      refine .later headed _ header ?_ (afterIp.trans ipEq.symm)
      rw [afterLink, ← linkEq]
      exact wantRetry

/-- The literal Never branch discharges the original prepared queue
occurrence and records the actual refusal once. -/
theorem NativeOwedPrepareNever.of_journal {Kind : Type} {entry staged : Stack R MB}
    {prepared : StackIp R MB} {hd : layer.Header (Frame U32)} {why : SendRefusal}
    (refused : NativeOwedPrepareNever entry staged prepared hd why)
    (history : NativeOwedJournal Kind) (reached : history.At prepared)
    (front : fictionet_layer_ip.icmp.Icmp.front (ipMem R MB) prepared.host.icmp = ok (some hd)) :
    ∃ id packet rest, ∃ next : NativeOwedJournal Kind,
      NativeOwedHead history.pending hd id packet rest ∧ next.At staged.ip ∧
      staged.ip = { prepared with host := { prepared.host with icmp := staged.ip.host.icmp } } ∧
      next.births = history.births ∧ next.pending = rest ∧
      next.consumed = history.consumed ++ [(.unsent why, (id, packet))] :=
  history.of_unsent reached front refused.unsent

#print axioms native_prepare_ip_drain
#print axioms NativeOwedPrepareNever.of_journal

end StackGlue.Poll
