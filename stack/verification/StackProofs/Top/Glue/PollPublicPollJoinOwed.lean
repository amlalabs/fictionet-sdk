import StackProofs.Top.Glue.PollNetTraceReached

/-! # The book of owed messages across a call of IP that leaves them -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)
open StackHeadlineJoin (ipTakes)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A call that leaves the ring and every setting leaves the book. -/
theorem IpOwedBook.At.quiet {R MB : Usize} {book : IpOwedBook} {host after : StackDifftest.StackHost R MB}
    (here : book.At host) (settings : ∀ family, (ipAdmissionView host).SameSettings family (ipAdmissionView after))
    (ring : after.icmp = host.icmp) (len4 : after.v4_len = host.v4_len) (len6 : after.v6_len = host.v6_len) :
    book.At after :=
  { here with
    fits4 := by rw [len4]; exact here.fits4
    fits6 := by rw [len6]; exact here.fits6
    count := by rw [ring]; exact here.count
    ring := by rw [ring]; exact here.ring
    current := fun entry owed =>
      ⟨(here.current entry owed).1.trans (settings _), (here.current entry owed).2.trans (settings _)⟩ }

/-- A native call that leaves the ring and every setting leaves the book of the owed messages. -/
theorem PublicOwedAt.quiet {ip after : StackDriven.IpState p.R p.MB} {l more : List IpNativeRoutedEv}
    {point : IpOwedPoint p.R p.MB} {op : IpOp} {now : U64} (owed : PublicOwedAt ip l point)
    (plain : op.Plain) (native : IpNativeCall op now ip after)
    (settings : ∀ family, (ipAdmissionView ip.host).SameSettings family (ipAdmissionView after.host))
    (moved : after.host.now = ip.host.now ∨ IpCallClock now ip.host.now after.host.now)
    (redirect : IpLayerHost.redirOf after.host = IpLayerHost.redirOf ip.host ∨ IpLayerHost.redirOf after.host = none)
    (ring : after.host.icmp = ip.host.icmp) (len4 : after.host.v4_len = ip.host.v4_len)
    (len6 : after.host.v6_len = ip.host.v6_len) (silent : ipOwedOutputs more = []) :
    ∃ next, point.GoesOn next ∧ PublicOwedAt after (l ++ more) next := by
  obtain ⟨at_, book⟩ := point
  obtain ⟨rfl, here, sent⟩ := owed
  have still := here.quiet settings ring len4 len6
  refine ⟨⟨after, book⟩, ⟨_, .call (call := ⟨op, now, _, after⟩) ⟨native, ⟨[], IpOp.Plain.checks plain,
    .one (.quiet (.whole plain) settings moved redirect) still.ring⟩, still⟩ (.none _ _)⟩, rfl, still, ?_⟩
  change book.sent = (l ++ more).flatMap ipOwedOutputsOf
  rw [List.flatMap_append, show more.flatMap ipOwedOutputsOf = [] from silent, List.append_nil]
  exact sent

/-- A call that leaves the whole host. -/
theorem PublicOwedOutputs.sameHost {m : PublicModel p} {ip after : StackDriven.IpState p.R p.MB}
    {l : List IpNativeRoutedEv} {op : IpOp} {now : U64} (owed : PublicOwedOutputs m ip l)
    (native : IpNativeCall op now ip after) (host : after.host = ip.host)
    (none : (⟨op, now, ip, after⟩ : IpCallAt p.R p.MB).Checks [] := by exact rfl) : PublicOwedOutputs m after l := by
  obtain ⟨⟨_, book⟩, goesOn, rfl, here, sent⟩ := owed
  have there : book.At after.host := by rw [host]; exact here
  exact ⟨⟨after, book⟩, goesOn.trans ⟨_, .call (call := ⟨op, now, _, after⟩)
    ⟨native, ⟨[], none, by rw [host]; exact .refl _ _⟩, there⟩ (.none _ _)⟩, rfl, there, sent⟩

/-- `deferred_for` starts with the write of `deferred`. Made again, that write changes nothing. -/
theorem ip_deferred_for_after_deferred {R MB : Usize} {ip after : StackDriven.IpState R MB} {now : U64}
    (deferred : (ipTakes (ipMem R MB)).LayerInst.deferred ip now = ok after) (retry : layer.Retry) :
    (ipTakes (ipMem R MB)).LayerInst.deferred_for after now retry =
      (ipTakes (ipMem R MB)).LayerInst.deferred_for ip now retry := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (ipMem R MB) ip now = ok after at deferred
  have again : fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
      (ipMem R MB) after now = ok after := by
    unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred at deferred ⊢
    obtain ⟨cut, time, deferred⟩ := Library.bind_ok_inv deferred
    rw [time, Std.bind_ok]
    split at deferred <;> rename_i late <;> obtain rfl := Library.ok_inj deferred <;> simp [late]
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (ipMem R MB) after now retry =
      fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
        (ipMem R MB) ip now retry
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
  rw [deferred, again]

/-- It writes the wait alone. -/
theorem ip_deferred_for_host {R MB : Usize} {ip after next : StackDriven.IpState R MB} {now : U64} {retry : layer.Retry}
    (deferred : (ipTakes (ipMem R MB)).LayerInst.deferred ip now = ok after)
    (ran : (ipTakes (ipMem R MB)).LayerInst.deferred_for ip now retry = ok next) : next.host = after.host := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred
    (ipMem R MB) ip now = ok after at deferred
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for
    (ipMem R MB) ip now retry = ok next at ran
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.deferred_for at ran
  rw [deferred, Std.bind_ok] at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran <;> (obtain rfl := Library.ok_inj ran; rfl)

#print axioms PublicOwedAt.quiet
#print axioms PublicOwedOutputs.sameHost
#print axioms ip_deferred_for_after_deferred
#print axioms ip_deferred_for_host

end StackGlue.Poll
