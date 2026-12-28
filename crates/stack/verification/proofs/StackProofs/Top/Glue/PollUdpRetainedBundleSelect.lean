import StackProofs.Top.Glue.PollUdpRetainedBundleShadow
import UdpLayer.Step.Pull
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Emit

/-! Retained-source sender selection, single-row recheck, `queue_failed_v6`
totality, and raw `Takes.pull` (`MeetsRfc.pull`) on `RetainedUdpBundleState` /
`RetainedUdpBundleRel` over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSelectAndPull

/-- IPv4 packets never acquire an IPv6 resolution marker in any
`retainedUdpForm` run. -/
theorem ipv4SendsReady_of_retained_run {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List RetainedUdpEvent} {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q) :
    Udp.Host.Ipv4SendsReady q.res.pending := by
  induction run with
  | nil hinit =>
    rw [hinit.2]; intro _ hm; cases hm
  | snoc _ hstep ih =>
    rename_i l' q1 ev q2
    cases ev with
    | configured ce =>
      cases ce with
      | pull pe =>
        cases pe with
        | base _ => exact Udp.Host.ResolutionEvent.ipv4_ready hstep.2 ih
        | reportPull _ => dsimp only [RetainedUdpEvent.step, UdpConfiguredEvent.step] at hstep; subst hstep; exact ih
      | configure _ => dsimp only [RetainedUdpEvent.step, UdpConfiguredEvent.step] at hstep; subst hstep; exact ih
    | refresh _ =>
      dsimp only [RetainedUdpEvent.step] at hstep; subst hstep; exact ih
    | retainedSend _ _ _ _ =>
      obtain ⟨_, _, _, _, earlier, packet, later, hPend, _, _, _, _, hPend', _⟩ := hstep
      intro p hp hv4
      rw [hPend'] at hp
      apply ih p _ hv4
      rw [hPend]
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
    | retainedRefuse _ _ _ _ _ =>
      obtain ⟨_, _, _, _, earlier, packet, later, hPend, _, _, _, _, hPend', _⟩ := hstep
      intro p hp hv4
      rw [hPend'] at hp
      apply ih p _ hv4
      rw [hPend]
      rcases List.mem_append.mp hp with hL | hR
      · exact List.mem_append_left _ hL
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)

/-- Any sendable (`Held` or `Unspecified`) `RetainedSendOf` entry satisfies
`SendOf` on `committedReq ps.request ps.taken.source` with `ended = false`,
letting `sendable_ipSend` produce `RetainedSendAllowed` and `downRel` directly. -/
theorem RetainedSendOf.toSendOf_committed {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (h : RetainedSendOf c ports boots pay m ps)
    (hLive : ∀ o : Outbound, m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df →
      o.check ≠ .Withdrawn ∧ o.check ≠ .Revoked) :
    ps.taken.ended = false ∧
    SendOf c pay m ⟨committedReq ps.request ps.taken.source, some (toAddress m.local), false⟩ := by
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  obtain ⟨hNotW, hNotR⟩ := hLive o hEnt
  have hReq : committedReq ps.request ps.taken.source = { ps.request with source := some (toAddress m.local) } := by
    rw [h.reported]; rfl
  have hEnd : ps.taken.ended = false := by
    rw [h.ended]
    rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, _, _⟩
    · simp [revokedEntry, hEnt, hbs.unspecified]
    · exact (hNotR hrv.revoked).elim
    · simp [revokedEntry, hEnt, hH]
    · exact (hNotW hW).elim
  refine ⟨hEnd, ?_⟩
  refine
    { outbound := ⟨o, hEnt, by rw [hReq]; exact hSp, by rw [hReq]; exact hTos,
        by rw [hReq]; exact hTtl, by rw [hReq]; exact hDf, ?_⟩
      destination := by rw [hReq]; exact h.destination
      dst_port := by rw [hReq]; exact h.dst_port
      data := by rw [hReq]; exact h.data
      no_options := by rw [hReq]; exact h.no_options
      source := by
        change Udp.Host.sendSource (sendFactsOf c [] [] (committedReq ps.request ps.taken.source))
          (committedReq ps.request ps.taken.source) = some (toAddress m.local)
        rw [hReq]; rfl
      reported := rfl
      fits := h.fits
      ended := by
        rcases hKind with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, _, _, _⟩
        · simp [revokedEntry, hEnt, hbs.unspecified]
        · exact (hNotR hrv.revoked).elim
        · simp [revokedEntry, hEnt, hH]
        · exact (hNotW hW).elim }
  rcases hKind with hbs | hrv | ⟨hH, hcs, _, _⟩ | ⟨hW, _, _, _⟩
  · exact Or.inr (Or.inl ⟨hbs.unspecified, hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, by rw [hReq]⟩)
  · exact (hNotR hrv.revoked).elim
  · exact Or.inl (hH ▸ hcs)
  · exact (hNotW hW).elim

end RetainedSelectAndPull

#print axioms ipv4SendsReady_of_retained_run
#print axioms RetainedSendOf.toSendOf_committed
end StackGlue.Poll
