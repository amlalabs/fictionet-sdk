import StackProofs.Top.Glue.PollUdpRetainedBundleShadow
import UdpLayer.Step.Pull
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Emit

/-! A queued datagram that may go is what the model's committed request asks for. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedSelectAndPull

/-- Any sendable (`Held` or `Unspecified`) `RetainedSendOf` entry satisfies
`SendOf` and `FixedSend` on `committedReq ps.request ps.taken.source` with `ended = false`,
letting `sendable_ipSend` produce `RetainedSendAllowed` and `downRel` directly. -/
theorem RetainedSendOf.toSendOf_committed {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (hOk : CfgOk c) (h : RetainedSendOf c ports boots pay m ps)
    (hLive : ∀ o : Outbound, m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df o.options →
      o.check ≠ .Withdrawn ∧ o.check ≠ .Revoked) :
    ps.taken.ended = false ∧
    SendOf c pay m ⟨committedReq ps.request ps.taken.source, some (toAddress m.local), ps.taken.slot, false⟩ ∧
    FixedSend c m ⟨committedReq ps.request ps.taken.source, some (toAddress m.local), ps.taken.slot, false⟩ := by
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  obtain ⟨hNotW, hNotR⟩ := hLive o hEnt
  have hReq : committedReq ps.request ps.taken.source = { ps.request with source := some (toAddress m.local) } := by
    rw [h.reported]; rfl
  have hEnd : ps.taken.ended = false := by
    rw [h.ended]
    rcases hKind with hbs | hrv | ⟨hH, _, _⟩ | ⟨hW, _, _, _⟩
    · simp [revokedEntry, hEnt, hbs.unspecified]
    · exact (hNotR hrv.revoked).elim
    · simp [revokedEntry, hEnt, hH]
    · exact (hNotW hW).elim
  refine ⟨hEnd,
    { outbound := ⟨o, hEnt, by rw [hReq]; exact hSp, by rw [hReq]; exact hTos,
        by rw [hReq]; exact hTtl, by
          have counted := h.counted
          rw [UdpQueue.optionsOf, hEnt] at counted
          rw [hReq]; exact (U8.cast_Usize_val_eq _).symm.trans counted, by rw [hReq]; exact hDf, ?_⟩
      sameFamily := h.sameFamily
      destination := by rw [hReq]; exact h.destination
      dst_port := by rw [hReq]; exact h.dst_port
      data := by rw [hReq]; exact h.data
      options_fit := by rw [hReq]; exact h.options_fit
      no_limit := by rw [hReq]; exact h.no_limit
      fits := h.fits
      ended := hEnd.symm.trans h.ended }, ?_⟩
  · rcases hKind with hbs | hrv | ⟨hH, _, hHost⟩ | ⟨hW, _, _, _⟩
    · exact .boot ⟨hbs.unspecified, hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, by rw [hReq]⟩ rfl
    · exact (hNotR hrv.revoked).elim
    · exact .named (by rw [hH]; nofun) hNotR (namedSource_of_host hOk hHost) (fun _ => hHost) (.inr (by rw [hReq])) rfl
    · exact (hNotW hW).elim
  · refine { reported := rfl, source := by rw [hReq]; rfl, own := ?_ }
    rw [hEnt]
    rcases hKind with hbs | hrv | ⟨hH, _, hHost⟩ | ⟨hW, _, _, _⟩
    · exact .inl (by rw [hbs.unspecified]; rfl)
    · exact (hNotR hrv.revoked).elim
    · exact .inr ⟨hHost, .inl (by rw [hH]; rfl)⟩
    · exact (hNotW hW).elim

end RetainedSelectAndPull

#print axioms RetainedSendOf.toSendOf_committed
end StackGlue.Poll
