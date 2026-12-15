import StackProofs.Top.Glue.PollUdpRetainedSourceContinuations
import StackProofs.Top.Glue.PollUdpRetainedSourceModel

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

variable {mem : memory.Memory UM U P Rows Addr}
  {cOld cNew : Cfg} {s0 s : Udp UM U P Rows Addr} {n at_ : Usize} {now : U64}
  {sock : Socket U P} {m' : Meta} {rest : List Meta}
  {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}

/-- The selected native head's size test and the RFC fit test use the same
destination, ports, payload length, and current family limit. -/
theorem retained_selectedHead_fits_rfc
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (ports boots : List Udp.Host.ReceivePort) :
    fits_family m'.remote m'.len s.size4_max s.size6_max = ok true ↔
      Udp.Host.SendFits (sendFactsOf cNew ports boots ps.request) ps.request := by
  obtain ⟨_, ent⟩ := h.entry
  obtain ⟨o, _, hSrc, _, _, _⟩ := ent.outbound
  have hBounds : m'.offset.val + m'.len.val ≤ pay.val.length :=
    UdpRing.layout_bounds h.view.layout (UdpQueue.run m')
      (List.mem_map.2 ⟨m', List.mem_cons_self, rfl⟩)
  have hLen : ps.request.data.length = m'.len.val := by
    rw [← ent.data, octs_length, octetsOf, List.length_take, List.length_drop]
    omega
  have hFam : ps.request.destination.isV4 =
      (match m'.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← ent.destination]
    cases m'.remote <;> rfl
  have hMms : (sendFactsOf cNew ports boots ps.request).mmsS =
      (match m'.remote with | .V4 _ => s.size4_max.val | .V6 _ => s.size6_max.val) := by
    change (if ps.request.destination.isV4 then cNew.z4.val else cNew.z6.val) = _
    rw [hFam, h.config.size4_max, h.config.size6_max]
    cases m'.remote <;> rfl
  obtain ⟨b, hb, hbFit⟩ := UdpLayerSend.fits_family_rfc m'.remote m'.len s.size4_max
    s.size6_max (sendFactsOf cNew ports boots ps.request) ps.request hFam hLen
    ent.no_options.1 rfl (by
      rw [← hSrc]
      exact o.srcPort.hBounds) (by
      rw [← ent.dst_port]
      exact m'.port.hBounds) rfl (by
      revert hFam
      generalize m'.remote = remote at hMms ⊢
      cases remote <;> exact fun _ => hMms)
  rw [hb, Result.ok.injEq]
  exact hbFit

/-- The native pull of a fitting lost-source head reports `DoesNotFit`.
The RFC forbids that exact refusal for this pending request under the
current configuration's send facts. -/
theorem retained_selectedHead_lost_refusal_boundary
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Unchecked o.tos o.ttl o.df)
    (hNz : (toAddress m'.local).zero = false)
    (hCheck : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked)
    (hSource : source_ok m'.local m'.remote cNew.s4 cNew.s6 = ok false)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) :
    (∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused .DoesNotFit)), sPull)) ∧
    ∀ (q q' : Udp.Host.Run),
      ¬ Udp.Host.RunStep (Message := Msg) q
        (refuseEv (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request)
          ps.request ps.taken.source ps.taken.ended .doesNotFit) q' := by
  obtain ⟨_, sPull, hPull, _⟩ := retained_ordinaryLost_outcomes mem hM hRows h hEnt hNz hCheck hSource
  refine ⟨⟨sPull, hPull⟩, fun q q' => ?_⟩
  have hFit := (retained_selectedHead_fits_rfc h q.host.ports q.host.bootstrap).mp hFits
  exact (fitting_send_forbids_doesNotFit_in_rfc (t := ps.taken) hFit).2 q q'

/-- The native prepare of a fitting held head keeps its historical source.
After implicit-source drift the RFC excludes that reported source for the
same pending request under current send facts. -/
theorem retained_selectedHead_implicit_drift_boundary
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hRows : RowsOk (uRowsCont mem))
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
    (hFam : same_family m'.local m'.remote = ok true)
    (hChecked : CheckedSource cNew m' .Held)
    (hImplicit : ps.request.source = none)
    (hDrift : (sendFactsOf cNew [] [] ps.request).chosenSource ≠ some (toAddress m'.local))
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) :
    (∃ hd, udpPrepare mem s0 now = ok (some hd, { s with chosen := at_ }) ∧
      hd.requested.source = m'.local) ∧
    ∀ (q q' : Udp.Host.Run) (out : Udp.Host.IpSend),
      ¬ Udp.Host.RunStep (Message := Msg) q
        (.send (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request)
          ps.request (some (toAddress m'.local)) out) q' := by
  have hPrepared := (retained_ordinaryHeld_fit_outcomes mem hRows h hEnt hFam hChecked hFits).2.1
  obtain ⟨hd, hPrep, _, _, hSource, _⟩ := hPrepared
  refine ⟨⟨hd, hPrep, hSource⟩, fun q q' out => ?_⟩
  have hChosen : (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request).chosenSource ≠
      some (toAddress m'.local) := hDrift
  exact (implicit_held_drift_forbids_current_rfc_send (t := ps.taken) hImplicit hChosen).2 q q' out

#print axioms retained_selectedHead_fits_rfc
#print axioms retained_selectedHead_lost_refusal_boundary
#print axioms retained_selectedHead_implicit_drift_boundary

end StackGlue.Poll
