import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressAsked

/-! # IP or Link answered "later" to the SEND of the chosen row

The datagram keeps its place. `waits_entry` and `waits_ordinary` are the state
once native code wrote the lookup Link named. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Later

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The layer boundary saw the row put off. -/
theorem PublicSourceState.told_deferred {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal) (now : U64) :
    PublicSourceState mem c₀ facts₀ n u l (h ++ [PublicUdpHistoryItem.layerEvent (.deferred (callTime now))]) q
      tagged entries refusal := by
  have allowed : (retainedUdpForm facts₀ c₀).Allowed (l ++ []) := by
    simpa only [List.append_nil] using st.kept.allowed
  refine { st with
    kept := ?_
    body := st.body.with_ups (handlePort_layer_quiet h (step := [.deferred (callTime now)]) rfl) }
  have kept := publicUdpReading_append_layer (step := [.deferred (callTime now)]) (events := []) st.kept allowed rfl rfl
    .nil .nil
  rw [List.append_nil] at kept
  exact kept

/-- Link named the lookup `hop` for the entry `e`. -/
theorem PublicSourceState.waits_entry {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u marked : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {hop : U128}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (queued : e ∈ entries) (sends : UdpSendsAt mem u e.slot e.pos) (chosen : u.chosen = e.slot) (v6 : e.occ.isV6)
    (run : udpWaitingV6 mem u hop = ok marked) :
    PublicSourceState mem c₀ facts₀ n marked l h q tagged (publicSourceWaits entries e.slot e.pos (.resolving hop))
      refusal := by
  have ⟨_, _, _, _, _, next⟩ := sends
  obtain ⟨_, row, _⟩ := udp_waiting_next (udpRowsOkOfLawful storage.rows) (chosen ▸ next.read) run
  rw [← chosen] at sends ⊢
  refine st.moved (st.body.next_waits storage (chosen ▸ (st.body.present e queued).1) sends (fun o ho slot pos => ?_) run
      (.refl st.body.agrees st.body.queueMap _)
      ((publicPending_entry _ (publicSourceAt_iff.mpr ⟨e, queued, chosen.symm, rfl⟩)).2 hop).symm)
    (by rw [row.fields]) (.waits entries _ _ hop)
    (st.checks.queue_written row)
  rwa [publicSource_same_place st.body.ordered ho queued (slot.trans chosen) pos]

/-- Link named the lookup `hop` for the ordinary packet the row sends next. The run
records it, and the packet stays where it was. -/
theorem PublicSourceState.waits_ordinary {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u marked : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {k : Nat}
    {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} {hop : U128}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal) (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later entries k packet src addrs sent unit)
    (v6 : packet.request.destination.isV4 = false) (run : udpWaitingV6 mem u hop = ok marked) :
    PublicSourceState mem c₀ facts₀ n marked (l ++ [udpWaitingEvent hop])
      (h ++ [PublicUdpHistoryItem.layerEvent (.waiting hop.val)])
      (udpRunWaiting q (earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later))
      (earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later) entries refusal := by
  have noError := ready.ready.1
  obtain ⟨_, _, _, _, _, next, _⟩ := selected.entry
  obtain ⟨_, row, _⟩ := udp_waiting_next (udpRowsOkOfLawful storage.rows) next.read run
  have step : RetainedUdpEvent.step facts₀ c₀ q (udpWaitingEvent hop)
      (udpRunWaiting q (earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later)) := by
    have recorded : Udp.Host.ResolutionStep q.res.pending (.waiting hop.val)
        ((earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later).map Prod.snd) := by
      rw [← st.body.queueMap, selected.split, List.map_append, List.map_append, List.map_cons, List.map_cons]
      exact .waiting (.wait _ _ packet v6)
    exact ⟨rfl, st.body.agrees, recorded.keeps_taken.trans st.body.agrees, rfl, recorded⟩
  have run' := Rfc.Runs.snoc st.run step
  obtain ⟨runs, pending⟩ := PublicSourceRunStep.waiting (hop := hop) st.body.agrees (selected.split ▸ st.body.queueMap)
    selected.ordinary selected.before
  rw [← selected.split] at runs pending
  have body := st.body.next_waits storage ready.sends.1 selected.sends (fun e he slot pos =>
    (Bool.false_ne_true (selected.ordinary.symm.trans (publicSourceAt_iff.mpr ⟨e, he, slot, pos⟩))).elim) run runs pending
  rw [publicSourceWaits_ordinary selected.ordinary] at body
  exact ⟨run', publicUdpReading_append_layer (step := [.waiting hop.val]) st.kept ⟨_, run'⟩ rfl rfl .nil .nil,
    body.with_ups (handlePort_layer_quiet h (step := [.waiting hop.val]) rfl),
    fun _ => (st.slotSound noError).waiting step.2, fun _ => st.lookupSound noError,
    st.checks.queue_written row⟩

end Later

end StackGlue.Poll
