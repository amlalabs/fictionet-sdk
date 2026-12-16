import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLeave
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressAsked
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressDeferred
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendWaits

/-! # IP or Link answered "later" to the SEND of the chosen head

The head stays first on its row. `waits_entry` and `waits_ordinary` are the state
once native code wrote the lookup Link named; `deferred` is the state once the
row was put off. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem publicSource_settled_twice (entries : List PublicSourceEntry) :
    (entries.map (·.settled)).map (·.settled) = entries.map (·.settled) := by
  rw [List.map_map]; exact List.map_congr_left fun e _ => e.settled_settled

section Later

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The row was put off. Link's and IP's answer is not part of the run. -/
theorem PublicSourceState.deferred {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {sock : Socket U P} {now : U64}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups refusal)
    (inside : u.chosen.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows u.chosen = ok (some sock))
    (run : udpDeferred mem u now = ok u') :
    UdpHeadDeferred mem u u' none ∧ u'.send_error = u.send_error ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups refusal := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨frame, count, rows, put⟩ := udp_deferred_kept laws st.body.count inside read run
  have next := st.with_selection laws frame count rows
  rw [publicSource_settled_twice] at next
  exact ⟨put, by rw [frame], next⟩

/-- The layer boundary saw the row put off. -/
theorem PublicSourceState.told_deferred {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) (now : U64) :
    PublicSourceState mem c₀ facts₀ n u l (h ++ [PublicUdpHistoryItem.layerEvent (.deferred (callTime now))]) q
      tagged entries lookups refusal := by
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
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {sock : Socket U P} {hop : U64}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups refusal)
    (queued : e ∈ entries) (head : e.pos = 0) (chosen : u.chosen = e.slot) (v6 : e.occ.isV6)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows u.chosen = ok (some sock))
    (live : sock.tx.len ≠ 0#usize) (run : udpWaitingV6 mem u hop = ok marked) :
    UdpSendRowWritten mem u marked u.chosen sock { sock with wait_v6 := .Resolving hop } ∧
      PublicSourceState mem c₀ facts₀ n marked l h q tagged (entries.map (·.settled))
        (lookups.set e.slot (.resolving hop)) refusal := by
  have written := udp_waiting_written (udpRowsOkOfLawful storage.rows) read live run
  refine ⟨written, ?_⟩
  have slot : e.settled.slot = e.slot := e.settled_slot
  have body := st.body.entry_waits (hop := hop) (s' := marked) (row := sock) (List.mem_map_of_mem queued)
    (by simpa using head) (by rw [e.settled_occ]; exact v6) live (by rw [slot, ← chosen]; exact written)
  rw [slot] at body
  refine st.moved body (by rw [written.fields]) (by rw [written.fields]) (fun i hop' failed => ?_)
    (st.checks.written written (show UdpRowChecksTrue _ sock from st.checks _ _ read))
  by_cases here : i = e.slot
  · subst here
    rw [show lookups.set e.slot (.resolving hop) e.slot = _ from Function.update_self ..] at failed; cases failed
  · rwa [show lookups.set e.slot (.resolving hop) i = lookups i from Function.update_of_ne here ..] at failed

/-- Link named the lookup `hop` for the ordinary packet first on the row. The run
records it, and the packet stays where it was. -/
theorem PublicSourceState.waits_ordinary {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u marked : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {hop : U64}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups refusal)
    (noError : u.send_error = none) (inside : u.chosen.val < n.val)
    (ordinary : publicSourceAt entries u.chosen 0 = false)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later packet src addrs sent unit)
    (v6 : packet.request.destination.isV4 = false) (run : udpWaitingV6 mem u hop = ok marked) :
    (∃ sock, UdpSendRowWritten mem u marked u.chosen sock { sock with wait_v6 := .Resolving hop }) ∧
      PublicSourceState mem c₀ facts₀ n marked (l ++ [udpWaitingEvent hop])
        (h ++ [PublicUdpHistoryItem.layerEvent (.waiting hop.val)])
        (udpRunWaiting q (earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later))
        (earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later) (entries.map (·.settled)) lookups refusal := by
  obtain ⟨sock, m, rest, met, pay, read, view, _⟩ := selected.entry
  have live : sock.tx.len ≠ 0#usize := fun empty => by
    have := view.len; rw [empty] at this; simp at this
  have front : publicSourceAt (entries.map (·.settled)) u.chosen 0 = false := by
    rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact ordinary
  have written := udp_waiting_written (udpRowsOkOfLawful storage.rows) read live run
  refine ⟨⟨sock, written⟩, ?_⟩
  have step : RetainedUdpEvent.step facts₀ c₀ q (udpWaitingEvent hop)
      (udpRunWaiting q (earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later)) := by
    have recorded : Udp.Host.ResolutionStep q.res.pending (.waiting hop.val)
        ((earlier ++ (u.chosen, udpPacketWaiting packet hop) :: later).map Prod.snd) := by
      rw [← st.body.queueMap, selected.split, List.map_append, List.map_append, List.map_cons, List.map_cons]
      exact .waiting (.wait _ _ packet v6)
    exact ⟨rfl, st.body.agrees, recorded.keeps_taken.trans st.body.agrees, rfl, recorded⟩
  have run' := Rfc.Runs.snoc st.run step
  have whole := st.body
  rw [selected.split] at whole
  have body := whole.ordinary_waits inside front selected.first live written
  refine ⟨run', publicUdpReading_append_layer (step := [.waiting hop.val]) st.kept ⟨_, run'⟩ rfl rfl .nil .nil,
    by rw [written.fields]; exact .inl noError,
    body.with_ups (handlePort_layer_quiet h (step := [.waiting hop.val]) rfl),
    fun _ => (st.slotSound noError).waiting step.2, fun _ => st.lookupSound noError,
    st.checks.written written (show UdpRowChecksTrue _ sock from st.checks _ _ read)⟩

end Later

end StackGlue.Poll
