import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressAsked

/-! # Native `unsent` of the datagram the chosen row sends next

IP or Link refused the SEND. The datagram leaves its row and its report is
owed. No report has gone up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Unsent

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem PublicSourceState.unsent_entry {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {e : PublicSourceEntry} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries none) (noError : u.send_error = none)
    (queued : e ∈ entries) (sends : UdpSendsAt mem u e.slot e.pos) (chosen : u.chosen = e.slot)
    (run : udpUnsent mem u now why = ok u') :
    Refused mem u u' (e.owes why) ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged
      (publicSourceLeft entries e.slot e.pos) (some (e.occ, e.owes why)) := by
  have ⟨_, _, _, _, m, next⟩ := sends
  obtain ⟨_, _, w⟩ := st.body.front queued next.toUdpQueuedAt
  obtain ⟨first, reads, unsent⟩ := udp_unsent_next (udpRowsOkOfLawful storage.rows) (chosen ▸ next.read) run
  obtain rfl : first = some m := Library.ok_inj (reads.symm.trans (chosen ▸ next.first))
  have options : UdpQueue.optionsOf m = UScalar.cast .Usize e.options.len := by rw [UdpQueue.optionsOf, w.entryEq]
  rw [show UdpLayerSim.behindOptions _ why = e.owes why by rw [PublicSourceEntry.owes, ← options]; rfl] at unsent
  have inside := (st.body.present e queued).1
  have gone : ∃ sock tx, NextLeft mem u { u with rows := u'.rows } e.slot sock tx := chosen ▸ unsent.left_
  have left := st.entry_left storage inside sends (publicSourceAt_iff.mpr ⟨e, queued, rfl, rfl⟩) gone
  have ⟨_, _, one⟩ := gone
  have owed := left.body.owes (occ := e.occ) noError inside ⟨_, one.row.written⟩ u'.turn core.num.Usize.MAX (e.owes why)
  refine ⟨unsent, ?_⟩
  rw [unsent.frame, chosen]
  exact ⟨st.run, st.kept, owed, nofun, nofun, left.checks⟩

theorem PublicSourceState.unsent_ordinary {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {k : Nat}
    {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
    {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries none) (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later entries k packet src addrs sent unit)
    {count : Usize} (counted : count.val = (Udp.Host.optionOctets packet.request).length)
    (run : udpUnsent mem u now why = ok u') :
    Refused mem u u' (behindOptions count why) ∧
      PublicSourceState mem c₀ facts₀ n u' (l ++ udpRefusedEvents c₀ q packet src sent why)
        (h ++ [.down (.request unit.requested), .unsent why].map PublicUdpHistoryItem.layerEvent)
        (udpRunRefused q (earlier ++ later) why) (earlier ++ later)
        (publicSourceLeft entries u.chosen k) none := by
  have b := st.body
  obtain ⟨_, noErrors⟩ := b.free ready.ready.1
  obtain ⟨_, _, _, _, m, next, entry⟩ := selected.entry
  obtain ⟨first, reads, unsent⟩ := udp_unsent_next (udpRowsOkOfLawful storage.rows) next.read run
  obtain rfl : first = some m := Library.ok_inj (reads.symm.trans next.first)
  obtain rfl : count = optionsOf m := UScalar.eq_of_val_eq (counted.trans entry.counted.symm)
  refine ⟨unsent, ?_⟩
  obtain ⟨asked, _⟩ := st.ordinary_asked sendFacts noErrors selected
  have owes : RetainedUdpEvent.step facts₀ c₀ (udpRunSent q (earlier ++ later))
      (.configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf why))))))
      (udpRunRefused q (earlier ++ later) why) :=
    ⟨rfl, rfl, rfl, trivial, Udp.Host.runStep_takeError_iff.mpr ⟨by simp, rfl, rfl, by simp, rfl, rfl⟩, rfl⟩
  have run' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ udpRefusedEvents c₀ q packet src sent why) (udpRunRefused q (earlier ++ later) why) := by
    simpa only [List.append_assoc, List.singleton_append] using Rfc.Runs.snoc (Rfc.Runs.snoc st.run asked) owes
  obtain ⟨runs, pending⟩ := PublicSourceRunStep.left (q := q.res) (packet := packet) (later := later) selected.ordinary
    selected.before
  rw [← selected.split] at runs pending
  have owed := (b.next_left storage ready.sends.1 selected.sends unsent.left_ runs pending).with_owed u'.turn
    core.num.Usize.MAX u.chosen (some (behindOptions (optionsOf m) why)) (errors := [ipSendRefusalOf why]) (sent := q.res.udp.host.sent + 1)
    (by simp) (by cases why <;> rfl)
  refine ⟨run', publicUdpReading_append_layer st.kept ⟨_, run'⟩
    (by
      change [Sum.inl (belowOf (.never why))] = [Sum.inl (Udp.Host.udpReading.below
        (downs (publicUdpLayerItems h ++ [.down (.request unit.requested)])) (.never why))]
      rw [udpReading_below_eq])
    rfl .nil (.cons ((udpReading_down_iff (.request unit.requested) (.send sent)).2 selected.request) .nil),
    ?_, ?_, ?_, ?_⟩
  · rw [unsent.frame]
    exact owed.with_ups (handlePort_layer_quiet h (step := [.down (.request unit.requested), .unsent why]) rfl)
  · intro free; rw [unsent.frame] at free; cases free
  · intro free; rw [unsent.frame] at free; cases free
  · exact (st.checks.next_left unsent.left_ :)

end Unsent

end StackGlue.Poll
