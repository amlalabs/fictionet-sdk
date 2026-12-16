import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLeave
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressAsked
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendRefused

/-! # Native `unsent` of the chosen head

IP or Link refused the SEND. The first entry leaves its row and its report is
owed. No report has gone up. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Unsent

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The row `unsent` wrote, without the sender selection and the owed report. -/
theorem UdpHeadUnsent.written {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState}
    {why : fictionet_interface_datagrams.SendRefusal} {sock : Socket U P} {m : Meta} {rest : List Meta}
    {met : Slice Meta} {pay : Slice U8} (unsent : UdpHeadUnsent mem s s' why)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay) :
    ∃ tx', UdpSendRowWritten mem s { s with rows := s'.rows } s.chosen sock
        { sock with tx := tx', wait_v6 := .None } ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx' rest met pay := by
  obtain ⟨sock0, tx', m0, rest0, met0, pay0, read0, written, view0, view'⟩ := unsent.row
  obtain rfl := Option.some.inj (Library.ok_inj (read0.symm.trans read))
  obtain ⟨entries, rfl, rfl⟩ := view_det view0 view
  obtain ⟨_, rfl⟩ := List.cons.inj entries
  exact ⟨tx', ⟨rfl, unsent.count, read0, written, unsent.other, rfl, rfl, rfl, rfl, rfl⟩, view'⟩

theorem PublicSourceState.unsent_entry {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {e : PublicSourceEntry} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups none)
    (queued : e ∈ entries) (head : e.pos = 0) (chosen : u.chosen = e.slot) (ready : RetainedReady mem u n unit)
    (run : udpUnsent mem u now why = ok u') :
    UdpHeadUnsent mem u u' why ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged (publicSourceLeft (entries.map (·.settled)) e.slot)
        (lookups.set e.slot .none) (some (e.occ, why)) := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨noError, _, sock, met, pay, m, rest, _, _, rfl, inside, read, view, _⟩ := ready.ready
  have top : publicSourceAt (entries.map (·.settled)) u.chosen 0 = true := publicSourceAt_iff.mpr
    ⟨_, List.mem_map_of_mem queued, e.settled_slot.trans chosen.symm, by simpa using head⟩
  have unsent := udp_unsent_head_of_run laws read view run
  refine ⟨unsent, ?_⟩
  obtain ⟨tx', written, view'⟩ := unsent.written read view
  have body := st.body.entry_left inside top written rfl view view'
  have settled := publicSourceLeft_settled entries u.chosen
  have checks := st.checks.written written (show UdpRowChecksTrue _ sock from st.checks _ _ read)
  have owed := body.owes (occ := e.occ) noError settled (by change e.slot.val < _; rw [← chosen]; exact inside)
    ⟨_, by rw [show e.occ.slot = u.chosen from chosen.symm]; exact written.written⟩ u'.turn
    core.num.Usize.MAX why
  have frame := unsent.frame
  rw [show u.chosen = e.occ.slot from chosen] at frame owed checks
  change PublicSourceState mem c₀ facts₀ n u' l h q tagged
    (publicSourceLeft (entries.map (·.settled)) e.occ.slot) (lookups.set e.occ.slot .none) _
  rw [frame]
  exact ⟨st.run, st.kept, .inr (owed.config.send_error.resolve_left (by simp)), owed,
    (fun free => nomatch free), (fun free => nomatch free), fun i sock read => checks i sock read⟩

theorem PublicSourceState.unsent_ordinary {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs}
    {sent : Udp.Host.IpSend} {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups none)
    (ordinary : publicSourceAt entries u.chosen 0 = false) (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later packet src addrs sent unit)
    (run : udpUnsent mem u now why = ok u') :
    UdpHeadUnsent mem u u' why ∧
      PublicSourceState mem c₀ facts₀ n u' (l ++ udpRefusedEvents c₀ q packet src sent why)
        (h ++ [.down (.request unit.requested), .unsent why].map PublicUdpHistoryItem.layerEvent)
        (udpRunRefused q (earlier ++ later) why) (earlier ++ later)
        (publicSourceLeft (entries.map (·.settled)) u.chosen) lookups none := by
  have laws := udpRowsOkOfLawful storage.rows
  have b := st.body
  have noError := ready.ready.1
  obtain ⟨_, noErrors⟩ := b.free noError
  have front : publicSourceAt (entries.map (·.settled)) u.chosen 0 = false := by
    rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact ordinary
  obtain ⟨sock, m, rest, met, pay, read, view, _⟩ := selected.entry
  have inside : u.chosen.val < n.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, lt, _⟩ := ready.ready; exact lt
  have unsent := udp_unsent_head_of_run laws read view run
  refine ⟨unsent, ?_⟩
  obtain ⟨tx', written, view'⟩ := unsent.written read view
  obtain ⟨asked, _⟩ := st.ordinary_asked sendFacts noErrors selected
  have owes : RetainedUdpEvent.step facts₀ c₀ (udpRunSent q (earlier ++ later))
      (.configured (.pull (.base (.ordinary (.takeError (ipSendRefusalOf why))))))
      (udpRunRefused q (earlier ++ later) why) :=
    ⟨rfl, rfl, rfl, trivial, Udp.Host.runStep_takeError_iff.mpr ⟨by simp, rfl, rfl, by simp, rfl⟩, rfl⟩
  have run' : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ udpRefusedEvents c₀ q packet src sent why) (udpRunRefused q (earlier ++ later) why) := by
    simpa only [List.append_assoc, List.singleton_append] using Rfc.Runs.snoc (Rfc.Runs.snoc st.run asked) owes
  have whole := b
  rw [selected.split] at whole
  have left := whole.ordinary_left inside front selected.first written rfl view view'
  have frame := unsent.frame
  have owed := left.with_owed (publicSourceLeft_settled entries u.chosen) u'.turn core.num.Usize.MAX u.chosen
    (some why) (.inr (ne_unfit inside)) (errors := [ipSendRefusalOf why]) (sent := q.res.udp.host.sent + 1)
    (by simp) rfl
  have checks := st.checks.written written (show UdpRowChecksTrue _ sock from st.checks _ _ read)
  refine ⟨run', publicUdpReading_append_layer st.kept ⟨_, run'⟩
    (by
      change [Sum.inl (belowOf (.never why))] = [Sum.inl (Udp.Host.udpReading.below
        (downs (publicUdpLayerItems h ++ [.down (.request unit.requested)])) (.never why))]
      rw [udpReading_below_eq])
    rfl .nil (.cons ((udpReading_down_iff (.request unit.requested) (.send sent)).2 selected.request) .nil),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [frame]; exact .inr (ne_unfit inside)
  · have body := owed.with_ups (handlePort_layer_quiet h
      (step := [.down (.request unit.requested), .unsent why]) rfl)
    rw [frame]
    exact body
  · intro free; rw [frame] at free; cases free
  · intro free; rw [frame] at free; cases free
  · rw [frame]; exact checks

end Unsent

end StackGlue.Poll
