import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLeave
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressAsked

/-! # Native `emit` of the chosen head

The octets are the datagram of the first entry, which leaves its row. The run
records the SEND of an ordinary packet. It never held an entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Emit

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The row `emit` wrote, without the sender selection. -/
theorem UdpHeadEmitted.written {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState} {d : Udp.Datagram}
    {addrs : Udp.IpAddrs} {wire : Slice U8} {sock : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta}
    {pay : Slice U8} (emitted : UdpHeadEmitted mem s s' d addrs wire)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows s.chosen = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay) :
    ∃ tx', UdpSendRowWritten mem s { s with rows := s'.rows } s.chosen sock
        { sock with tx := tx', wait_v6 := .None } ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst tx' rest met pay := by
  obtain ⟨sock0, tx', m0, rest0, met0, pay0, read0, written, view0, _, view'⟩ := emitted.row
  obtain rfl := Option.some.inj (Library.ok_inj (read0.symm.trans read))
  obtain ⟨entries, rfl, rfl⟩ := view_det view0 view
  obtain ⟨_, rfl⟩ := List.cons.inj entries
  exact ⟨tx', ⟨rfl, emitted.count, read0, written, emitted.other, rfl, rfl, rfl, rfl, rfl⟩, view'⟩

theorem PublicSourceState.emit_entry {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out wire : Slice U8}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups refusal)
    (queued : e ∈ entries) (head : e.pos = 0) (chosen : u.chosen = e.slot) (ready : RetainedReady mem u n unit)
    (asked : e.Asked (cfgWithLive c₀ q.live) u unit) (size : out.length = unit.len.val)
    (run : udpEmit mem u now out = ok (u', wire)) :
    (∃ addrs, SameIp unit.requested.source unit.requested.destination addrs ∧
      UdpHeadEmitted mem u u' e.datagram addrs wire) ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged (publicSourceLeft (entries.map (·.settled)) e.slot)
        (lookups.set e.slot .none) refusal := by
  have laws := udpRowsOkOfLawful storage.rows
  have member : e.settled ∈ entries.map (·.settled) := List.mem_map_of_mem queued
  have slot : e.settled.slot = u.chosen := e.settled_slot.trans chosen.symm
  obtain ⟨_, _, sock, met, pay, m, rest, _, _, rfl, inside, read, view, _⟩ := ready.ready
  obtain ⟨top, _, ⟨check, w⟩, wait⟩ := st.body.front member (by simpa using head) (by rw [slot]; exact read) view
  obtain ⟨addrs, sameIp⟩ := e.sameIp u
  rw [← asked.source, ← asked.destination] at sameIp
  obtain ⟨_, _, ran, emitted⟩ := udp_emit_head (now := now) storage.rows st.body.count st.body.boot.mode
    st.body.bootstrapMode ready.ready read view w.entryEq wait sameIp size
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans ran)
  rw [w.portEq, w.octetsEq] at emitted
  have data : (⟨e.settled.srcPort.val, e.settled.dstPort.val, octs e.settled.payload⟩ : Udp.Datagram) = e.datagram := by
    cases e <;> rfl
  rw [data] at emitted
  refine ⟨⟨addrs, sameIp, emitted⟩, ?_⟩
  obtain ⟨tx', written, view'⟩ := emitted.written read view
  have frame := emitted.frame
  rw [slot] at top
  have left := st.moved (st.body.entry_left inside top written rfl view view') rfl rfl (fun _ _ => set_none_failed)
    (st.checks.written written (show UdpRowChecksTrue _ sock from st.checks _ _ read))
  have done := left.with_selection laws (u' := u') (by unfold UdpPullFrame; rw [frame]) left.body.count
    fun i _ => .refl mem _ i
  rw [publicSourceLeft_settled, chosen] at done
  exact done

theorem PublicSourceState.emit_ordinary {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs}
    {sent : Udp.Host.IpSend} {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out wire : Slice U8}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (entries.map (·.settled)) lookups none)
    (ordinary : publicSourceAt entries u.chosen 0 = false) (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later packet src addrs sent unit)
    (size : out.length = unit.len.val) (run : udpEmit mem u now out = ok (u', wire)) :
    UdpHeadEmitted mem u u' (udpDatagramOf packet) addrs wire ∧
      downRel (.unit unit.requested wire.val) (.send sent) ∧
      PublicSourceState mem c₀ facts₀ n u'
        (l ++ [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent])
        (h ++ [PublicUdpHistoryItem.layerEvent (.down (.unit unit.requested wire.val))])
        (udpRunSent q (earlier ++ later)) (earlier ++ later)
        (publicSourceLeft (entries.map (·.settled)) u.chosen) lookups none := by
  have b := st.body
  have noError := ready.ready.1
  obtain ⟨_, noErrors⟩ := b.free noError
  have front : publicSourceAt (entries.map (·.settled)) u.chosen 0 = false := by
    rw [publicSourceAt_map fun e => ⟨e.settled_slot, e.settled_pos⟩]; exact ordinary
  obtain ⟨sock, m, rest, met, pay, read, view, status, entry⟩ := selected.entry
  obtain ⟨o, native, port, _⟩ := entry.outbound
  have inside : u.chosen.val < n.val := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl, lt, _⟩ := ready.ready; exact lt
  have queued : packet ∈ q.res.pending := by
    rw [← b.queueMap, selected.split, List.map_append, List.map_cons]
    exact List.mem_append_right _ List.mem_cons_self
  have wait : ∀ a, m.remote = .V4 a → sock.wait_v6 = .None := by
    intro a remote
    have isV4 : packet.request.destination.isV4 = true := by rw [← entry.destination, remote]; rfl
    rw [ipv4SendsReady_of_retained_run st.run packet queued isV4] at status
    generalize sock.wait_v6 = w at status ⊢
    cases status; rfl
  obtain ⟨_, _, ran, emitted⟩ := udp_emit_head (now := now) storage.rows b.count b.boot.mode b.bootstrapMode
    ready.ready read view native wait selected.sameIp size
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans ran)
  rw [show (⟨o.srcPort.val, m.port.val, octs (octetsOf pay.val m)⟩ : Udp.Datagram) = udpDatagramOf packet by
    rw [port, entry.dst_port, entry.data]] at emitted
  have down := selected.unit _ emitted.layout
  refine ⟨emitted, down, ?_⟩
  obtain ⟨tx', written, view'⟩ := emitted.written read view
  obtain ⟨step, sub⟩ := st.ordinary_asked sendFacts noErrors selected
  have run' := Rfc.Runs.snoc st.run step
  have whole := b
  rw [selected.split] at whole
  have left := whole.ordinary_left inside front selected.first written rfl view view'
  have frame := emitted.frame
  have owed := left.with_owed (publicSourceLeft_settled entries u.chosen) u'.turn core.num.Usize.MAX u.send_error_at none
    (.inl rfl) (errors := []) (sent := q.res.udp.host.sent + 1) (Nat.zero_le _) rfl
  refine ⟨run', publicUdpReading_append_layer (step := [.down (.unit unit.requested wire.val)]) st.kept ⟨_, run'⟩ rfl rfl .nil
    (.cons ((udpReading_down_iff (.unit unit.requested wire.val) (.send sent)).2 down) .nil), ?_, ?_, ?_, ?_, ?_⟩
  · rw [frame]; exact .inl noError
  · have body := owed.with_ups (handlePort_layer_quiet h (step := [.down (.unit unit.requested wire.val)]) rfl)
    rw [frame, noError]
    exact body
  · exact fun _ _ p hp => st.slotSound noError noErrors p (sub p hp)
  · exact fun _ => st.lookupSound noError
  · have checks := st.checks.written written (show UdpRowChecksTrue _ sock from st.checks _ _ read)
    exact checks

end Emit

end StackGlue.Poll
