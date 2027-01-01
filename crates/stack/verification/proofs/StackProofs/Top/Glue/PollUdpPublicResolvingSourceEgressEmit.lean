import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressAsked

/-! # Native `emit` of the datagram the chosen row sends next

The octets are that datagram's, and it leaves its row. The run records the SEND of an ordinary
packet. It never held an entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Emit

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem PublicSourceState.emit_entry {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {out : Slice U8}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (queued : e ∈ entries) (sends : UdpSendsAt mem u e.slot e.pos) (chosen : u.chosen = e.slot)
    (ready : RetainedReady mem u n unit) (asked : e.Asked (cfgWithLive c₀ q.live) u unit)
    (size : out.length = unit.len.val) :
    ∃ u' wire, udpEmit mem u now out = ok (u', wire) ∧
      (∃ addrs, SameIp unit.requested.source unit.requested.destination addrs ∧ Emitted mem u u' e.optionOctets e.datagram addrs wire) ∧
      PublicSourceState mem c₀ facts₀ n u' l h q tagged (publicSourceLeft entries e.slot e.pos) refusal := by
  have rows := udpRowsOkOfLawful storage.rows
  have ⟨_, _, _, _, _, next⟩ := sends
  obtain ⟨_, _, w⟩ := st.body.front queued next.toUdpQueuedAt
  obtain ⟨addrs, sameIp⟩ := e.sameIp u
  rw [← asked.source, ← asked.destination] at sameIp
  obtain ⟨u', wire, ran, emitted⟩ := udp_emit_next (now := now) rows (.of_chain storage.metas) (.of_chain storage.payload)
    st.body.count st.body.boot.mode st.body.bootstrapMode ready.ready (chosen ▸ next.read) next.view next.place w.entryEq
    (by rw [w.options, w.lenEq]; exact e.occ.fit.inside) sameIp size
  rw [w.portEq, w.octetsEq, w.options] at emitted
  have left := st.entry_left storage (st.body.present e queued).1 sends
    (publicSourceAt_iff.mpr ⟨e, queued, rfl, rfl⟩) (chosen ▸ emitted.left_)
  exact ⟨u', wire, ran, ⟨addrs, sameIp, emitted⟩, left.with_selection rows (by unfold UdpPullFrame; rw [emitted.frame]) left.body.count
    fun i _ => .refl mem _ i⟩

theorem PublicSourceState.emit_ordinary {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged earlier later : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {k : Nat}
    {packet : Udp.Host.PendingSend} {src : Udp.Host.Address} {addrs : Udp.IpAddrs} {sent : Udp.Host.IpSend}
    {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)} {out : Slice U8}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries none) (ready : RetainedReady mem u n unit)
    (selected : ColdWildcardOrdinarySelected mem c₀ u q tagged earlier later entries k packet src addrs sent unit)
    (size : out.length = unit.len.val) :
    ∃ u' wire, udpEmit mem u now out = ok (u', wire) ∧ Emitted mem u u' (Udp.Host.optionOctets packet.request) (udpDatagramOf packet) addrs wire ∧
      downRel (.unit unit.requested wire.val) (.send sent) ∧
      PublicSourceState mem c₀ facts₀ n u'
        (l ++ [.retainedSend (udpSendFactsAt c₀ q packet) packet.request src sent])
        (h ++ [PublicUdpHistoryItem.layerEvent (.down (.unit unit.requested wire.val))])
        (udpRunSent q (earlier ++ later)) (earlier ++ later)
        (publicSourceLeft entries u.chosen k) none := by
  have b := st.body
  have noError := ready.ready.1
  obtain ⟨_, noErrors⟩ := b.free noError
  obtain ⟨_, _, _, _, _, next, entry⟩ := selected.entry
  obtain ⟨o, native, port, _⟩ := entry.outbound
  obtain ⟨options, data, few⟩ := entry.parts
  obtain ⟨u', wire, ran, emitted⟩ := udp_emit_next (now := now) (udpRowsOkOfLawful storage.rows) (.of_chain storage.metas)
    (.of_chain storage.payload) b.count b.boot.mode b.bootstrapMode ready.ready next.read next.view next.place native few
    selected.sameIp size
  rw [port, entry.dst_port, options, data] at emitted
  have down := selected.unit _ emitted.layout
  refine ⟨u', wire, ran, emitted, down, ?_⟩
  obtain ⟨step, sub⟩ := st.ordinary_asked sendFacts noErrors selected
  have run' := Rfc.Runs.snoc st.run step
  obtain ⟨runs, pending⟩ := PublicSourceRunStep.left (q := q.res) (packet := packet) (later := later) selected.ordinary
    selected.before
  rw [← selected.split] at runs pending
  have owed := (b.next_left storage ready.sends.1 selected.sends emitted.left_ runs pending).with_owed u'.turn
    core.num.Usize.MAX u.send_error_at none (errors := []) (sent := q.res.udp.host.sent + 1) (Nat.zero_le _) rfl
  refine ⟨run', publicUdpReading_append_layer (step := [.down (.unit unit.requested wire.val)]) st.kept ⟨_, run'⟩ rfl rfl .nil
    (.cons ((udpReading_down_iff (.unit unit.requested wire.val) (.send sent)).2 down) .nil), ?_, ?_, ?_, ?_⟩
  · rw [emitted.frame, noError]
    exact owed.with_ups (handlePort_layer_quiet h (step := [.down (.unit unit.requested wire.val)]) rfl)
  · exact fun _ _ p hp => st.slotSound noError noErrors p (sub p hp)
  · exact fun _ e' he hop failed =>
      let ⟨e, old, was⟩ := NoNewFailure.left entries u.chosen k e' he hop failed; st.lookupSound noError e old hop was
  · exact (st.checks.next_left emitted.left_ :)

end Emit

end StackGlue.Poll
