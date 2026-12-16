import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressEmit

/-! # Native `udp_step` that sent a wildcard which may have waited

The step chose a row whose first entry is a tracked wildcard, and the datagram
went out on bare IP or Ethernet. The entry left with its lookup. Every other row
keeps its queue and its lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingEmit

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The octets and the row of an `emit`, read from the table without lookups. -/
theorem ColdWildcardEmitted.put_back {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {lookups : ColdWildcardLookups}
    {s s' p p' : UdpState} {occ : ColdWildcardOccurrence} {wire : Slice U8}
    (emitted : ColdWildcardEmitted mem p p' occ wire) (before : UdpLookupsCleared mem lookups s p)
    (after : UdpLookupsCleared mem (lookups.set occ.slot .none) s' p')
    (idle : ∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row p.rows occ.slot = ok (some sock) →
      sock.wait_v6 = .None) :
    ColdWildcardResolvingEmitted mem s s' occ wire := by
  have sources : p.source4 = s.source4 ∧ p.source6 = s.source6 := by rw [before.frame]; exact ⟨rfl, rfl⟩
  have layout := emitted.layout
  have encodes := emitted.encodes
  rw [sources.1, sources.2] at layout encodes
  have frame := emitted.frame
  refine ⟨emitted.length, emitted.payload, layout, encodes, ?_, ?_, ?_, ?_, fun j other => ?_⟩
  · have a := after.frame
    rw [frame] at a
    have b := before.frame
    rw [b] at a
    cases s'
    cases s
    simp only [Udp.mk.injEq, true_and] at a ⊢
    obtain ⟨_, turn, _⟩ := a
    grind
  · have := congrArg Udp.turn after.frame
    change p'.turn = s'.turn at this
    rw [← this]; exact emitted.turn
  · exact after.count.symm.trans (emitted.count.trans before.count)
  · obtain ⟨sock, tx', m, rest, met, check, pay, read, read', view, entry, view'⟩ := emitted.row
    obtain ⟨old, here, rfl⟩ := before.back read
    have none_ := idle _ read
    rw [after.same_row rows (ColdWildcardLookups.set_same ..)] at read'
    rw [ColdWildcardLookup.clear_tx] at view
    refine ⟨old, tx', m, rest, met, check, pay, here, ?_, view, entry, view'⟩
    rw [read']
    cases l : lookups occ.slot with
    | none =>
      rw [l] at none_
      change old.wait_v6 = .None at none_
      simp only [ColdWildcardLookup.clear]
      rw [← none_]
    | resolving _ | failed _ => rfl
  · obtain ⟨o, _, acc⟩ := rows.law.agree s.rows j
    have there := emitted.other j other
    have now_ := after.row j
    rw [ColdWildcardLookups.set_other _ other, there, before.row, acc.row] at now_
    rw [acc.row]
    obtain ⟨o', _, acc'⟩ := rows.law.agree s'.rows j
    rw [acc'.row] at now_ ⊢
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some _ => simp at now_
    | some old =>
      cases o' with
      | none => simp at now_
      | some new =>
        simp only [Std.bind_ok, Option.map_some] at now_
        have eq := Option.some.inj (Library.ok_inj now_)
        have waitOld := before.waits j old
        have waitNew := after.waits j new
        rw [ColdWildcardLookups.set_other _ other] at waitNew
        cases l : lookups j with
        | none => rw [l] at eq; exact congrArg (fun k => ok (some k)) eq.symm
        | resolving _ | failed _ =>
          have some_ : lookups j ≠ .none := by rw [l]; intro h; cases h
          have waits := (waitNew some_ acc'.row).trans (waitOld some_ acc.row).symm
          rw [l] at eq
          simp only [ColdWildcardLookup.clear] at eq
          cases new
          cases old
          simp only [Socket.mk.injEq] at eq waits ⊢
          grind

/-- Native `emit` of the wildcard `prepare` took, in either phase. -/
theorem ColdWildcardPhase.emitted_either {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s prepared s' : UdpState} {l : List RetainedUdpEvent}
    {h : List UdpPullHistoryItem} {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence}
    {phase : ColdWildcardPhase} {wcLog : List ColdWildcardEvent} {tick : U64} {out wire : Slice U8}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n prepared l h
      (before.map (·.settled) ++ ⟨occ, 0, phase.afterPrepare (coldWildcardSource occ s)⟩ :: after.map (·.settled))
      none wcLog)
    (chosen : prepared.chosen = occ.slot) (noError : prepared.send_error = none)
    (sources : prepared.source4 = s.source4 ∧ prepared.source6 = s.source6)
    (size : out.length = 8 + occ.payload.length) (small : 8 + occ.payload.length ≤ Udp.maxLength)
    (run : udpEmit mem prepared tick out = ok (s', wire)) :
    ColdWildcardEmitted mem prepared s' occ wire ∧
    ColdWildcardManyRel mem c₀ facts₀ n s' l h ((before ++ after).map fun t => t.settled.behindHead occ.slot) none
      (wcLog ++ [.emitReachedSource occ (coldWildcardSource occ s) wire.val]) := by
  cases phase with
  | unchecked =>
    obtain ⟨_, emitted, _, next⟩ := coldWildcardMany_emit_unchecked_of_run storage rel chosen noError size small run
    rw [sources.1, sources.2, ← List.map_append, List.map_map] at next
    exact ⟨emitted, next⟩
  | _ =>
    obtain ⟨_, _, _, _, emitted, _, next⟩ := coldWildcardMany_emit_selected_of_run storage rel size small run
    rw [← List.map_append, List.map_map] at next
    exact ⟨emitted, next⟩

end ResolvingEmit

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {driver : device.Device D} {now : time.Instant}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {isIp : Bool} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- A step that sent: what UDP prepared, the slice it wrote, and the device side. -/
private theorem sent_media_of_run {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Sent, s', dev', set')) :
    ∃ header ready body wire,
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now = ok (some header, ready) ∧
      udpEmit udp.fictionet_layer_udpmemoryMemoryInst ready s.stack.last_now body = ok (set'.udp.udp, wire) ∧
      body.length = header.len.val ∧ set'.udp.count = set.udp.count ∧
      ColdWildcardResolvingSentMedia driver udp s s' now dev dev' set set' isIp header ready body wire := by
  cases isIp with
  | true =>
    obtain ⟨sent⟩ := bare_udp_step_sent_of_run step
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, written⟩ := udp_ip_step_sent_operations driver tcp udp step
    exact ⟨_, _, _, _, sent.prepare, sent.emit, sent.payloadLen, by rw [written], .bareIp sent⟩
  | false =>
    obtain ⟨v, sent⟩ := udp_step_ethernet_sent_of_run driver tcp udp step
    exact ⟨_, _, _, _, sent.prepare, sent.written.udp,
      by rw [sent.written.bodyLength, sent.payloadRange]; omega, by rw [sent.sockets], .ethernet sent⟩

/-- The native step sent the wildcard first on the row `prepare` chose. -/
theorem coldWildcardResolving_udp_step_sent_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {s s' : iface.InterfaceOf R MB} {dev dev' : D} {set set' : Sockets}
    {history : ColdWildcardResolvingHistory}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s now dev set = ok (.Sent, s', dev', set'))
    (initial : history.At udp c₀ facts₀ n set)
    (wild : ∀ header ready, udpPrepare udp.fictionet_layer_udpmemoryMemoryInst set.udp.udp s.stack.last_now =
      ok (some header, ready) → coldWildcardAt history.base.tracked ready.chosen 0 = true) :
    ∃ before after occ phase header ready body wire,
      ColdWildcardHeadPrepared udp.fictionet_layer_udpmemoryMemoryInst n set.udp.udp ready s.stack.last_now
        history.base before after occ phase header ∧
      udpEmit udp.fictionet_layer_udpmemoryMemoryInst ready s.stack.last_now body = ok (set'.udp.udp, wire) ∧
      ColdWildcardResolvingSentMedia driver udp s s' now dev dev' set set' isIp header ready body wire ∧
      ColdWildcardResolvingEmitted udp.fictionet_layer_udpmemoryMemoryInst ready set'.udp.udp occ wire ∧
      (history.next ⟨[], [], [.prepareSelectSource occ (coldWildcardSource occ set.udp.udp),
          .emitReachedSource occ (coldWildcardSource occ set.udp.udp) wire.val]⟩
        ((before ++ after).map fun t => t.settled.behindHead occ.slot) none
        (history.lookups.set occ.slot .none) []).At udp c₀ facts₀ n set' := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨header, ready, body, wire, prepare, emit, size, sameCount, media⟩ := sent_media_of_run step
  have logged := initial.2.1
  have oldHead : ∀ i, history.lookups i ≠ .none →
      ∃ t ∈ history.base.tracked, t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6 := by
    obtain ⟨_, _, _, _, st⟩ := initial; exact st.body.lookupHead
  obtain ⟨_, sound, freeR, p, readyP, cleared, rel, ⟨before, after, occ, phase, taken⟩ | ⟨head, _, _⟩⟩ :=
    coldWildcardResolving_prepare_some storage initial prepare
  swap
  · have := head.ordinary
    rw [wild _ _ prepare] at this; cases this
  have split_ := taken.head.tracked
  rw [split_] at rel oldHead logged
  have selected := taken.head.selected
  have selectedP : readyP.chosen = occ.slot := by rw [taken.sameP.2]; exact selected
  have source : coldWildcardSource occ p = coldWildcardSource occ set.udp.udp := by
    unfold coldWildcardSource; rw [taken.sameP.1]
  obtain ⟨_, prepared⟩ := taken.head.prepared
  have bodySize : body.length = 8 + occ.payload.length := size.trans prepared.len
  obtain ⟨sock, m, rest, met, check, pay, read, _, view, checks, entry⟩ := taken.row
  obtain ⟨p', emitP, cleared'⟩ := udp_emit_cleared rows (lookups := history.lookups) (by rw [selected]; exact read)
    view checks entry bodySize (by rw [selected]; exact taken.family) cleared emit
  rw [selected] at cleared'
  have mid := coldWildcard_prepare_either storage rel taken.prepareP selectedP
  have idle : ∀ sk, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
      readyP.rows occ.slot = ok (some sk) → sk.wait_v6 = .None := by
    intro sk readP
    obtain ⟨_, _, st⟩ := mid
    obtain rfl := Option.some.inj (Library.ok_inj ((cleared.fwd read).symm.trans readP))
    have member : ∀ ph, (⟨occ, 0, ph⟩ : ColdWildcardTracked) ∈
        before.map (·.settled) ++ ⟨occ, 0, ph⟩ :: after.map (·.settled) := fun _ =>
      List.mem_append_right _ List.mem_cons_self
    have nonempty : sock.tx.len ≠ 0#usize := fun h0 => by
      have := view.len; rw [h0] at this; simp at this
    have head := st.body.heads _ _ taken.inside readP (by rw [ColdWildcardLookup.clear_tx]; exact nonempty)
    have top := coldWildcardAt_iff.mpr ⟨_, member (phase.afterPrepare (coldWildcardSource occ p)), rfl, rfl⟩
    dsimp only at top
    rwa [ite_eq_left top] at head
  have sameSources : readyP.source4 = p.source4 ∧ readyP.source6 = p.source6 := by
    have frame := prepared.select.frame
    unfold UdpPullFrame at frame
    rw [taken.sameP.1, taken.sameP.2, prepared.state]
    dsimp only
    rw [frame]
    exact ⟨rfl, rfl⟩
  have out := ColdWildcardPhase.emitted_either storage mid selectedP (cleared.choice.2.trans freeR) sameSources bodySize
    prepared.small emitP
  have kept := ColdWildcardHeadsKept.left (before := before) (after := after) (occ := occ) (phase := phase)
    history.lookups (·.settled) fun _ => ⟨rfl, rfl⟩
  refine ⟨before, after, occ, phase, header, ready, body, wire, taken.head, emit, media,
    out.1.put_back rows cleared cleared' idle, .of_ready rows (sameCount.trans initial.1) ?_ cleared'
      (kept.lookupHead fun i some_ => oldHead i ((ColdWildcardLookups.set_none_some some_).2 ▸ some_))
      (ColdWildcardLookups.set_none_sound sound _) (kept.logged (logged.set_none _) [])⟩
  have next := out.2
  rw [source] at next
  simpa only [ColdWildcardResolvingHistory.next, ColdWildcardEgressHistory.next,
    ColdWildcardEgressEvents.append, List.append_nil, List.append_assoc, List.singleton_append] using next

#print axioms coldWildcardResolving_udp_step_sent_of_run

end StackGlue.Poll
