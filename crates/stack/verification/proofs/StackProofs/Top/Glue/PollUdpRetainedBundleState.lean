import UdpLayer.Top.Form.RetainedProjects
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry
import StackProofs.Top.Glue.PollUdpLiveFacts

/-! Snapshot-free live retained UDP bundle relation, constructor witness,
and cold wildcard placeholder separation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedLiveBundleState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsBund (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Live retained transmit queue on one socket row. -/
structure RetainedTxQueue (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (ports boots : List Udp.Host.ReceivePort)
    (q : Queue U P) (pending : List Udp.Host.PendingSend)
    (es : List Meta) (met : Slice Meta) (pay : Slice U8) : Prop where
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay
  cap : c.cap ≤ pay.length
  sends : List.Forall₂ (RetainedSendOf c ports boots pay.val) es pending

/-- Live retained socket-row correspondence (same `handle` and `rx` as
`UdpLayerSim.Row`, with `RetainedTxQueue` on `sock.tx`). -/
structure RetainedRow (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (q : Udp.Host.Run) (ups : List Up') (i : Usize)
    (sock : Socket U P) (pending : List Udp.Host.PendingSend) : Prop where
  handle : handlePort ups i = if sock.port = 0#u16 then nullPort else portOfSock sock
  rx : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q.host.held sock es met pay
  tx : ∃ es met pay, RetainedTxQueue mem c q.host.ports q.host.bootstrap sock.tx pending es met pay

/-- Snapshot-free live retained table invariant (matching all `Sim` and
`UdpSizeNormalBody` fields, with `RetainedRow` replacing `UdpLayerSim.Row`). -/
structure RetainedUdpNormalBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses
  bootstrapMode : s.bootstrap.mode = c.boot
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64
  count : (uRowsBund mem).count s.rows = ok n
  slots : Udp.Host.udpSlotCount (uRowsBund mem) s.rows = c.slotCount
  ports : ∀ p, p ∈ q.udp.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s'
  nodup : q.udp.host.ports.Nodup
  apart : ∀ i j s' s'', i.val < n.val → j.val < n.val →
    (uRowsBund mem).row s.rows i = ok (some s') → (uRowsBund mem).row s.rows j = ok (some s'') →
    s'.port ≠ 0#u16 → s''.port ≠ 0#u16 → i ≠ j → ¬ (portOfSock s').Overlaps (portOfSock s'')
  heldPorts : ∀ d ∈ q.udp.host.held, d.port ∈ q.udp.host.ports
  errs : q.udp.errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  sentBound : q.udp.errors.length ≤ q.udp.host.sent
  perm : ((List.range n.val).flatMap (fun i =>
    tagged.filterMap fun e => if e.1.val = i then some e.2.taken else none)).Perm q.udp.sending
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  boot : BootOk mem c s.rows q.udp.host.bootstrap n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  heads : ResolutionHeads mem s.rows n (fun i => (pendingAtRow i tagged).head?)
  emptyRow : ∀ i, i.val < n.val → (uRowsBund mem).row s.rows i = ok none →
    pendingAtRow i tagged = [] ∧ handlePort ups i = nullPort
  fifo : ∀ i sock, i.val < n.val → (uRowsBund mem).row s.rows i = ok (some sock) →
    RetainedRow mem c q.udp ups i sock (pendingAtRow i tagged)
  tailsReady : ∀ i packet, packet ∈ (pendingAtRow i tagged).drop 1 → packet.resolution = .ready
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, (uRowsBund mem).row s.rows entry.1 = ok (some sock)
  emptyReady : ∀ i sock, i.val < n.val → (uRowsBund mem).row s.rows i = ok (some sock) →
    sock.tx.len = 0#usize → sock.wait_v6 = .None

/-- A state whose queued sends all have the source the settings of now give them, with the record of
how each was accepted, is a retained state. -/
theorem UdpSizeNormalBody.toRetained {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : UdpSizeNormalBody mem c s q ups n tagged) (hAcc : RetainedTableAccepted mem c q n s tagged) :
    RetainedUdpNormalBody mem c s q ups n tagged := by
  have hPerm : ((List.range n.val).flatMap (fun i =>
      tagged.filterMap fun e => if e.1.val = i then some e.2.taken else none)).Perm
        q.udp.sending := by
    rw [← b.agrees, ← b.queueMap]
    exact flatMap_filterMap_perm_map (fun e he => (b.tagPresent e he).1)
  refine
    { config := b.sim.config, bootstrapMode := b.sim.bootstrapMode, ephemeral := b.sim.ephemeral,
      count := b.sim.count, slots := b.sim.slots, ports := b.sim.ports, nodup := b.sim.nodup,
      apart := b.sim.apart, heldPorts := b.sim.heldPorts, errs := b.sim.errs,
      sentBound := b.sim.sentBound, perm := hPerm, far := b.sim.far, boot := b.sim.boot,
      agrees := b.agrees, queueMap := b.queueMap, heads := b.heads,
      emptyRow := fun i hi hN => by
        have hEmp : pendingAtRow i tagged = [] := by
          by_contra hNe
          cases hP : pendingAtRow i tagged with
          | nil => exact hNe hP
          | cons hd _ =>
            have hMem : hd ∈ pendingAtRow i tagged := by rw [hP]; exact List.mem_cons_self
            obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hMem
            split at heEq
            · rename_i hEi; obtain ⟨_, sk, hR⟩ := b.tagPresent e heMem
              rw [hEi, hN] at hR; cases Library.ok_inj hR
            · cases heEq
        obtain ⟨_, _, hRowsSim, _⟩ := b.sim.rows
        exact ⟨hEmp, (hRowsSim i hi hN).2⟩
      fifo := fun i sock hi hR => by
        have r0 := b.fifo i sock hi hR
        obtain ⟨es, met, pay, hTx⟩ := r0.tx
        obtain ⟨es2, met2, pay2, hV2, hLen2, hAcc2⟩ := hAcc i sock hi hR
        obtain ⟨rfl, rfl, rfl⟩ := view_det hTx.view hV2
        refine ⟨r0.handle, r0.rx, ⟨es, met, pay, ⟨hTx.view, hTx.cap, ?_⟩⟩⟩
        rw [List.forall₂_iff_get]
        refine ⟨hLen2, fun k hk1 hk2 => ?_⟩
        have hSendK : SendOf c pay.val (es[k]'hk1) ((pendingAtRow i tagged)[k]'hk2).taken := by
          have := (List.forall₂_iff_get.mp hTx.sends).2 k hk1 (by simpa [List.length_map] using hk2)
          simpa using this
        exact RetainedSendOf.of_sendOf hSendK (hAcc2 k hk1 hk2)
      tailsReady := b.tailsReady, tagPresent := b.tagPresent, emptyReady := b.emptyReady }

/-- Steady-state live retained UDP bundle witness (`.synced` +
`ReportSlotSound`), snapshot-free and closed under arbitrary slow syncs, calls,
arrivals, and egress. -/
structure RetainedUdpBundleState (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  body : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged
  slotSound : q.res.ReportSlotSound

/-- Existential steady-state retained UDP bundle relation for `UdpBundlePack`
and `StagedUdpSyncBatchStepWhenSocket`. -/
def RetainedUdpBundleRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) : Prop :=
  ∃ q tagged, RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged

end RetainedLiveBundleState

#print axioms UdpSizeNormalBody.toRetained
end StackGlue.Poll
