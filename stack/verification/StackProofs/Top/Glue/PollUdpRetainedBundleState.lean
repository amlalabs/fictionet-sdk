import StackProofs.Top.Glue.PollUdpRetainedBundleEntry

/-! Snapshot-free live retained UDP bundle relation, constructor witness,
embeddings from configured states, and cold wildcard placeholder separation. -/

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
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses s.send_error s.send_error_at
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

/-- Every `RetainedUdpNormalBody` yields `RetainedTableAccepted`. -/
theorem RetainedUdpNormalBody.toTableAccepted {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    RetainedTableAccepted mem c q n s tagged := by
  intro j sock hj hRow
  obtain ⟨es, met, pay, hTx⟩ := (b.fifo j sock hj hRow).tx
  refine ⟨es, met, pay, hTx.view, List.Forall₂.length_eq hTx.sends, fun k hk1 hk2 => ?_⟩
  exact ((List.forall₂_iff_get.mp hTx.sends).2 k hk1 hk2).accepted

/-- `RetainedUdpNormalBody` is invariant under extending `ups` when `handlePort`
is preserved at every row index. -/
theorem RetainedUdpNormalBody.with_ups {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups ups' : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (hSame : ∀ i : Usize, handlePort ups' i = handlePort ups i) :
    RetainedUdpNormalBody mem c s q ups' n tagged :=
  { config := b.config, bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral,
    count := b.count, slots := b.slots, ports := b.ports, nodup := b.nodup, apart := b.apart,
    heldPorts := b.heldPorts, errs := b.errs, sentBound := b.sentBound, perm := b.perm,
    far := fun i hi => by rw [hSame i]; exact b.far i hi,
    boot := b.boot, agrees := b.agrees, queueMap := b.queueMap, heads := b.heads,
    emptyRow := fun i hi hN => ⟨(b.emptyRow i hi hN).1, by rw [hSame i]; exact (b.emptyRow i hi hN).2⟩,
    fifo := fun i sock hi hR =>
      let r := b.fifo i sock hi hR
      ⟨by rw [hSame i]; exact r.handle, r.rx, r.tx⟩,
    tailsReady := b.tailsReady, tagPresent := b.tagPresent, emptyReady := b.emptyReady }

/-- Clearing `too_big` preserves `RetainedUdpNormalBody`. -/
theorem RetainedUdpNormalBody.clear_too_big {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    RetainedUdpNormalBody mem c { s with too_big := none } q ups n tagged := by
  cases b; constructor <;> assumption

/-- Updating `(size4_max, size6_max)` in both `c` and `s` preserves `RetainedUdpNormalBody`. -/
theorem RetainedUdpNormalBody.with_sizes {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n z4 z6 : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    RetainedUdpNormalBody mem { c with z4 := z4, z6 := z6 }
      { s with size4_max := z4, size6_max := z6 } q ups n tagged := by
  let c' : Cfg := { c with z4 := z4, z6 := z6 }
  have hOk' : CfgOk c' :=
    ⟨b.config.cfg_ok.min_receive_buffer, b.config.cfg_ok.s4_not_group, b.config.cfg_ok.s6_not_group,
     b.config.cfg_ok.addrs4, b.config.cfg_ok.addrs6_not_group, b.config.cfg_ok.no_any_ip⟩
  exact
    { config := ⟨b.config.source4, b.config.source6, rfl, rfl, b.config.addresses, b.config.send_error, hOk'⟩
      bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral, count := b.count, slots := b.slots,
      ports := b.ports, nodup := b.nodup, apart := b.apart, heldPorts := b.heldPorts,
      errs := b.errs, sentBound := b.sentBound, perm := b.perm, far := b.far,
      boot := ⟨b.boot.mode, fun p => by
        have hp := b.boot.ports p
        exact ⟨fun hIn => let ⟨i, sk, hba, heq⟩ := hp.mp hIn
                 ⟨i, sk, ⟨hba.lt, hba.row, hba.bound, hba.acquiring, hba.boot⟩, heq⟩,
               fun ⟨i, sk, hba, heq⟩ => hp.mpr ⟨i, sk, ⟨hba.lt, hba.row, hba.bound, hba.acquiring, hba.boot⟩, heq⟩⟩,
        b.boot.acquiring⟩,
      agrees := b.agrees, queueMap := b.queueMap, heads := b.heads, emptyRow := b.emptyRow,
      fifo := fun i sock hi hR =>
        let r := b.fifo i sock hi hR
        ⟨r.handle,
         by obtain ⟨esR, metR, payR, hrq⟩ := r.rx
            exact ⟨esR, metR, payR, ⟨hrq.view, hrq.cap, hrq.datagrams, hrq.unbound, hrq.held⟩⟩,
         by obtain ⟨esT, metT, payT, htx⟩ := r.tx
            exact ⟨esT, metT, payT, ⟨htx.view, htx.cap, htx.sends.imp fun _ _ hs => hs.with_sizes⟩⟩⟩,
      tailsReady := b.tailsReady, tagPresent := b.tagPresent, emptyReady := b.emptyReady }

/-- No row has a `.Failed` IPv6 resolution head when `reportsStillOwed` is empty. -/
theorem RetainedUdpNormalBody.no_debt {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (hNoFail : ∀ i sock, i.val < n.val → (uRowsBund mem).row s.rows i = ok (some sock) →
      sock.wait_v6 = .Failed → sock.tx.len = 0#usize) :
    Udp.Host.reportsStillOwed q.pending = [] := by
  rw [← b.queueMap]
  unfold Udp.Host.reportsStillOwed
  rw [List.filter_eq_nil_iff]
  intro packet hMem
  obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp hMem
  obtain ⟨hLt, sock, hRow⟩ := b.tagPresent e heMem
  have hInRow : e.2 ∈ pendingAtRow e.1 tagged :=
    List.mem_filterMap.mpr ⟨e, heMem, by simp⟩
  cases hRowList : pendingAtRow e.1 tagged with
  | nil => rw [hRowList] at hInRow; cases hInRow
  | cons hd tl =>
    rw [hRowList] at hInRow
    rcases List.mem_cons.mp hInRow with rfl | hTl
    · obtain ⟨es, met, pay, hTx⟩ := (b.fifo e.1 sock hLt hRow).tx
      have hLen : sock.tx.len.val = (e.2 :: tl).length := by
        rw [hTx.view.len, List.Forall₂.length_eq hTx.sends, hRowList]
      have hNe : sock.tx.len ≠ 0#usize := fun h0 => by rw [h0] at hLen; simp at hLen
      obtain ⟨p0, hHead0, hHR⟩ := b.heads e.1 sock hLt hRow hNe
      dsimp only at hHead0; rw [hRowList] at hHead0; obtain rfl := Option.some.inj hHead0
      generalize hres : e.2.resolution = r at hHR ⊢
      cases hw : sock.wait_v6 with
      | None => rw [hw] at hHR; cases hHR; simp [Udp.Host.SendResolution.isFailed]
      | Resolving _ => rw [hw] at hHR; cases hHR; simp [Udp.Host.SendResolution.isFailed]
      | Failed => exact absurd (hNoFail e.1 sock hLt hRow hw) hNe
    · have hReady : e.2.resolution = .ready :=
        b.tailsReady e.1 e.2 (by rw [hRowList]; exact hTl)
      simp [hReady, Udp.Host.SendResolution.isFailed]

/-- Core positional FIFO head pop on `RetainedUdpNormalBody`: replays actual
`Udp.refuse mem s i = ok uRef`, extracts exact `(earlier, packet, later, m, pay)`
with `RetainedSendOf`, updates `RetainedUdpNormalBody` on `uRef`, and preserves
`RetainedTableAccepted` via `RetainedTableAccepted.after_refuse`. -/
theorem RetainedUdpNormalBody.pop_at_row {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s uRef : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n i : Usize} {sock : Socket U P} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk (uRowsBund mem))
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (inside : i.val < n.val) (hrow : (uRowsBund mem).row s.rows i = ok (some sock))
    (hne : sock.tx.len ≠ 0#usize) (href : Udp.refuse mem s i = ok uRef)
    (se' : Option Nr) (sea' : Usize) (sent' : Nat) (errs' : List StackBoundary.SendRefusal)
    (herrs' : errs' = match se' with | none => [] | some f => [ipSendRefusalOf f])
    (hbound' : errs'.length ≤ sent') (hsea' : se' = none ∨ sea' ≠ UNFIT) :
    ∃ earlier packet later m, ∃ pay : Slice U8,
      tagged = earlier ++ (i, packet) :: later ∧
      pendingAtRow i earlier = [] ∧
      HeadResolution sock.wait_v6 packet.resolution ∧
      Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) ∧
      RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val m packet ∧
      m.offset.val + m.len.val ≤ pay.length ∧
      let tagged' := earlier ++ later
      let q' : Udp.Host.RunWithResolution :=
        { udp := { q.udp with
            host := { q.udp.host with sent := sent' }
            sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
            errors := errs' }
          pending := tagged'.map Prod.snd }
      RetainedUdpNormalBody mem c { uRef with send_error := se', send_error_at := sea' } q' ups n tagged' ∧
      RetainedTableAccepted mem c q' n uRef tagged' := by
  obtain ⟨es, met, pay, hTx⟩ := (b.fifo i sock inside hrow).tx
  cases es with
  | nil =>
    have h0 : sock.tx.len = 0#usize := UScalar.eq_of_val_eq (by simpa using hTx.view.len)
    exact (hne h0).elim
  | cons m rest =>
    cases hPend : pendingAtRow i tagged with
    | nil => rw [hPend] at hTx; cases hTx.sends
    | cons packet tl =>
      obtain ⟨p0, hHead0, hHR⟩ := b.heads i sock inside hrow hne
      dsimp only at hHead0; rw [hPend] at hHead0; obtain rfl := Option.some.inj hHead0
      obtain ⟨earlier, later, hSplit, hNoEarlier, _⟩ := pendingAtRow_head_position (by rw [hPend]; rfl)
      have hFront : Queue.front mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx = ok (some m) :=
        front_view _ _ _ _ hTx.view
      rw [hPend] at hTx
      cases hTx.sends with
      | cons hSendM hSendRest =>
        have hBounds : m.offset.val + m.len.val ≤ pay.length :=
          UdpRing.layout_bounds hTx.view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
        have hAccRef : RetainedTableAccepted mem c
            { udp := { q.udp with
                host := { q.udp.host with sent := sent' }
                sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.taken
                errors := errs' }
              pending := (earlier ++ later).map Prod.snd } n uRef (earlier ++ later) :=
          b.toTableAccepted.after_refuse rows hSplit hNoEarlier rfl rfl href
        unfold Udp.refuse at href
        obtain ⟨⟨o, back⟩, hrm, href⟩ := Library.bind_ok_inv href
        obtain ⟨_, _, hread, hmut⟩ := rows.law.agree s.rows i
        cases (Library.ok_pair_inj (hmut.symm.trans hrm)).1
        rw [hrow] at hread; obtain rfl := (Library.ok_inj hread).symm
        obtain ⟨qPop, hPop, href⟩ := Library.bind_ok_inv href
        cases Library.ok_inj href
        obtain ⟨qPopV, hPopV, hViewRest⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTx.view
        obtain rfl := Library.ok_inj (hPop.symm.trans hPopV)
        let newSock : Socket U P := { sock with tx := qPop, wait_v6 := .None }
        have hwrit := rows.law.write s.rows i sock back hrm newSock
        have hDrop := fun j => pendingAtRow_drop_head (j := j) hSplit hNoEarlier
        let tagged' := earlier ++ later
        let q' : Udp.Host.RunWithResolution :=
          { udp := { q.udp with
              host := { q.udp.host with sent := sent' }
              sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
              errors := errs' }
            pending := tagged'.map Prod.snd }
        have hInside' : ∀ e ∈ tagged', e.1.val < n.val := fun e he => by
          have hIn : e ∈ tagged := by
            rw [hSplit]; rcases List.mem_append.mp he with hL | hR
            · exact List.mem_append_left _ hL
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
          exact (b.tagPresent e hIn).1
        refine ⟨earlier, packet, later, m, pay, hSplit, hNoEarlier, hHR, hFront, hSendM, hBounds, ?_, hAccRef⟩
        refine
          { config := ⟨b.config.source4, b.config.source6, b.config.size4_max, b.config.size6_max,
              b.config.addresses, hsea', b.config.cfg_ok⟩
            bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral
            count := hwrit.count.trans b.count
            slots := (udpSlotCount_row_mut (uRowsBund mem) rows b.count hrow hrm).trans b.slots
            ports := fun p => by
              rw [b.ports p]
              constructor
              · rintro ⟨j, sk, hba, rfl⟩
                by_cases hEq : j = i
                · subst hEq; have hbr := hba.row; rw [hrow] at hbr
                  obtain rfl := Option.some.inj (Library.ok_inj hbr)
                  exact ⟨j, newSock, ⟨hba.lt, by change (uRowsBund mem).row (back (some newSock)) j = _; rw [hwrit.rows j, ite_eq_left rfl], hba.bound⟩, rfl⟩
                · exact ⟨j, sk, ⟨hba.lt, by change (uRowsBund mem).row (back (some newSock)) j = _; rw [hwrit.rows j, ite_eq_right hEq]; exact hba.row, hba.bound⟩, rfl⟩
              · rintro ⟨j, sk, hba, rfl⟩
                have hbr : (uRowsBund mem).row (back (some newSock)) j = ok (some sk) := hba.row
                rw [hwrit.rows j] at hbr
                by_cases hEq : j = i
                · subst hEq; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hbr; subst sk
                  exact ⟨j, sock, ⟨hba.lt, hrow, hba.bound⟩, rfl⟩
                · rw [ite_eq_right hEq] at hbr; exact ⟨j, sk, ⟨hba.lt, hbr, hba.bound⟩, rfl⟩
            nodup := b.nodup
            apart := fun j k sj sk hj hk hRj hRk hPj hPk hNe => by
              change (uRowsBund mem).row (back (some newSock)) j = ok (some sj) at hRj
              change (uRowsBund mem).row (back (some newSock)) k = ok (some sk) at hRk
              rw [hwrit.rows j] at hRj; rw [hwrit.rows k] at hRk
              by_cases hji : j = i <;> by_cases hki : k = i
              · exact (hNe (hji.trans hki.symm)).elim
              · subst hji; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hRj; subst sj
                rw [ite_eq_right hki] at hRk; exact b.apart j k sock sk hj hk hrow hRk hPj hPk hNe
              · subst hki; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hRk; subst sk
                rw [ite_eq_right hji] at hRj; exact b.apart j k sj sock hj hk hRj hrow hPj hPk hNe
              · rw [ite_eq_right hji] at hRj; rw [ite_eq_right hki] at hRk
                exact b.apart j k sj sk hj hk hRj hRk hPj hPk hNe
            heldPorts := b.heldPorts, errs := herrs', sentBound := hbound'
            perm := flatMap_filterMap_perm_map hInside', far := b.far
            boot := by
              have hB := b.boot
              refine ⟨hB.mode, fun p => ⟨fun hIn => ?_, fun ⟨j, sk, hba, hp⟩ => ?_⟩, fun j sk hj hR hAcq => ?_⟩
              · obtain ⟨j, sk, hba, rfl⟩ := (hB.ports p).mp hIn
                by_cases hEq : j = i
                · subst hEq; have hbr := hba.row; rw [hrow] at hbr
                  obtain rfl := Option.some.inj (Library.ok_inj hbr)
                  exact ⟨j, newSock, ⟨hba.lt, by change (uRowsBund mem).row (back (some newSock)) j = _; rw [hwrit.rows j, ite_eq_left rfl], hba.bound, hba.acquiring, hba.boot⟩, rfl⟩
                · exact ⟨j, sk, ⟨hba.lt, by change (uRowsBund mem).row (back (some newSock)) j = _; rw [hwrit.rows j, ite_eq_right hEq]; exact hba.row,
                    hba.bound, hba.acquiring, hba.boot⟩, rfl⟩
              · subst hp
                have hbr : (uRowsBund mem).row (back (some newSock)) j = ok (some sk) := hba.row
                rw [hwrit.rows j] at hbr
                by_cases hEq : j = i
                · subst hEq; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hbr; subst sk
                  exact (hB.ports (portOfSock newSock)).mpr ⟨j, sock, ⟨hba.lt, hrow, hba.bound, hba.acquiring, hba.boot⟩, rfl⟩
                · rw [ite_eq_right hEq] at hbr; exact (hB.ports (portOfSock sk)).mpr ⟨j, sk, ⟨hba.lt, hbr, hba.bound, hba.acquiring, hba.boot⟩, rfl⟩
              · change (uRowsBund mem).row (back (some newSock)) j = ok (some sk) at hR
                rw [hwrit.rows j] at hR
                by_cases hEq : j = i
                · subst hEq; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
                  have hb := hB.acquiring j sock hj hrow hAcq; exact ⟨hb.port_ne, hb.address, hb.remote⟩
                · rw [ite_eq_right hEq] at hR; exact hB.acquiring j sk hj hR hAcq
            agrees := rfl, queueMap := rfl
            heads := fun j sk hj hR hLen => by
              change (uRowsBund mem).row (back (some newSock)) j = ok (some sk) at hR
              rw [hwrit.rows j] at hR
              by_cases hEq : j = i
              · subst hEq; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
                change ∃ entry, (pendingAtRow j tagged').head? = some entry ∧ HeadResolution newSock.wait_v6 entry.resolution
                rw [hDrop j, ite_eq_left rfl, hPend]
                cases hTl : tl with
                | nil =>
                  have h0 : qPop.len = 0#usize := UScalar.eq_of_val_eq (by
                    rw [hViewRest.len, List.Forall₂.length_eq hSendRest, hTl]; rfl)
                  exact (hLen h0).elim
                | cons pNext _ =>
                  have hReady : pNext.resolution = .ready :=
                    b.tailsReady j pNext (by rw [hPend, hTl]; simp)
                  exact ⟨pNext, rfl, by rw [hReady]; constructor⟩
              · rw [ite_eq_right hEq] at hR
                change ∃ entry, (pendingAtRow j tagged').head? = some entry ∧ HeadResolution sk.wait_v6 entry.resolution
                rw [hDrop j, ite_eq_right hEq]
                exact b.heads j sk hj hR hLen
            emptyRow := fun j hj hN => by
              change (uRowsBund mem).row (back (some newSock)) j = ok none at hN
              rw [hwrit.rows j] at hN
              by_cases hEq : j = i
              · subst hEq; simp only [↓reduceIte, ok.injEq] at hN; cases hN
              · rw [ite_eq_right hEq] at hN; rw [hDrop j, ite_eq_right hEq]; exact b.emptyRow j hj hN
            fifo := fun j sk hj hR => by
              change (uRowsBund mem).row (back (some newSock)) j = ok (some sk) at hR
              rw [hwrit.rows j] at hR
              by_cases hEq : j = i
              · subst hEq; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
                rw [hDrop j, ite_eq_left rfl, hPend]
                have r0 := b.fifo j sock hj hrow
                obtain ⟨esR, metR, payR, hrq⟩ := r0.rx
                exact ⟨r0.handle, ⟨esR, metR, payR, ⟨hrq.view, hrq.cap, hrq.datagrams, hrq.unbound, hrq.held⟩⟩,
                  ⟨rest, met, pay, ⟨hViewRest, hTx.cap, hSendRest⟩⟩⟩
              · rw [ite_eq_right hEq] at hR; rw [hDrop j, ite_eq_right hEq]
                have r0 := b.fifo j sk hj hR
                exact ⟨r0.handle, r0.rx, r0.tx⟩
            tailsReady := fun j p hp => by
              rw [hDrop j] at hp
              by_cases hEq : j = i
              · rw [ite_eq_left hEq] at hp
                exact b.tailsReady j p (List.mem_of_mem_drop hp)
              · rw [ite_eq_right hEq] at hp; exact b.tailsReady j p hp
            tagPresent := fun e he => by
              have hIn : e ∈ tagged := by
                rw [hSplit]; rcases List.mem_append.mp he with hL | hR
                · exact List.mem_append_left _ hL
                · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR)
              obtain ⟨hLt, sk, hR⟩ := b.tagPresent e hIn
              refine ⟨hLt, ?_⟩
              change ∃ sock', (uRowsBund mem).row (back (some newSock)) e.1 = ok (some sock')
              by_cases hEq : e.1 = i
              · exact ⟨newSock, by rw [hwrit.rows e.1, ite_eq_left hEq]⟩
              · exact ⟨sk, by rw [hwrit.rows e.1, ite_eq_right hEq]; exact hR⟩
            emptyReady := fun j sk hj hR h0 => by
              change (uRowsBund mem).row (back (some newSock)) j = ok (some sk) at hR
              rw [hwrit.rows j] at hR
              by_cases hEq : j = i
              · subst hEq; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk; rfl
              · rw [ite_eq_right hEq] at hR; exact b.emptyReady j sk hj hR h0 }

/-- Internal two-mode size tracking on `RetainedUdpNormalBody`: either normal
(not staged `UNFIT`) or holding an already-popped `StagedUnfit` occurrence. -/
inductive RetainedUdpSizeMode (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  | normal
      (notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT)
      (body : RetainedUdpNormalBody mem c s q ups n tagged)
  | unfit (st : StagedUnfit c q tagged)
      (err : s.send_error = some st.refusal)
      (atUnfit : s.send_error_at = UNFIT)
      (noIpErr : q.udp.errors = [])
      (agrees : q.agrees)
      (queueMap : tagged.map Prod.snd = q.pending)
      (body : RetainedUdpNormalBody mem c { s with send_error := none } st.poppedRun ups n (st.pre ++ st.post))

/-- Orthogonal source-sync mode (`.synced` / `.pendingCheck`) paired with
`RetainedUdpSizeMode`. -/
inductive RetainedUdpSyncMode (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (s : UdpState) (q : RunWithConfig)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  | synced (sizeMode : RetainedUdpSizeMode mem (cfgWithLive c₀ q.live) s q.res ups n tagged)
  | pendingCheck (p : PendingSourceCheck mem c₀ s q)
      (sizeMode : RetainedUdpSizeMode mem (cfgWithLive c₀ q.live)
        { s with source4 := p.old4, source6 := p.old6, addresses := p.oldAddrs } q.res ups n tagged)

/-- General internal sync relation over `retainedUdpForm` covering both
`.synced`/`.pendingCheck` and `.normal`/`.unfit` modes. -/
structure RetainedUdpSyncRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  mode : RetainedUdpSyncMode mem c₀ s q (ups (projectUdpHistory h)) n tagged

/-- Steady-state live retained UDP bundle witness (`.synced` + `.normal` +
`ReportSlotSound`), snapshot-free and closed under arbitrary slow syncs, calls,
arrivals, and egress. -/
structure RetainedUdpBundleState (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  notUnfit : s.send_error = none ∨ s.send_error_at ≠ UNFIT
  body : RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged
  slotSound : q.res.ReportSlotSound

/-- Existential steady-state retained UDP bundle relation for `UdpBundlePack`
and `StagedUdpSyncBatchStepWhenSocket`. -/
def RetainedUdpBundleRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem) : Prop :=
  ∃ q tagged, RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged

theorem RetainedUdpBundleState.toSyncRel {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged) :
    RetainedUdpSyncRel mem c₀ facts₀ n s l h q tagged :=
  ⟨st.run, st.kept, .synced (.normal st.notUnfit st.body)⟩

theorem RetainedUdpBundleRel.kept {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    Kept (retainedUdpForm facts₀ c₀) udpPullReading l h :=
  let ⟨_, _, st⟩ := rel; st.kept

theorem RetainedUdpBundleRel.clear_too_big {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    RetainedUdpBundleRel mem c₀ facts₀ n { s with too_big := none } l h :=
  let ⟨q, tagged, st⟩ := rel
  ⟨q, tagged, ⟨st.run, st.kept, st.notUnfit, st.body.clear_too_big, st.slotSound⟩⟩

theorem RetainedUdpBundleRel.count_eq {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    (uRowsBund mem).count s.rows = ok n :=
  let ⟨_, _, st⟩ := rel; st.body.count

/-- Cold wildcard placeholder separation: no entry in any populated row of a
`RetainedUdpBundleRel` state is a pre-synchronization `.Unchecked` zero-address
`WildcardPlaceholderEntry`. -/
theorem RetainedUdpBundleRel.wildcard_placeholder_disjoint {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h)
    {j : Usize} {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (hj : j.val < n.val) (hRow : (uRowsBund mem).row s.rows j = ok (some sock))
    (hV : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay)
    {m : Meta} (hm : m ∈ es) :
    ¬ WildcardPlaceholderEntry m := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨es2, met2, pay2, hV2, hLen, hEnt⟩ := st.body.toTableAccepted j sock hj hRow
  obtain ⟨rfl, -, -⟩ := view_det hV hV2
  obtain ⟨k, hk1, rfl⟩ := List.getElem_of_mem hm
  exact fun hw => wildcard_placeholder_not_accepted hw (hEnt k hk1 (hLen ▸ hk1))

/-- Embed any `UdpConfiguredStable` state carrying `RetainedTableAccepted` into
`RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.of_configuredStable {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (hAcc : RetainedTableAccepted mem (cfgWithLive c₀ q.live) q.res n s tagged) :
    RetainedUdpBundleState mem c₀ facts₀ n s (l.map RetainedUdpEvent.configured) h q tagged := by
  obtain ⟨hRunR, hKeptR⟩ := udpConfiguredForm_lift_retained st.run st.kept
  have hSim := st.body.sim
  have hPerm : ((List.range n.val).flatMap (fun i =>
      tagged.filterMap fun e => if e.1.val = i then some e.2.taken else none)).Perm
        q.res.udp.sending := by
    rw [← st.body.agrees, ← st.body.queueMap]
    exact flatMap_filterMap_perm_map (fun e he => (st.body.tagPresent e he).1)
  refine ⟨hRunR, hKeptR, st.notUnfit, ?_, st.slotSound⟩
  refine
    { config := hSim.config, bootstrapMode := hSim.bootstrapMode, ephemeral := hSim.ephemeral,
      count := hSim.count, slots := hSim.slots, ports := hSim.ports, nodup := hSim.nodup,
      apart := hSim.apart, heldPorts := hSim.heldPorts, errs := hSim.errs,
      sentBound := hSim.sentBound, perm := hPerm, far := hSim.far, boot := hSim.boot,
      agrees := st.body.agrees, queueMap := st.body.queueMap, heads := st.body.heads,
      emptyRow := fun i hi hN => by
        have hEmp : pendingAtRow i tagged = [] := by
          by_contra hNe
          cases hP : pendingAtRow i tagged with
          | nil => exact hNe hP
          | cons hd _ =>
            have hMem : hd ∈ pendingAtRow i tagged := by rw [hP]; exact List.mem_cons_self
            obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hMem
            split at heEq
            · rename_i hEi; obtain ⟨_, sk, hR⟩ := st.body.tagPresent e heMem
              rw [hEi, hN] at hR; cases Library.ok_inj hR
            · cases heEq
        obtain ⟨_, _, hRowsSim, _⟩ := hSim.rows
        exact ⟨hEmp, (hRowsSim i hi hN).2⟩
      fifo := fun i sock hi hR => by
        have r0 := st.body.fifo i sock hi hR
        obtain ⟨es, met, pay, hTx⟩ := r0.tx
        obtain ⟨es2, met2, pay2, hV2, hLen2, hAcc2⟩ := hAcc i sock hi hR
        obtain ⟨rfl, rfl, rfl⟩ := view_det hTx.view hV2
        refine ⟨r0.handle, r0.rx, ⟨es, met, pay, ⟨hTx.view, hTx.cap, ?_⟩⟩⟩
        rw [List.forall₂_iff_get]
        refine ⟨hLen2, fun k hk1 hk2 => ?_⟩
        have hSendK : SendOf (cfgWithLive c₀ q.live) pay.val (es[k]'hk1) ((pendingAtRow i tagged)[k]'hk2).taken := by
          have := (List.forall₂_iff_get.mp hTx.sends).2 k hk1 (by simpa [List.length_map] using hk2)
          simpa using this
        exact RetainedSendOf.of_sendOf hSim.config.cfg_ok hSendK (hAcc2 k hk1 hk2)
      tailsReady := st.body.tailsReady, tagPresent := st.body.tagPresent, emptyReady := st.body.emptyReady }

/-- Constructor witness from actual `Udp.new`: establishes
`RetainedUdpBundleRel mem c₀ facts₀ n s₀ [] []` directly from `Udp.new`,
matching `udpConfiguredStableRel_of_new`. -/
theorem retainedUdpBundleRel_of_new
    (mem : memory.Memory UM U P Rows Addr)
    (hRows : RowsLawful (uRowsBund mem))
    (config : memory.Config) (host : memory.HostConfig)
    (arenas : memory.Arenas UM U P Rows Addr) (s₀ : UdpState)
    (start : Udp.new mem config host arenas = ok (some s₀)) :
    let v4 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv4 arenas.addresses) []
    let v6 := Udp.Host.readOr ((fun a => a.val) <$> mem.AddressListInst.ipv6 arenas.addresses) []
    let s4 := Udp.Host.readOr (source4_of mem.AddressListInst host.source4 arenas.addresses) host.source4
    ∃ (c₀ : Cfg) (n : Usize) (facts₀ : Udp.Host.Facts),
      facts₀ = Udp.Host.udpLayerFacts s4 host.source6 v4 v6 host.size4_max host.size6_max
        config.payload_bytes host.ephemeral_key
        (Udp.Host.udpSlotCount (uRowsBund mem) arenas.rows) ephemeral_draw ∧
      LayerFactsOf c₀ facts₀ ∧
      FactsMatchesBase facts₀ c₀ ∧
      c₀.slotCount = Udp.Host.udpSlotCount (uRowsBund mem) arenas.rows ∧
      RetainedUdpBundleRel mem c₀ facts₀ n s₀ [] [] := by
  intro v4 v6 s4
  obtain ⟨c₀, n, facts₀, hF, hLf, hFb, hSlots, ⟨q, tagged, hSt⟩⟩ :=
    udpConfiguredStableRel_of_new mem hRows config host arenas s₀ start
  have hAcc : RetainedTableAccepted mem (cfgWithLive c₀ q.live) q.res n s₀ tagged := by
    intro j sock hj hRow
    obtain ⟨es, met, pay, hTx⟩ := (hSt.body.fifo j sock hj hRow).tx
    have hLen : es.length = (pendingAtRow j tagged).length := by
      simpa [List.length_map] using List.Forall₂.length_eq hTx.sends
    have hNil : pendingAtRow j tagged = [] := by
      have hRun0 := hSt.run
      generalize hLEq : ([] : List UdpConfiguredEvent) = l0 at hRun0
      cases hRun0 with
      | nil hInit =>
        have hTagNil : tagged = [] := List.eq_nil_of_map_eq_nil (by rw [hInit.2] at hSt; exact hSt.body.queueMap)
        simp [pendingAtRow, hTagNil]
      | snoc _ _ => exact absurd hLEq.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    refine ⟨es, met, pay, hTx.view, hLen, fun k _ hkp => by rw [hNil] at hkp; cases hkp⟩
  exact ⟨c₀, n, facts₀, hF, hLf, hFb, hSlots,
    q, tagged, RetainedUdpBundleState.of_configuredStable hSt hAcc⟩

end RetainedLiveBundleState

#print axioms RetainedUdpNormalBody.toTableAccepted
#print axioms RetainedUdpNormalBody.no_debt
#print axioms RetainedUdpNormalBody.pop_at_row
#print axioms RetainedUdpBundleRel.clear_too_big
#print axioms RetainedUdpBundleRel.wildcard_placeholder_disjoint
#print axioms RetainedUdpBundleState.of_configuredStable
#print axioms retainedUdpBundleRel_of_new

end StackGlue.Poll
