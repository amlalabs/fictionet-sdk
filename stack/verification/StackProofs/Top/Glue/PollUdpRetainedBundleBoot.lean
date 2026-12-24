import StackProofs.Top.Glue.PollUdpRetainedBundleCalls
import UdpLayer.Effect.RevokeEnded

/-! `ToUdp.PermitBootstrap` and `Udp.revoke_ended` on `RetainedUdpBundleState`
over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedPermitBootstrap

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev uRowsCl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `RetainedSendOf` is preserved under `revokeMeta port` paired with
`Udp.Host.PendingSend.after host (.permitBootstrap p) (.bootstrap .permitted)`. -/
theorem RetainedSendOf.revoke {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    {host : Udp.Host.State} {p : Udp.Host.ReceivePort} {port : U16}
    (hp : p.port = port.val) (hnot : host.bootstrap.contains p = false)
    (h : RetainedSendOf c ports boots pay m ps) :
    RetainedSendOf c ports boots pay (revokeMeta port m)
      (Udp.Host.PendingSend.after host (Udp.Host.Event.permitBootstrap (Message := Msg) p) (.bootstrap .permitted) ps) := by
  generalize hPsDef : Udp.Host.PendingSend.after host (Udp.Host.Event.permitBootstrap (Message := Msg) p) (.bootstrap .permitted) = Ps
  have hends : ∀ req, Udp.Host.EndsSend (Message := Msg) host (.permitBootstrap p)
      (.bootstrap .permitted) req = Udp.Host.FromZero p.port req := by
    intro req; show (!(host.bootstrap.contains p) && Udp.Host.FromZero p.port req) = _; rw [hnot]; rfl
  obtain ⟨o, hEnt, hSp, hTos, hTtl, hDf, hKind⟩ := h.outbound
  have hOrd : ∀ (hNotU : o.check ≠ .Unspecified) (hNz : (toAddress m.local).zero = false),
      revokeMeta port m = m ∧ Ps ps = ps := by
    intro hNotU hNz
    have hkeep : revokeMeta port m = m := by
      unfold revokeMeta; rw [hEnt]; generalize o.check = sc at hNotU ⊢; cases sc <;> simp_all
    have hfz : Udp.Host.FromZero p.port ps.request = false := by
      unfold Udp.Host.FromZero
      cases hreq : ps.request.source with
      | none => simp
      | some a =>
        obtain ⟨fAcc, out0, _, hAl0, _⟩ := h.accepted.accepted
        obtain ⟨s, _, _, _, _, _, _, _, _, hSrc0, hRep0, _, _, _, _⟩ := hAl0
        obtain rfl : toAddress m.local = s := hRep0 _ rfl
        simp only [Udp.Host.sendSource, hreq, Option.some.injEq] at hSrc0
        subst hSrc0; simp [hNz]
    have hPsId : Ps ps = ps := by
      rw [← hPsDef]; unfold Udp.Host.PendingSend.after; simp [hends, hfz]
    exact ⟨hkeep, hPsId⟩
  rcases hKind with hbs | hrv | ⟨hH, hcs, hNz, hMem⟩ | ⟨hW, hNz, hAbs, hChkU⟩
  · by_cases hsp : o.srcPort = port
    · have hrev : revokeMeta port m = { m with entry := .Outbound o.srcPort .Revoked o.tos o.ttl o.df } := by
        unfold revokeMeta; rw [hEnt, hbs.unspecified]; simp [hsp]
      have hfz : Udp.Host.FromZero p.port ps.request = true := by
        unfold Udp.Host.FromZero; rw [hsp] at hSp
        simp [hbs.asked, hbs.v4, hbs.zero, ← hSp, hp]
      have hPsEq : Ps ps = { ps with ended := true } := by
        rw [← hPsDef]; unfold Udp.Host.PendingSend.after; simp [hends, hfz]
      obtain ⟨fAcc, out0, hw0, hAl0, hWire0⟩ := h.accepted.accepted
      have hw' : AcceptedSendWitness fAcc (Ps ps).taken (toAddress (revokeMeta port m).local) := by
        rw [hrev, hPsEq]
        refine ⟨hw0.reported, hw0.accepted, hw0.noOptions, Or.inl ?_⟩
        rcases hw0.originSpec with hB | ⟨hNz0, _, _⟩
        · exact hB
        · rw [hbs.zero] at hNz0; cases hNz0
      have hAcc' : RetainedAcceptedEntry c ports boots (revokeMeta port m) (Ps ps) :=
        ⟨by rw [hrev, hPsEq]; exact h.accepted.reported,
         ⟨fAcc, out0, hw', by rw [hrev, hPsEq]; exact hAl0, by rw [hPsEq]; exact hWire0⟩,
         Or.inl ⟨o, Or.inr (by rw [hrev]), by rw [hrev, hPsEq]; exact hbs.asked, by rw [hrev]; exact hbs.v4,
           by rw [hrev]; exact hbs.zero⟩⟩
      rw [hrev, hPsEq]
      exact ⟨⟨{ o with check := .Revoked }, rfl, hSp, hTos, hTtl, hDf,
          Or.inr (Or.inl ⟨rfl, ⟨rfl, hbs.acquiring, hbs.v4, hbs.zero, hbs.boot_send, hbs.asked⟩⟩)⟩,
        h.destination, h.dst_port, h.data, h.no_options, h.reported, h.fits, rfl, h.sameFamily, by rw [← hrev, ← hPsEq]; exact hAcc'⟩
    · have hkeep : revokeMeta port m = m := by unfold revokeMeta; rw [hEnt, hbs.unspecified]; simp [hsp]
      have hfz : Udp.Host.FromZero p.port ps.request = false := by
        unfold Udp.Host.FromZero
        have hne : ps.request.srcPort ≠ p.port := by rw [← hSp, hp]; exact fun e => hsp (UScalar.eq_of_val_eq e)
        simp [hne]
      have hPsId : Ps ps = ps := by rw [← hPsDef]; unfold Udp.Host.PendingSend.after; simp [hends, hfz]
      rw [hkeep, hPsId]; exact h
  · have hkeep : revokeMeta port m = m := by unfold revokeMeta; rw [hEnt, hrv.revoked]
    have hEndT : ps.ended = true := by
      have := h.ended; unfold revokedEntry at this; rw [hEnt, hrv.revoked] at this; exact this
    have hPsId : Ps ps = ps := by
      rw [← hPsDef]; unfold Udp.Host.PendingSend.after
      cases ps; dsimp only [Udp.Host.PendingSend.taken] at hEndT; subst hEndT; simp
    rw [hkeep, hPsId]; exact h
  · obtain ⟨hkeep, hPsId⟩ := hOrd (by rw [hH]; intro hc; cases hc) hNz
    rw [hkeep, hPsId]; exact h
  · obtain ⟨hkeep, hPsId⟩ := hOrd (by rw [hW]; intro hc; cases hc) hNz
    rw [hkeep, hPsId]; exact h

/-- Revoking keeps every row's socket but for its send queue. -/
private theorem sameNonTx_of_revoke {mem : memory.Memory UM U P Rows Addr} {n : Usize} {port : U16}
    {t t' : Rows} (hc : (uRowsCl mem).count t = ok n)
    (hout : UdpEffect.RevokeRowsOut mem port n 0#usize t t') :
    SameNonTxRows mem n t' t :=
  ⟨hout.count.trans hc, hc,
   fun i hi => by
     cases hout.revoked i (Nat.zero_le _) hi with
     | empty before after => rw [before, after]
     | socket before _ after => rw [before, after]; simp,
   fun i sa sb hi ha hb => by
     cases hout.revoked i (Nat.zero_le _) hi with
     | empty _ after => rw [after] at ha; cases Library.ok_inj ha
     | socket before _ after =>
       rw [after] at ha; rw [before] at hb
       obtain rfl := Option.some.inj (Library.ok_inj ha)
       obtain rfl := Option.some.inj (Library.ok_inj hb)
       exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem sameNonTx_trans {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsCl mem))
    {n : Usize} {r1 r2 r3 : Rows}
    (h1 : SameNonTxRows mem n r1 r2) (h2 : SameNonTxRows mem n r2 r3) : SameNonTxRows mem n r1 r3 :=
  ⟨h1.count1, h2.count2, fun i hi => (h1.none_iff i hi).trans (h2.none_iff i hi),
   fun i sa sc hi ha hc => by
     obtain ⟨sb, hb, e12⟩ := h1.row_some_of_left rows hi ha
     exact e12.trans (h2.some_eq i sb sc hi hb hc)⟩

/-- Writing one place of two rows that agree but for their send queues, with
sockets that agree but for their send queues, keeps the agreement. -/
private theorem sameNonTx_write_pair {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsCl mem))
    {n hd : Usize} {t1 t2 : Rows} {a b a' b' : Socket U P}
    {back1 back2 : Option (Socket U P) → Rows}
    (hBase : SameNonTxRows mem n t1 t2)
    (m1 : (uRowsCl mem).row_mut t1 hd = ok (some a, back1))
    (m2 : (uRowsCl mem).row_mut t2 hd = ok (some b, back2))
    (hab : NonTxEq a' b') : SameNonTxRows mem n (back1 (some a')) (back2 (some b')) := by
  have hw1 := rows.law.write t1 hd a back1 m1 a'
  have hw2 := rows.law.write t2 hd b back2 m2 b'
  exact ⟨hw1.count.trans hBase.count1, hw2.count.trans hBase.count2,
    fun j hj => by
      rw [hw1.rows j, hw2.rows j]
      by_cases he : j = hd
      · subst he; simp
      · rw [ite_eq_right he, ite_eq_right he]; exact hBase.none_iff j hj,
    fun j sa sb hj ha hb => by
      rw [hw1.rows j] at ha; rw [hw2.rows j] at hb
      by_cases he : j = hd
      · subst he; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at ha hb
        subst sa; subst sb; exact hab
      · rw [ite_eq_right he] at ha hb; exact hBase.some_eq j sa sb hj ha hb⟩

/-- Revoke all unspecified bootstrap sends on `port` across `s.rows`, preserving
`RetainedUdpNormalBody` under `PendingSend.after ... (.permitBootstrap p) (.bootstrap .permitted)`. -/
private theorem revoke_ended_retained {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsCl mem)) {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    {p : Udp.Host.ReceivePort} {port : U16}
    (hp : p.port = port.val) (hnot : q.udp.host.bootstrap.contains p = false) :
    let Ps := Udp.Host.PendingSend.after q.udp.host (Udp.Host.Event.permitBootstrap (Message := Msg) p) (.bootstrap .permitted)
    ∃ t', Udp.revoke_ended mem s port = ok { s with rows := t' } ∧
      SameNonTxRows mem n t' s.rows ∧
      RetainedUdpNormalBody mem c { s with rows := t' }
        { udp := { q.udp with sending := (tagged.map (fun e => (e.1, Ps e.2))).map (fun e => e.2.taken) }
          pending := q.pending.map Ps } ups n (tagged.map fun e => (e.1, Ps e.2)) := by
  intro Ps
  let tagged' := tagged.map fun e => (e.1, Ps e.2)
  have hPendAt : ∀ i, pendingAtRow i tagged' = (pendingAtRow i tagged).map Ps := fun i => pendingAtRow_map i Ps tagged
  have hCan : ∀ j (sk : Socket U P), j.val < n.val → (uRowsCl mem).row s.rows j = ok (some sk) →
      ∃ q', Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst sk.tx port = ok q' := fun j sk hj hR => by
    obtain ⟨es, met, pay, hTx⟩ := (b.fifo j sk hj hR).tx
    obtain ⟨q', _, hRev⟩ := revoke_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hTx.view port
    exact ⟨q', hRev.call⟩
  obtain ⟨t', hRevOk, hout⟩ := UdpEffect.revoke_ended_spec mem rows.law rows.none_back s port n b.count hCan
  -- Each row of `t'` below `n` is the original socket with its send queue revoked.
  have hRowOf : ∀ i (sock : Socket U P), i.val < n.val → (uRowsCl mem).row t' i = ok (some sock) →
      ∃ s0 q', (uRowsCl mem).row s.rows i = ok (some s0) ∧
        Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0.tx port = ok q' ∧
        sock = { s0 with tx := q' } := fun i sock hi hR => by
    cases hout.revoked i (Nat.zero_le _) hi with
    | empty _ after => rw [after] at hR; cases Library.ok_inj hR
    | socket before call after =>
      rw [after] at hR
      exact ⟨_, _, before, call, (Option.some.inj (Library.ok_inj hR)).symm⟩
  have hSm' : SameNonTxRows mem n t' s.rows := sameNonTx_of_revoke b.count hout
  have hTx' : ∀ i (sock : Socket U P), i.val < n.val → (uRowsCl mem).row t' i = ok (some sock) →
      ∃ es met pay, RetainedTxQueue mem c q.udp.host.ports q.udp.host.bootstrap sock.tx (pendingAtRow i tagged') es met pay :=
    fun i sock hi hR => by
      obtain ⟨s0, q', h0, hCall, rfl⟩ := hRowOf i sock hi hR
      obtain ⟨es, met, pay, hTx⟩ := (b.fifo i s0 hi h0).tx
      obtain ⟨q'', met', hRev⟩ := revoke_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hTx.view port
      obtain rfl : q' = q'' := Library.ok_inj (hCall.symm.trans hRev.call)
      refine ⟨es.map (revokeMeta port), met', pay, ⟨hRev.view, hTx.cap, ?_⟩⟩
      rw [hPendAt i, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hTx.sends.imp fun _ _ hs => hs.revoke hp hnot
  have hLen' : ∀ i (sock : Socket U P), i.val < n.val → (uRowsCl mem).row t' i = ok (some sock) →
      ∃ sOrig, (uRowsCl mem).row s.rows i = ok (some sOrig) ∧ sock.tx.len = sOrig.tx.len :=
    fun i sock hi hR => by
      obtain ⟨s0, q', h0, hCall, rfl⟩ := hRowOf i sock hi hR
      obtain ⟨es, met, pay, hTx⟩ := (b.fifo i s0 hi h0).tx
      obtain ⟨q'', met', hRev⟩ := revoke_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hTx.view port
      obtain rfl : q' = q'' := Library.ok_inj (hCall.symm.trans hRev.call)
      exact ⟨s0, h0, UScalar.eq_of_val_eq (by rw [hRev.view.len, hTx.view.len, List.length_map])⟩
  have hSlots' : Udp.Host.udpSlotCount (uRowsCl mem) t' = c.slotCount := by
    have hEq := udpSlotCount_replace (uRowsCl mem) b.count hSm'.count1 fun i hi => by
      obtain ⟨o1, _, acc1⟩ := rows.law.agree s.rows i
      obtain ⟨o2, _, acc2⟩ := rows.law.agree t' i
      rw [acc1.row, acc2.row]; cases o1 <;> cases o2
      · rfl
      · have := (hSm'.none_iff i hi).mpr acc1.row; rw [acc2.row] at this; cases Library.ok_inj this
      · have := (hSm'.none_iff i hi).mp acc2.row; rw [acc1.row] at this; cases Library.ok_inj this
      · exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    exact hEq.trans b.slots
  refine ⟨t', hRevOk, hSm',
    { config := b.config, bootstrapMode := b.bootstrapMode, ephemeral := b.ephemeral,
      count := hSm'.count1, slots := hSlots',
      ports := fun pr => by
        rw [b.ports pr]; constructor
        · rintro ⟨i, s0, hb, rfl⟩
          obtain ⟨s1, h1, heq⟩ := hSm'.row_some_of_right rows hb.lt hb.row
          exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound⟩, heq.portOfSock_eq.symm⟩
        · rintro ⟨i, s1, hb, rfl⟩
          obtain ⟨s0, h0, heq⟩ := hSm'.row_some_of_left rows hb.lt hb.row
          exact ⟨i, s0, ⟨hb.lt, h0, by rw [← heq.port]; exact hb.bound⟩, heq.portOfSock_eq⟩
      nodup := b.nodup,
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
        obtain ⟨si0, h0i, heqi⟩ := hSm'.row_some_of_left rows hi hRi
        obtain ⟨sj0, h0j, heqj⟩ := hSm'.row_some_of_left rows hj hRj
        rw [heqi.portOfSock_eq, heqj.portOfSock_eq]
        exact b.apart i j si0 sj0 hi hj h0i h0j (by rw [← heqi.port]; exact hPi) (by rw [← heqj.port]; exact hPj) hNe
      heldPorts := b.heldPorts, errs := b.errs, sentBound := b.sentBound,
      perm := by
        have hInside : ∀ e ∈ tagged', e.1.val < n.val := fun e he => by
          obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he; exact (b.tagPresent e0 he0).1
        have hP := flatMap_filterMap_perm_map hInside
        simpa only [tagged', List.filterMap_map, List.map_map, Function.comp_def] using hP
      far := b.far,
      boot := ⟨b.boot.mode, fun pr => by
          rw [b.boot.ports pr]; constructor
          · rintro ⟨i, s0, hb, rfl⟩
            obtain ⟨s1, h1, heq⟩ := hSm'.row_some_of_right rows hb.lt hb.row
            exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound, by rw [heq.bootstrap]; exact hb.acquiring, hb.boot⟩, heq.portOfSock_eq.symm⟩
          · rintro ⟨i, s1, hb, rfl⟩
            obtain ⟨s0, h0, heq⟩ := hSm'.row_some_of_left rows hb.lt hb.row
            exact ⟨i, s0, ⟨hb.lt, h0, by rw [← heq.port]; exact hb.bound, by rw [← heq.bootstrap]; exact hb.acquiring, hb.boot⟩, heq.portOfSock_eq⟩,
        fun i sk hi hR hAcq => by
          obtain ⟨s0, h0, heq⟩ := hSm'.row_some_of_left rows hi hR
          have hb := b.boot.acquiring i s0 hi h0 (by rw [← heq.bootstrap]; exact hAcq)
          exact ⟨by rw [heq.port]; exact hb.port_ne, by rw [heq.address]; exact hb.address, by rw [heq.remote]; exact hb.remote⟩⟩,
      agrees := by
        show (q.pending.map Ps).map Udp.Host.PendingSend.taken = _
        rw [← b.queueMap]; simp [List.map_map]
      queueMap := by simp [List.map_map, ← b.queueMap]
      heads := fun i sk hi hR hNe => by
        obtain ⟨s0, h0, hL0⟩ := hLen' i sk hi hR
        have heq := hSm'.some_eq i sk s0 hi hR h0
        obtain ⟨pkt, hHd, hHR⟩ := b.heads i s0 hi h0 (by rw [← hL0]; exact hNe)
        refine ⟨Ps pkt, ?_, by rw [heq.wait_v6]; exact hHR⟩
        change (pendingAtRow i tagged').head? = some (Ps pkt)
        beta_reduce at hHd
        rw [hPendAt i, List.head?_map, hHd]; rfl
      emptyRow := fun i hi hN => by
        have hN0 := (hSm'.none_iff i hi).mp hN
        obtain ⟨hP0, hH0⟩ := b.emptyRow i hi hN0
        exact ⟨by rw [hPendAt i, hP0]; rfl, hH0⟩
      fifo := fun i sk hi hR => by
        obtain ⟨s0, h0, heq⟩ := hSm'.row_some_of_left rows hi hR
        have r0 := b.fifo i s0 hi h0
        obtain ⟨esR, metR, payR, hRxR⟩ := r0.rx
        have hPo := heq.portOfSock_eq
        have hHeldEq : heldOfEntry sk payR.val = heldOfEntry s0 payR.val := by
          funext m; simp [heldOfEntry, hPo, heq.port]
        exact ⟨by rw [r0.handle, heq.port, hPo],
          ⟨esR, metR, payR, ⟨by rw [heq.rx]; exact hRxR.view, hRxR.cap, hRxR.datagrams,
            fun e => hRxR.unbound (by rw [← heq.port]; exact e),
            fun e => by rw [hHeldEq, hPo]; exact hRxR.held (by rw [← heq.port]; exact e)⟩⟩,
          hTx' i sk hi hR⟩
      tailsReady := fun i pkt hMem => by
        rw [hPendAt i, ← List.map_drop, List.mem_map] at hMem
        obtain ⟨old, hOld, rfl⟩ := hMem; exact b.tailsReady i old hOld
      tagPresent := fun e he => by
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        obtain ⟨hi, s0, h0⟩ := b.tagPresent e0 he0
        obtain ⟨s1, h1, _⟩ := hSm'.row_some_of_right rows hi h0
        exact ⟨hi, s1, h1⟩
      emptyReady := fun i sk hi hR h0 => by
        obtain ⟨s0, h0', hL0⟩ := hLen' i sk hi hR
        have heq := hSm'.some_eq i sk s0 hi hR h0'
        rw [heq.wait_v6]; exact b.emptyReady i s0 hi h0' (by rw [← hL0]; exact h0) }⟩

/-- `ToUdp.PermitBootstrap` on `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.permit_bootstrap {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsCl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es tagged',
      Udp.call mem s now (.PermitBootstrap hd) out = ok (x, next, out) ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.PermitBootstrap hd, out))), .up (.answer (.inl (x, out)))]) q' tagged' ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain := by
  let c := cfgWithLive c₀ q.live
  let port := handlePort (ups (projectUdpHistory h)) hd
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨x, next0, native⟩ := permit_sim mem hM rows sim0 now hd out
  obtain ⟨reply, host, effect, _⟩ := native.after
  have hCall0 := native.returns
  unfold Udp.call at hCall0
  obtain ⟨⟨res0, self0⟩, hPB0, hFin0⟩ := Library.bind_ok_inv hCall0
  -- Refused: the native call returns the state it was given, on both tables.
  have hRefused : ∀ e : BootstrapRefusal,
      Udp.permit_bootstrap mem { s with rows := r0 } hd = ok (.Err e, { s with rows := r0 }) →
      Udp.permit_bootstrap mem s hd = ok (.Err e, s) →
      ∃ x next q' es tagged',
        Udp.call mem s now (.PermitBootstrap hd) out = ok (x, next, out) ∧
        RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (.PermitBootstrap hd, out))), .up (.answer (.inl (x, out)))]) q' tagged' ∧
        q'.live = q.live ∧
        Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain := by
    intro e hSh hReal
    rw [hSh] at hPB0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hPB0)
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (Library.ok_inj hFin0)
    obtain ⟨rfl, -⟩ := Prod.mk.inj h2
    obtain rfl : reply = .refused := by
      have ha := effect.answer; cases reply <;> simp_all [answerUp, bootstrapOf]
    have hCall : Udp.call mem s now (.PermitBootstrap hd) out =
        ok (some (.Bootstrap hd .Refused), s, out) := by
      simp only [Udp.call, hReal, bind_ok]; rfl
    exact ⟨some (.Bootstrap hd .Refused), s, _, _, tagged, hCall,
      st.host_call_shadow rows (next := s) (next0 := { s with rows := r0 })
        (event := .permitBootstrap port) (reply := .bootstrap .refused)
        (after0 := { q.res.udp with host, sending := [] }) effect
        (fun _ _ hc => by cases hc) trivial rfl rfl rfl rfl rfl rfl rfl hSame0
        (SameSendQueues.refl rows s.rows) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hPB := hPB0
  unfold Udp.permit_bootstrap at hPB
  obtain ⟨bAcq, hbAcq, h1⟩ := Library.bind_ok_inv hPB
  have hbAcqR : BootstrapMode.acquiring mem s.bootstrap = ok bAcq := hbAcq
  cases bAcq with
  | false =>
    exact hRefused .NotHere (by unfold Udp.permit_bootstrap; simp only [hbAcq, bind_ok, Bool.false_eq_true, ↓reduceIte])
      (by unfold Udp.permit_bootstrap; simp only [hbAcqR, bind_ok, Bool.false_eq_true, ↓reduceIte])
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨o0, hrow0, h2⟩ := Library.bind_ok_inv h1
    cases o0 with
    | none =>
      have hN1 := (sameNonTx_none_any rows hSame0 hd).mpr hrow0
      exact hRefused .NotBound (by unfold Udp.permit_bootstrap; simp only [hbAcq, hrow0, bind_ok, ↓reduceIte])
        (by unfold Udp.permit_bootstrap; simp only [hbAcqR, hN1, bind_ok, ↓reduceIte])
    | some s2 =>
      obtain ⟨hLt, s1, hrow1, hEq⟩ := sameNonTx_some_any_right rows hSame0 hrow0
      obtain ⟨held, hHeld0, h3⟩ := Library.bind_ok_inv h2
      by_cases hP0 : s2.port = 0#u16
      · exact hRefused .NotBound
          (by unfold Udp.permit_bootstrap; simp only [hbAcq, hrow0, hHeld0, hP0, bind_ok, ↓reduceIte])
          (by unfold Udp.permit_bootstrap
              simp only [hbAcqR, hrow1, hEq.bootstrap, hHeld0, hEq.port, hP0, bind_ok, ↓reduceIte])
      by_cases hAddrRem : (core.option.Option.is_some s2.address || core.option.Option.is_some s2.remote) = true
      · have hAR1 : (core.option.Option.is_some s1.address || core.option.Option.is_some s1.remote) = true := by
          rw [hEq.address, hEq.remote]; exact hAddrRem
        exact hRefused .NotAnyIpv4
          (by unfold Udp.permit_bootstrap; simp only [hbAcq, hrow0, hHeld0, hP0, hAddrRem, bind_ok, ↓reduceIte])
          (by unfold Udp.permit_bootstrap
              simp only [hbAcqR, hrow1, hEq.bootstrap, hHeld0, hEq.port, hP0, hAR1, bind_ok, ↓reduceIte])
      have hAR1 : (core.option.Option.is_some s1.address || core.option.Option.is_some s1.remote) = false := by
        rw [hEq.address, hEq.remote]; simpa using hAddrRem
      have hShEq : Udp.port_shared mem s hd s1.port = Udp.port_shared mem { s with rows := r0 } hd s2.port := by
        unfold Udp.port_shared; rw [hSame0.count1, hSame0.count2, hEq.port, bind_ok, bind_ok]
        exact port_shared_loop_sameNonTx rows hSame0 hd s2.port n.val 0#usize (by simp) (by scalar_tac)
      simp only [hP0, ↓reduceIte, hAddrRem, Bool.false_eq_true] at h3
      obtain ⟨bSh, hSh0, h4⟩ := Library.bind_ok_inv h3
      have hShR : Udp.port_shared mem s hd s2.port = ok bSh := by rw [← hEq.port, hShEq]; exact hSh0
      cases bSh with
      | true =>
        have hAR0 : (core.option.Option.is_some s2.address || core.option.Option.is_some s2.remote) = false := by
          simpa using hAddrRem
        exact hRefused .PortShared
          (by unfold Udp.permit_bootstrap
              simp only [hbAcq, hrow0, hHeld0, hP0, hAR0, hSh0, bind_ok, ↓reduceIte, Bool.false_eq_true])
          (by unfold Udp.permit_bootstrap
              simp only [hbAcqR, hrow1, hEq.bootstrap, hHeld0, hEq.port, hP0, hAR1, hShR, bind_ok,
                ↓reduceIte, Bool.false_eq_true])
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h4
        have hPortEq : port = portOfSock s1 := by
          have hh := (st.body.fifo hd s1 hLt hrow1).handle
          rw [hEq.port] at hh; simp [port, hh, hP0]
        have hAcqC : c.boot = .Acquiring := by
          have hA := hbAcqR; unfold BootstrapMode.acquiring at hA; rw [st.body.boot.mode, bind_ok] at hA
          cases hc : c.boot with
          | Acquiring => rfl
          | Off => rw [hc] at hA; simp at hA
        let Ps := Udp.Host.PendingSend.after q.res.udp.host (Udp.Host.Event.permitBootstrap (Message := Msg) port)
          (.bootstrap .permitted)
        -- What is left after the optional revoke: the permission set on the row, on both tables.
        have hFinish : ∀ (tM tS : Rows),
            RetainedUdpNormalBody mem c { s with rows := tM }
              { udp := { q.res.udp with sending := (tagged.map fun e => (e.1, Ps e.2)).map fun e => e.2.taken },
                pending := q.res.pending.map Ps } (ups (projectUdpHistory h)) n (tagged.map fun e => (e.1, Ps e.2)) →
            SameNonTxRows mem n tM tS → SameNonTxRows mem n tM s.rows →
            (if held = true then ok s else Udp.revoke_ended mem s s2.port) = ok { s with rows := tM } →
            (if held = true then ok { s with rows := r0 } else Udp.revoke_ended mem { s with rows := r0 } s2.port) =
              ok { s with rows := tS } →
            ∃ x next q' es tagged',
              Udp.call mem s now (.PermitBootstrap hd) out = ok (x, next, out) ∧
              RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
                (h ++ [.above (.call (.inl (.PermitBootstrap hd, out))), .up (.answer (.inl (x, out)))]) q' tagged' ∧
              q'.live = q.live ∧
              Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain := by
          intro tM tS bodyMid hBase hMs hPreR hPreS
          rw [hPreS, bind_ok] at h4
          obtain ⟨⟨oS, backS⟩, hrmS, h6⟩ := Library.bind_ok_inv h4
          obtain ⟨sM, hrowM, eqM⟩ := hMs.row_some_of_right rows hLt hrow1
          obtain ⟨sS, hrowS, eqMS⟩ := hBase.row_some_of_left rows hLt hrowM
          obtain ⟨oS', backS', accS⟩ := rows.law.agree tS hd
          rw [accS.row_mut] at hrmS
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hrmS)
          have hrS := accS.row; rw [hrowS] at hrS; obtain rfl := (Library.ok_inj hrS).symm
          obtain ⟨oR, backR, accR⟩ := rows.law.agree tM hd
          have hrM := accR.row; rw [hrowM] at hrM; obtain rfl := (Library.ok_inj hrM).symm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h6)
          simp only at hFin0
          obtain ⟨rfl, h7⟩ := Prod.mk.inj (Library.ok_inj hFin0)
          obtain ⟨rfl, -⟩ := Prod.mk.inj h7
          obtain rfl : reply = .permitted := by
            have ha := effect.answer; cases reply <;> simp_all [answerUp, bootstrapOf]
          let skAcq : Socket U P := { sM with bootstrap := .Acquiring }
          let next : UdpState := { s with rows := backR (some skAcq) }
          have hCall : Udp.call mem s now (.PermitBootstrap hd) out =
              ok (some (.Bootstrap hd .Permitted), next, out) := by
            simp only [Udp.call, Udp.permit_bootstrap, hbAcqR, hrow1, hEq.bootstrap, hHeld0, hEq.port, hP0, hAR1,
              hShR, hPreR, accR.row_mut, bind_ok, ↓reduceIte, Bool.false_eq_true, uncurry_apply_pair]
            rfl
          let A := permitTaken q.res.udp port .permitted
          let tagged' := tagged.map fun e => (e.1, Ps e.2)
          let afterRes : Udp.Host.RunWithResolution :=
            { udp := { q.res.udp with host := host, sending := q.res.udp.sending.map A }
              pending := q.res.pending.map Ps }
          let q' : RunWithConfig := { res := afterRes, live := q.live }
          have hPA : ∀ pkt, (Ps pkt).taken = A pkt.taken := fun pkt => Udp.Host.PendingSend.taken_after _ _ _ pkt
          have agrees' : afterRes.agrees := by
            show (q.res.pending.map Ps).map Udp.Host.PendingSend.taken = q.res.udp.sending.map A
            rw [← st.body.agrees, List.map_map, List.map_map]
            exact List.map_congr_left fun pkt _ => hPA pkt
          have ordinary : Udp.Host.RunStep (Message := Msg) q.res.udp
              (.step (Udp.Host.Event.permitBootstrap (Message := Msg) port) (.bootstrap .permitted)) afterRes.udp :=
            Udp.Host.runStep_step_iff.mpr
              ⟨(fun _ hc => by cases hc), (fun _ _ _ hc => by cases hc), effect.step, rfl, rfl, rfl⟩
          let ev : Udp.Host.ResolutionEvent Msg :=
            .ordinary (.step (Udp.Host.Event.permitBootstrap (Message := Msg) port) (.bootstrap .permitted))
          have hResStep : Udp.Host.ResolutionEvent.step (effectiveConfigFacts facts₀ c₀ q.live) q.res ev afterRes :=
            ⟨st.body.agrees, agrees', trivial, ordinary, rfl⟩
          have hRun' := Rfc.Runs.snoc st.run
            (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base ev))) q' from ⟨rfl, hResStep⟩)
          let xs : List UdpPullHistoryItem :=
            [.above (.call (.inl (.PermitBootstrap hd, out))), .up (.answer (.inl (some (.Bootstrap hd .Permitted), out)))]
          have hKept' := kept_append_retained_base_events (events := [ev]) (step := xs) st.kept ⟨q', hRun'⟩ rfl
            (by
              change [_] = [udpPullReading.above (ups h) (.call (.inl (.PermitBootstrap hd, out)))]
              rw [udpPullReading_above_call_inl]; rfl)
            (.cons ((udpReading_up_iff (.answer (some (.Bootstrap hd .Permitted), out))
              (.result (.bootstrap .permitted))).2 effect.answer) .nil) .nil
          have hSlot' : afterRes.ReportSlotSound := fun hEmp pkt hMem => by
            obtain ⟨old, hOld, rfl⟩ := List.mem_map.mp hMem; exact st.slotSound hEmp old hOld
          have hSameN : SameNonTxRows mem n next.rows (backS' (some { sS with bootstrap := .Acquiring })) :=
            sameNonTx_write_pair rows hBase accR.row_mut accS.row_mut
              ⟨eqMS.port, eqMS.address, eqMS.remote, eqMS.rx, eqMS.deferred, rfl, eqMS.wait_v6,
                eqMS.checked4, eqMS.checked6⟩
          have hSendQ : SameSendQueues mem tM next.rows := SameSendQueues.write rows accR.row accR.row_mut rfl rfl
          have sim0' : Sim mem c { s with rows := backS' (some { sS with bootstrap := .Acquiring }) }
              { afterRes.udp with sending := [] } (ups (projectUdpHistory (h ++ xs))) n := by
            rw [projectUdpHistory_append, ups_append]; exact effect.sim
          have hSendEq : afterRes.udp.sending = (tagged'.map fun e => e.2.taken) := by
            show q.res.udp.sending.map A = ((tagged.map fun e => (e.1, Ps e.2)).map fun e => e.2.taken)
            rw [← st.body.agrees, ← st.body.queueMap]
            simp only [List.map_map]; exact List.map_congr_left fun e _ => (hPA e.2).symm
          have body' : RetainedUdpNormalBody mem c next afterRes (ups (projectUdpHistory (h ++ xs))) n tagged' :=
            bodyMid.of_nonTxSim rows sim0' hSameN hSendQ hSendEq
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨some (.Bootstrap hd .Permitted), next, q', [.configured (.pull (.base ev))], tagged', hCall,
            ⟨hRun', hKept', body', hSlot'⟩, rfl,
            RetainedUdpEvent.went_one ⟨rfl, hResStep⟩ trivial⟩
        cases held with
        | true =>
          have hBootAcq : s1.bootstrap = .Acquiring := by
            cases hsb : s2.bootstrap <;> simp [hsb] at hHeld0; rw [hEq.bootstrap, hsb]
          have hInB : q.res.udp.host.bootstrap.contains port = true := by
            rw [List.contains_iff_mem, st.body.boot.ports port]
            exact ⟨hd, s1, ⟨hLt, hrow1, by rw [hEq.port]; exact hP0, hBootAcq, hAcqC⟩, hPortEq⟩
          have hPsId : Ps = id := by
            funext pkt; simp only [Ps, Udp.Host.PendingSend.after, Udp.Host.EndsSend, hInB]; simp
          have hSend : ((tagged.map fun e => (e.1, Ps e.2)).map fun e => e.2.taken) = q.res.udp.sending := by
            rw [← st.body.agrees, ← st.body.queueMap, hPsId]; simp [List.map_map]
          have hQ : ({ udp := { q.res.udp with sending := (tagged.map fun e => (e.1, Ps e.2)).map fun e => e.2.taken },
                       pending := q.res.pending.map Ps } : Udp.Host.RunWithResolution) = q.res := by
            rw [hSend, hPsId, List.map_id]
          have hTag : (tagged.map fun e => (e.1, Ps e.2)) = tagged := by simp [hPsId]
          exact hFinish s.rows r0 (by rw [hQ, hTag]; exact st.body) hSame0 (SameNonTxRows.refl st.body.count)
            (ite_eq_left rfl) (ite_eq_left rfl)
        | false =>
          have hBootOff : s1.bootstrap = .Off := by
            cases hsb : s2.bootstrap <;> simp [hsb] at hHeld0; rw [hEq.bootstrap, hsb]
          have hNotInB : q.res.udp.host.bootstrap.contains port = false := by
            cases hIn : q.res.udp.host.bootstrap.contains port with
            | false => rfl
            | true =>
              exfalso
              obtain ⟨j, sj, hba, hPoJ⟩ := (st.body.boot.ports port).mp (List.contains_iff_mem.mp hIn)
              by_cases hE : j = hd
              · subst hE
                have hr := hba.row; rw [hrow1] at hr; obtain rfl := Option.some.inj (Library.ok_inj hr)
                have hac := hba.acquiring; rw [hBootOff] at hac; cases hac
              · -- another socket on the same port: `port_shared` would have answered true
                have hPShared : Udp.port_shared mem s hd s1.port = ok false := by rw [hShEq, hSh0]
                have hSameP : sj.port = s1.port := UScalar.eq_of_val_eq (by
                  have := congrArg Udp.Host.ReceivePort.port hPoJ
                  rw [hPortEq] at this; exact this.symm)
                have hLoopHit : ∀ (k : Nat) (other : Usize), n.val - other.val = k → other.val ≤ j.val →
                    Udp.port_shared_loop mem s.rows hd s1.port n other = ok true := by
                  intro k; induction k with
                  | zero => intro other hk hle; have := hba.lt; omega
                  | succ k ih =>
                    intro other hk hle
                    have hltO : other < n := by have := hba.lt; scalar_tac
                    obtain ⟨o1', ho1', ho1v⟩ := usize_succ other n (by have := hba.lt; omega)
                    rw [Udp.port_shared_loop]; simp only [hltO, ↓reduceIte]
                    by_cases heO : other = j
                    · subst heO; simp [hba.row, hSameP, hE]
                    · obtain ⟨oo, _, accO⟩ := rows.law.agree s.rows other
                      rw [accO.row, bind_ok]
                      cases oo with
                      | none =>
                        simp only [ho1', bind_ok]
                        exact ih o1' (by omega)
                          (by have : other.val ≠ j.val := fun e => heO (UScalar.eq_of_val_eq e); omega)
                      | some so =>
                        by_cases hit : ((other != hd) && (so.port = s1.port)) = true
                        · simp [hit]
                        · simp only [hit, Bool.false_eq_true, ↓reduceIte, ho1', bind_ok]
                          exact ih o1' (by omega)
                            (by have : other.val ≠ j.val := fun e => heO (UScalar.eq_of_val_eq e); omega)
                unfold Udp.port_shared at hPShared
                rw [st.body.count, bind_ok, hLoopHit n.val 0#usize (by simp) (Nat.zero_le _)] at hPShared
                cases Library.ok_inj hPShared
          have hPortVal : port.port = s1.port.val := by rw [hPortEq]; rfl
          obtain ⟨tRev, hRevOk, hSmRev, bodyRev⟩ := revoke_ended_retained hM rows st.body hPortVal hNotInB
          have hcanS : ∀ j (sk : Socket U P), j.val < n.val → (uRowsCl mem).row r0 j = ok (some sk) →
              ∃ q', Queue.revoke_unspecified mem.coreconvertAsRefSelf_MetaSliceMetaInst
                mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
                mem.coreconvertAsMutSelf_PayloadSliceU8Inst sk.tx s2.port = ok q' := fun j sk hj hR => by
            obtain ⟨g, hg, -, -⟩ := sim0.rows
            obtain ⟨es, met, pay, htq⟩ := (hg j sk hj hR).tx
            obtain ⟨q', _, hro⟩ := revoke_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
              mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM htq.view s2.port
            exact ⟨q', hro.call⟩
          obtain ⟨tS, hShRevOk, hShOut⟩ := UdpEffect.revoke_ended_spec mem rows.law rows.none_back
            { s with rows := r0 } s2.port n sim0.count hcanS
          exact hFinish tRev tS bodyRev
            (sameNonTx_trans rows hSmRev (sameNonTx_trans rows hSame0 (sameNonTx_of_revoke sim0.count hShOut).symm))
            hSmRev
            (by rw [ite_eq_right Bool.false_ne_true, ← hEq.port]; exact hRevOk)
            (by rw [ite_eq_right Bool.false_ne_true]; exact hShRevOk)


end RetainedPermitBootstrap

#print axioms RetainedSendOf.revoke
#print axioms RetainedUdpBundleState.permit_bootstrap

end StackGlue.Poll
