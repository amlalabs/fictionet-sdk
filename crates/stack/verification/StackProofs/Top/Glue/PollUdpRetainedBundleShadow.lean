import StackProofs.Top.Glue.PollUdpRetainedBundleCheck
import UdpLayer.Effect.Arrive
import UdpLayer.Effect.SocketReceivePort
import UdpLayer.Inv.SendQueues

/-! Empty-tx shadow `Sim` construction and `SameNonTxRows` commutation for all
non-transmit UDP operations (`arrive`, `Query`, `Close`, `Receive`,
`EndBootstrap`, `Bind`, `PermitBootstrap`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedShadowSim

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsSh (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `RetainedSendOf` is invariant under arbitrary changes to the host's receive
port and bootstrap port lists (`SameWireSendFacts` depends only on wire limits). -/
theorem RetainedSendOf.with_ports_boots {c : Cfg}
    {ports₁ boots₁ ports₂ boots₂ : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (h : RetainedSendOf c ports₁ boots₁ pay m ps) :
    RetainedSendOf c ports₂ boots₂ pay m ps := by
  obtain ⟨fAcc, out, hw, hAl, hWire⟩ := h.accepted.accepted
  exact ⟨h.outbound, h.destination, h.dst_port, h.data, h.no_options, h.reported,
    h.fits, h.ended, h.sameFamily,
    ⟨h.accepted.reported,
     ⟨fAcc, out, hw, hAl, hWire.trans (sameWireSendFacts_of_sendFactsOf c c ports₁ boots₁ ports₂ boots₂ ps.request)⟩,
     h.accepted.origin⟩⟩

/-- Equality of every non-transmit field of two sockets. -/
structure NonTxEq (s1 s2 : Socket U P) : Prop where
  port : s1.port = s2.port
  address : s1.address = s2.address
  remote : s1.remote = s2.remote
  rx : s1.rx = s2.rx
  deferred : s1.deferred = s2.deferred
  bootstrap : s1.bootstrap = s2.bootstrap
  wait_v6 : s1.wait_v6 = s2.wait_v6
  checked4 : s1.checked4 = s2.checked4
  checked6 : s1.checked6 = s2.checked6

theorem NonTxEq.refl (s : Socket U P) : NonTxEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem NonTxEq.symm {s1 s2 : Socket U P} (h : NonTxEq s1 s2) : NonTxEq s2 s1 :=
  ⟨h.port.symm, h.address.symm, h.remote.symm, h.rx.symm, h.deferred.symm,
   h.bootstrap.symm, h.wait_v6.symm, h.checked4.symm, h.checked6.symm⟩

theorem NonTxEq.trans {s1 s2 s3 : Socket U P} (h1 : NonTxEq s1 s2) (h2 : NonTxEq s2 s3) : NonTxEq s1 s3 :=
  ⟨h1.port.trans h2.port, h1.address.trans h2.address, h1.remote.trans h2.remote, h1.rx.trans h2.rx,
   h1.deferred.trans h2.deferred, h1.bootstrap.trans h2.bootstrap, h1.wait_v6.trans h2.wait_v6,
   h1.checked4.trans h2.checked4, h1.checked6.trans h2.checked6⟩

theorem NonTxEq.portOfSock_eq {s1 s2 : Socket U P} (h : NonTxEq s1 s2) :
    portOfSock s1 = portOfSock s2 := by
  simp [portOfSock, h.port, h.address, h.remote]

theorem NonTxEq.receive_port_eq {mem : memory.Memory UM U P Rows Addr}
    {s1 s2 : Socket U P} (h : NonTxEq s1 s2) :
    Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s1 =
    Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s2 := by
  rw [UdpEffect.socket_receive_port_eq, UdpEffect.socket_receive_port_eq, h.port, h.address, h.remote]

/-- Pointwise non-transmit agreement between two socket row tables of length `n`. -/
structure SameNonTxRows (mem : memory.Memory UM U P Rows Addr) (n : Usize) (r1 r2 : Rows) : Prop where
  count1 : (uRowsSh mem).count r1 = ok n
  count2 : (uRowsSh mem).count r2 = ok n
  none_iff : ∀ i, i.val < n.val → ((uRowsSh mem).row r1 i = ok none ↔ (uRowsSh mem).row r2 i = ok none)
  some_eq : ∀ i s1 s2, i.val < n.val →
    (uRowsSh mem).row r1 i = ok (some s1) → (uRowsSh mem).row r2 i = ok (some s2) → NonTxEq s1 s2

theorem SameNonTxRows.refl {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r : Rows}
    (hc : (uRowsSh mem).count r = ok n) : SameNonTxRows mem n r r :=
  ⟨hc, hc, fun _ _ => Iff.rfl, fun _ _ _ _ h1 h2 => by
    obtain rfl := Option.some.inj (Library.ok_inj (h1.symm.trans h2)); exact NonTxEq.refl _⟩

theorem SameNonTxRows.symm {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r1 r2 : Rows}
    (h : SameNonTxRows mem n r1 r2) : SameNonTxRows mem n r2 r1 :=
  ⟨h.count2, h.count1, fun i hi => (h.none_iff i hi).symm,
   fun i s2 s1 hi h2 h1 => (h.some_eq i s1 s2 hi h1 h2).symm⟩

theorem SameNonTxRows.row_some_of_left {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r1 r2 : Rows}
    (rows : RowsOk (uRowsSh mem)) (h : SameNonTxRows mem n r1 r2) {i : Usize} {s1 : Socket U P}
    (hi : i.val < n.val) (h1 : (uRowsSh mem).row r1 i = ok (some s1)) :
    ∃ s2, (uRowsSh mem).row r2 i = ok (some s2) ∧ NonTxEq s1 s2 := by
  obtain ⟨o, _, acc⟩ := rows.law.agree r2 i
  cases o with
  | none =>
    have hN1 := (h.none_iff i hi).mpr acc.row
    rw [h1] at hN1; cases Library.ok_inj hN1
  | some s2 => exact ⟨s2, acc.row, h.some_eq i s1 s2 hi h1 acc.row⟩

theorem SameNonTxRows.row_some_of_right {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r1 r2 : Rows}
    (rows : RowsOk (uRowsSh mem)) (h : SameNonTxRows mem n r1 r2) {i : Usize} {s2 : Socket U P}
    (hi : i.val < n.val) (h2 : (uRowsSh mem).row r2 i = ok (some s2)) :
    ∃ s1, (uRowsSh mem).row r1 i = ok (some s1) ∧ NonTxEq s1 s2 := by
  obtain ⟨s1, h1, heq⟩ := h.symm.row_some_of_left rows hi h2
  exact ⟨s1, h1, heq.symm⟩

/-- Clear every populated row's `tx` queue via `clear_view`, producing an
empty-tx shadow table `r0` that satisfies `Sim mem c { s with rows := r0 } { q.udp with sending := [] } ups n`
and `SameNonTxRows mem n s.rows r0`. -/
theorem RetainedUdpNormalBody.toEmptyTxSim {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk (uRowsSh mem))
    (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    ∃ r0, SameNonTxRows mem n s.rows r0 ∧
      Sim mem c { s with rows := r0 } { q.udp with sending := [] } ups n := by
  have buildRows : ∀ (k : Nat) (hk : k ≤ n.val),
      ∃ r : Rows,
        (uRowsSh mem).count r = ok n ∧
        Udp.Host.udpSlotCount (uRowsSh mem) r = c.slotCount ∧
        (∀ i, i.val < n.val → ((uRowsSh mem).row s.rows i = ok none ↔ (uRowsSh mem).row r i = ok none)) ∧
        (∀ i s1 s2, i.val < n.val →
          (uRowsSh mem).row s.rows i = ok (some s1) → (uRowsSh mem).row r i = ok (some s2) → NonTxEq s1 s2) ∧
        (∀ i s2, i.val < k → (uRowsSh mem).row r i = ok (some s2) →
          Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            c { q.udp with sending := [] } ups i s2 []) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨s.rows, b.count, b.slots, fun _ _ => Iff.rfl,
        fun _ _ _ _ h1 h2 => by obtain rfl := Option.some.inj (Library.ok_inj (h1.symm.trans h2)); exact NonTxEq.refl _,
        fun _ _ hi => by omega⟩
    | succ k ih =>
      intro hkle
      obtain ⟨r, hcnt, hslots, hnone, hntx, hrowsK⟩ := ih (Nat.le_of_succ_le hkle)
      have hkb : k < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
      let idx : Usize := UScalar.ofNatCore k hkb
      have hidxv : idx.val = k := UScalar.ofNatCore_val_eq hkb
      obtain ⟨o, back, acc⟩ := rows.law.agree r idx
      cases o with
      | none =>
        refine ⟨r, hcnt, hslots, hnone, hntx, fun i s2 hi hR => ?_⟩
        by_cases hlt : i.val < k
        · exact hrowsK i s2 hlt hR
        · have heq : i = idx := UScalar.eq_of_val_eq (by omega)
          subst heq; rw [acc.row] at hR; cases Library.ok_inj hR
      | some sk =>
        obtain ⟨sOrig, hOrig, hEq0⟩ : ∃ sOrig, (uRowsSh mem).row s.rows idx = ok (some sOrig) ∧ NonTxEq sOrig sk := by
          obtain ⟨o0, _, acc0⟩ := rows.law.agree s.rows idx
          cases o0 with
          | none => have hN := (hnone idx (by omega)).mp acc0.row; rw [acc.row] at hN; cases Library.ok_inj hN
          | some s0 => exact ⟨s0, acc0.row, hntx idx s0 sk (by omega) acc0.row acc.row⟩
        have rOrig := b.fifo idx sOrig (by omega) hOrig
        obtain ⟨esT, metT, payT, hTxT⟩ := rOrig.tx
        obtain ⟨_, hvEmpty⟩ := clear_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTxT.view
        let qEmpty : Queue U P := { sOrig.tx with start := 0#usize, len := 0#usize, tail := 0#usize }
        let sk' : Socket U P := { sk with tx := qEmpty }
        have hwrit := rows.law.write r idx sk back acc.row_mut sk'
        have hEqSk : NonTxEq sOrig sk' :=
          ⟨hEq0.port, hEq0.address, hEq0.remote, hEq0.rx, hEq0.deferred, hEq0.bootstrap,
           hEq0.wait_v6, hEq0.checked4, hEq0.checked6⟩
        have hPo : portOfSock sk' = portOfSock sOrig := hEqSk.portOfSock_eq.symm
        obtain ⟨esR, metR, payR, hRxR⟩ := rOrig.rx
        have hHeldEq : heldOfEntry sk' payR.val = heldOfEntry sOrig payR.val := by
          funext m; simp [heldOfEntry, hPo, hEqSk.port]
        have hRowIdx : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            c { q.udp with sending := [] } ups idx sk' [] :=
          ⟨by rw [rOrig.handle, hEqSk.port, hPo],
           ⟨esR, metR, payR, ⟨by rw [← hEqSk.rx]; exact hRxR.view, hRxR.cap, hRxR.datagrams,
             fun e => hRxR.unbound (by rw [hEqSk.port]; exact e),
             fun e => by rw [hHeldEq, hPo]; exact hRxR.held (by rw [hEqSk.port]; exact e)⟩⟩,
           ⟨[], metT, payT, ⟨hvEmpty, hTxT.cap, .nil⟩⟩⟩
        refine ⟨back (some sk'), hwrit.count.trans hcnt,
          (udpSlotCount_row_mut (uRowsSh mem) rows hcnt acc.row acc.row_mut).trans hslots, ?_, ?_, ?_⟩
        · intro i hi; rw [hwrit.rows i]
          by_cases hE : i = idx
          · subst hE; simp only [↓reduceIte, ok.injEq, reduceCtorEq, iff_false]
            rw [hOrig]; intro h; cases Library.ok_inj h
          · rw [ite_eq_right hE]; exact hnone i hi
        · intro i s1 s2 hi h1 h2; rw [hwrit.rows i] at h2
          by_cases hE : i = idx
          · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h2; subst s2
            rw [hOrig] at h1; obtain rfl := Option.some.inj (Library.ok_inj h1); exact hEqSk
          · rw [ite_eq_right hE] at h2; exact hntx i s1 s2 hi h1 h2
        · intro i s2 hi h2; rw [hwrit.rows i] at h2
          by_cases hE : i = idx
          · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h2; subst s2; exact hRowIdx
          · rw [ite_eq_right hE] at h2
            exact hrowsK i s2 (by have : i.val ≠ k := fun hv => hE (UScalar.eq_of_val_eq (by omega)); omega) h2
  obtain ⟨r0, hcnt0, hslots0, hnone0, hntx0, hrows0⟩ := buildRows n.val (le_refl _)
  have hSame : SameNonTxRows mem n s.rows r0 := ⟨b.count, hcnt0, hnone0, hntx0⟩
  refine ⟨r0, hSame, ?_⟩
  refine
    { config := b.config, ephemeral := b.ephemeral, count := hcnt0, slots := hslots0,
      ports := fun p => by
        rw [b.ports p]; constructor
        · rintro ⟨i, s1, hb, rfl⟩
          obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hb.lt hb.row
          exact ⟨i, s2, ⟨hb.lt, h2, by rw [← heq.port]; exact hb.bound⟩, heq.portOfSock_eq⟩
        · rintro ⟨i, s2, hb, rfl⟩
          obtain ⟨s1, h1, heq⟩ := hSame.row_some_of_right rows hb.lt hb.row
          exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound⟩, heq.portOfSock_eq.symm⟩
      nodup := b.nodup,
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
        obtain ⟨oi, hOi, heqi⟩ := hSame.row_some_of_right rows hi hRi
        obtain ⟨oj, hOj, heqj⟩ := hSame.row_some_of_right rows hj hRj
        rw [← heqi.portOfSock_eq, ← heqj.portOfSock_eq]
        exact b.apart i j oi oj hi hj hOi hOj (by rw [heqi.port]; exact hPi) (by rw [heqj.port]; exact hPj) hNe
      heldPorts := b.heldPorts, errs := b.errs, sentBound := b.sentBound,
      rows := ⟨fun _ => [], fun i s2 hi h2 => hrows0 i s2 hi h2,
        fun i hi hN2 => ⟨rfl, (b.emptyRow i hi ((hnone0 i hi).mpr hN2)).2⟩,
        by simp⟩,
      far := b.far,
      boot := ⟨b.boot.mode, fun p => by
          rw [b.boot.ports p]; constructor
          · rintro ⟨i, s1, hb, rfl⟩
            obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hb.lt hb.row
            exact ⟨i, s2, ⟨hb.lt, h2, by rw [← heq.port]; exact hb.bound, by rw [← heq.bootstrap]; exact hb.acquiring, hb.boot⟩, heq.portOfSock_eq⟩
          · rintro ⟨i, s2, hb, rfl⟩
            obtain ⟨s1, h1, heq⟩ := hSame.row_some_of_right rows hb.lt hb.row
            exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound, by rw [heq.bootstrap]; exact hb.acquiring, hb.boot⟩, heq.portOfSock_eq.symm⟩,
        fun i s2 hi h2 hAcq => by
          obtain ⟨s1, h1, heq⟩ := hSame.row_some_of_right rows hi h2
          have hb := b.boot.acquiring i s1 hi h1 (by rw [heq.bootstrap]; exact hAcq)
          exact ⟨by rw [← heq.port]; exact hb.port_ne, by rw [← heq.address]; exact hb.address, by rw [← heq.remote]; exact hb.remote⟩⟩,
      bootstrapMode := b.bootstrapMode }

private theorem sameSendQueues_preserved {mem : memory.Memory UM U P Rows Addr}
    {before after : Rows} (sameQueues : SameSendQueues mem before after) (i : Usize)
    (old new : Socket U P) (oldRead : (uRowsSh mem).row before i = ok (some old))
    (newRead : (uRowsSh mem).row after i = ok (some new)) :
    old.tx = new.tx ∧ old.wait_v6 = new.wait_v6 := by
  rcases sameQueues i with ⟨empty, _⟩ | ⟨old', new', oldRead', newRead', tx, wait⟩
  · rw [oldRead] at empty
    cases Library.ok_inj empty
  · obtain rfl := Option.some.inj (Library.ok_inj (oldRead.symm.trans oldRead'))
    obtain rfl := Option.some.inj (Library.ok_inj (newRead.symm.trans newRead'))
    exact ⟨tx.symm, wait.symm⟩

/-- Lift a `Sim` on an updated shadow state `s0'` back to `RetainedUdpNormalBody`
on the real state `s'` whenever `SameNonTxRows mem n s'.rows s0'.rows` and
`SameSendQueues mem s.rows s'.rows` hold. -/
theorem RetainedUdpNormalBody.of_nonTxSim {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' s0' : UdpState} {q : Udp.Host.RunWithResolution}
    {qUdp' : Udp.Host.Run} {ups ups' : List Up'}
    {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rows : RowsOk (uRowsSh mem))
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (sim0' : Sim mem c s0' { qUdp' with sending := [] } ups' n)
    (hSame : SameNonTxRows mem n s'.rows s0'.rows)
    (hSendQ : SameSendQueues mem s.rows s'.rows)
    (hSendEq : qUdp'.sending = q.udp.sending)
    (hCfg : s'.source4 = s0'.source4 ∧ s'.source6 = s0'.source6 ∧
      s'.size4_max = s0'.size4_max ∧ s'.size6_max = s0'.size6_max ∧
      s'.addresses = s0'.addresses ∧ s'.send_error = s0'.send_error ∧
      s'.send_error_at = s0'.send_error_at ∧ s'.bootstrap = s0'.bootstrap ∧
      s'.ephemeral_key = s0'.ephemeral_key ∧ s'.ephemeral_binds = s0'.ephemeral_binds) :
    RetainedUdpNormalBody mem c s' { q with udp := qUdp' } ups' n tagged := by
  have hSlots : Udp.Host.udpSlotCount (uRowsSh mem) s'.rows = c.slotCount := by
    have hEq := udpSlotCount_replace (uRowsSh mem) hSame.count2 hSame.count1 fun i hi => by
      obtain ⟨o1, _, acc1⟩ := rows.law.agree s'.rows i
      obtain ⟨o2, _, acc2⟩ := rows.law.agree s0'.rows i
      rw [acc1.row, acc2.row]
      cases o1 <;> cases o2
      · rfl
      · have := (hSame.none_iff i hi).mp acc1.row; rw [acc2.row] at this; cases Library.ok_inj this
      · have := (hSame.none_iff i hi).mpr acc2.row; rw [acc1.row] at this; cases Library.ok_inj this
      · exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    exact hEq.trans sim0'.slots
  have hOccS : ∀ i, i.val < n.val → ((uRowsSh mem).row s.rows i = ok none ↔ (uRowsSh mem).row s'.rows i = ok none) := by
    intro i hi
    obtain ⟨o1, _, acc1⟩ := rows.law.agree s.rows i
    obtain ⟨o2, _, acc2⟩ := rows.law.agree s'.rows i
    have hsh := hSendQ.shape i
    rw [acc1.row, acc2.row] at hsh ⊢
    cases o1 <;> cases o2 <;> simp at hsh ⊢
  obtain ⟨g0, hg0, hgn0, _⟩ := sim0'.rows
  refine
    { config := ⟨hCfg.1.trans sim0'.config.source4, hCfg.2.1.trans sim0'.config.source6,
        hCfg.2.2.1.trans sim0'.config.size4_max, hCfg.2.2.2.1.trans sim0'.config.size6_max,
        hCfg.2.2.2.2.1.symm ▸ sim0'.config.addresses,
        sim0'.config.cfg_ok⟩
      bootstrapMode := by rw [hCfg.2.2.2.2.2.2.2.1]; exact sim0'.bootstrapMode
      ephemeral := ⟨hCfg.2.2.2.2.2.2.2.2.1.trans sim0'.ephemeral.1,
        by rw [hCfg.2.2.2.2.2.2.2.2.2]; exact sim0'.ephemeral.2⟩
      count := hSame.count1, slots := hSlots
      ports := fun p => by
        rw [sim0'.ports p]; constructor
        · rintro ⟨i, s2, hb, rfl⟩
          obtain ⟨s1, h1, heq⟩ := hSame.row_some_of_right rows hb.lt hb.row
          exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound⟩, heq.portOfSock_eq.symm⟩
        · rintro ⟨i, s1, hb, rfl⟩
          obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hb.lt hb.row
          exact ⟨i, s2, ⟨hb.lt, h2, by rw [← heq.port]; exact hb.bound⟩, heq.portOfSock_eq⟩
      nodup := sim0'.nodup
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
        obtain ⟨si2, hRi2, heqi⟩ := hSame.row_some_of_left rows hi hRi
        obtain ⟨sj2, hRj2, heqj⟩ := hSame.row_some_of_left rows hj hRj
        rw [heqi.portOfSock_eq, heqj.portOfSock_eq]
        exact sim0'.apart i j si2 sj2 hi hj hRi2 hRj2 (by rw [← heqi.port]; exact hPi) (by rw [← heqj.port]; exact hPj) hNe
      heldPorts := sim0'.heldPorts
      errs := by rw [hCfg.2.2.2.2.2.1]; exact sim0'.errs
      sentBound := sim0'.sentBound
      perm := by rw [hSendEq]; exact b.perm
      far := sim0'.far
      boot := ⟨sim0'.boot.mode, fun p => by
          rw [sim0'.boot.ports p]; constructor
          · rintro ⟨i, s2, hb, rfl⟩
            obtain ⟨s1, h1, heq⟩ := hSame.row_some_of_right rows hb.lt hb.row
            exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound, by rw [heq.bootstrap]; exact hb.acquiring, hb.boot⟩, heq.portOfSock_eq.symm⟩
          · rintro ⟨i, s1, hb, rfl⟩
            obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hb.lt hb.row
            exact ⟨i, s2, ⟨hb.lt, h2, by rw [← heq.port]; exact hb.bound, by rw [← heq.bootstrap]; exact hb.acquiring, hb.boot⟩, heq.portOfSock_eq⟩,
        fun i s1 hi h1 hAcq => by
          obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hi h1
          have hb := sim0'.boot.acquiring i s2 hi h2 (by rw [← heq.bootstrap]; exact hAcq)
          exact ⟨by rw [heq.port]; exact hb.port_ne, by rw [heq.address]; exact hb.address, by rw [heq.remote]; exact hb.remote⟩⟩
      agrees := b.agrees.trans hSendEq.symm
      queueMap := b.queueMap
      heads := fun i sk hi hR hNe => by
        obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
        cases o with
        | none => have hN' := (hOccS i hi).mp acc.row; rw [hR] at hN'; cases Library.ok_inj hN'
        | some sOrig =>
          obtain ⟨hTxEq, hW6Eq⟩ := sameSendQueues_preserved hSendQ i sOrig sk acc.row hR
          rw [← hW6Eq]; exact b.heads i sOrig hi acc.row (by rw [hTxEq]; exact hNe)
      emptyRow := fun i hi hN =>
        ⟨(b.emptyRow i hi ((hOccS i hi).mpr hN)).1, (hgn0 i hi ((hSame.none_iff i hi).mp hN)).2⟩
      fifo := fun i sk hi hR => by
        obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hi hR
        have r0 := hg0 i s2 hi h2
        obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
        cases o with
        | none => have hN' := (hOccS i hi).mp acc.row; rw [hR] at hN'; cases Library.ok_inj hN'
        | some sOrig =>
          obtain ⟨hTxEq, _⟩ := sameSendQueues_preserved hSendQ i sOrig sk acc.row hR
          obtain ⟨esR, metR, payR, hRxR⟩ := r0.rx
          have hPo : portOfSock sk = portOfSock s2 := heq.portOfSock_eq
          have hHeldEq : heldOfEntry sk payR.val = heldOfEntry s2 payR.val := by
            funext m; simp [heldOfEntry, hPo, heq.port]
          obtain ⟨esT, metT, payT, hTxT⟩ := (b.fifo i sOrig hi acc.row).tx
          exact ⟨by rw [r0.handle, heq.port, hPo],
            ⟨esR, metR, payR, ⟨by rw [heq.rx]; exact hRxR.view, hRxR.cap, hRxR.datagrams,
              fun e => hRxR.unbound (by rw [← heq.port]; exact e),
              fun e => by rw [hHeldEq, hPo]; exact hRxR.held (by rw [← heq.port]; exact e)⟩⟩,
            ⟨esT, metT, payT, ⟨by rw [← hTxEq]; exact hTxT.view, hTxT.cap,
              hTxT.sends.imp fun _ _ hs => hs.with_ports_boots⟩⟩⟩
      tailsReady := b.tailsReady
      tagPresent := fun e he => by
        obtain ⟨hi, sOrig, hOrig⟩ := b.tagPresent e he
        obtain ⟨o, _, acc⟩ := rows.law.agree s'.rows e.1
        cases o with
        | none => have hN := (hOccS e.1 hi).mpr acc.row; rw [hOrig] at hN; cases Library.ok_inj hN
        | some sk => exact ⟨hi, sk, acc.row⟩
      emptyReady := fun i sk hi hR h0 => by
        obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
        cases o with
        | none => have hN' := (hOccS i hi).mp acc.row; rw [hR] at hN'; cases Library.ok_inj hN'
        | some sOrig =>
          obtain ⟨hTxEq, hW6Eq⟩ := sameSendQueues_preserved hSendQ i sOrig sk acc.row hR
          rw [← hW6Eq]; exact b.emptyReady i sOrig hi acc.row (by rw [hTxEq]; exact h0) }

theorem find_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSh mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2)
    (port : U16) (sp : Option fictionet_core.addresses.Address)
    (src : fictionet_core.addresses.Address) (sport : U16) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.find_loop mem r1 port sp src sport n at_ =
      Udp.find_loop mem r2 port sp src sport n at_ := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.find_loop, Udp.find_loop]; simp [hge]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.find_loop, Udp.find_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff at_ hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, hat1]
      exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.address, heq.remote, heq.port]
      have sameRest := ih at1 (by omega) (by omega)
      simp only [hat1, bind_ok, sameRest]

theorem find_acquiring_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSh mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) (port : U16) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.find_acquiring_loop mem r1 port n at_ =
      Udp.find_acquiring_loop mem r2 port n at_ := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.find_acquiring_loop, Udp.find_acquiring_loop]; simp [hge]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.find_acquiring_loop, Udp.find_acquiring_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff at_ hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, hat1]
      exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.bootstrap, heq.port]
      cases s2.bootstrap <;> simp only [bind_ok]
      · by_cases hit : (((s2.port = port) && (port != 0#u16)) && false) = true
        · simp [hit]
        · simp only [hit, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok]
          exact ih at1 (by omega) (by omega)
      · by_cases hit : (((s2.port = port) && (port != 0#u16)) && true) = true
        · simp [hit]
        · simp only [hit, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok]
          exact ih at1 (by omega) (by omega)

theorem sender_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSh mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2)
    (port : U16) (src dst : fictionet_core.addresses.Address) (dport : U16) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.sender_loop mem r1 port src dst dport n at_ =
      Udp.sender_loop mem r2 port src dst dport n at_ := by
  intro k
  induction k with
  | zero =>
    intro at_ hk hle
    have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.sender_loop, Udp.sender_loop]; simp [hge]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.sender_loop, Udp.sender_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff at_ hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, hat1]
      exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.address, heq.remote, heq.port]
      have sameRest := ih at1 (by omega) (by omega)
      simp only [hat1, bind_ok, sameRest]

theorem port_shared_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsSh mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) (at_ : Usize) (port : U16) :
    ∀ (k : Nat) (other : Usize), n.val - other.val = k → other.val ≤ n.val →
      Udp.port_shared_loop mem r1 at_ port n other =
      Udp.port_shared_loop mem r2 at_ port n other := by
  intro k
  induction k with
  | zero =>
    intro other hk hle
    have hge : ¬ other < n := by scalar_tac
    rw [Udp.port_shared_loop, Udp.port_shared_loop]; simp [hge]
  | succ k ih =>
    intro other hk hle
    have hlt : other < n := by scalar_tac
    have hltv : other.val < n.val := by scalar_tac
    obtain ⟨o1', ho1', ho1v⟩ := usize_succ other n hltv
    rw [Udp.port_shared_loop, Udp.port_shared_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 other
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff other hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, ho1']
      exact ih o1' (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.port]
      by_cases hit : ((other != at_) && (s2.port = port)) = true
      · simp [hit]
      · simp only [hit, Bool.false_eq_true, ↓reduceIte, ho1', bind_ok]
        exact ih o1' (by omega) (by omega)

theorem retainedUdpForm_at (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (t : Nat)
    (es : List RetainedUdpEvent) : (retainedUdpForm facts₀ c₀).At t es :=
  fun _ _ _ impossible => by cases impossible

theorem retainedUdpForm_latest (facts₀ : Udp.Host.Facts) (c₀ : Cfg)
    (l : List RetainedUdpEvent) : (retainedUdpForm facts₀ c₀).latest l = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    change max 0 _ = 0
    rw [Nat.zero_max]
    exact ih

/-- Append ordinary `Udp.Host.ResolutionEvent`s and projected history step onto
`retainedUdpForm`. -/
theorem kept_append_retained_base_events {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List RetainedUdpEvent} {h step : List UdpPullHistoryItem}
    {events : List (Udp.Host.ResolutionEvent Msg)}
    (before : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (allowed : (retainedUdpForm facts₀ c₀).Allowed
      (l ++ events.map (fun e => .configured (.pull (.base e)))))
    (below : events.flatMap Udp.Host.ResolutionEvent.below = tookBelow udpPullReading h step)
    (above : (events.flatMap Udp.Host.ResolutionEvent.above).map
        (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call Unit) =
      tookAbove udpPullReading h step)
    (up : List.Forall₂ udpPullReading.up (ups step)
      ((events.flatMap Udp.Host.ResolutionEvent.up).map
        (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) Bool)))
    (down : List.Forall₂ udpPullReading.down (downs step)
      (events.flatMap Udp.Host.ResolutionEvent.down)) :
    Kept (retainedUdpForm facts₀ c₀) udpPullReading
      (l ++ events.map (fun e => .configured (.pull (.base e)))) (h ++ step) := by
  have flatMap_map : ∀ {A B C : Type} (xs : List A) (f : A → List B) (g : B → C),
      xs.flatMap (fun a => (f a).map g) = (xs.flatMap f).map g := by
    intro A B C xs f g; induction xs <;> simp_all
  refine kept_append_retained_events before allowed ?_ ?_ ?_ ?_
  · rw [List.flatMap_map]; exact below
  · rw [List.flatMap_map]
    change (events.flatMap fun e => e.above.map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call Unit)) = _
    rw [flatMap_map]; exact above
  · unfold Machines.Rfc.madeUp
    rw [List.flatMap_map]
    change List.Forall₂ udpPullReading.up (ups step)
      (events.flatMap fun e => e.up.map (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) Bool))
    rw [flatMap_map]; exact up
  · unfold Machines.Rfc.madeDown
    rw [List.flatMap_map]; exact down

/-- Every `RetainedSendOf` entry admits either a non-ended retained send or a
retained refusal step under `RetainedSendAllowed` at the live configuration `c`; one refused for
anything but its size fits. -/
theorem RetainedSendOf.exists_retained_drain {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (h : RetainedSendOf c ports boots pay m ps) :
    let f := sendFactsOf c ports boots ps.request
    (ps.taken.ended = false ∧
      ∃ out : Udp.Host.IpSend, RetainedSendAllowed f ps.taken (.sent out (some (toAddress m.local)))) ∨
    (∃ r : Udp.Host.SendRefusal, (r = .doesNotFit ∨ Udp.Host.SendFits f ps.request) ∧
      RetainedSendAllowed f ps.taken (.refused r)) := by
  intro f
  obtain ⟨fAcc, _, hw0, _, hWire0⟩ := h.accepted.accepted
  have hRel := RetainedSendRel.of_witness (fNow := f) hw0
  by_cases hFit : Udp.Host.SendFits f ps.request
  · cases hRel.status with
    | bootstrapActive hReq hv4 hZero hLb hNotEnded hBoot =>
      obtain ⟨out, hAll, _⟩ :=
        current_rfc_replay_bootstrapActive_send hw0 hWire0 hReq hv4 hZero hLb hNotEnded hBoot rfl hFit
      exact Or.inl ⟨hNotEnded, out,
        ((retainedSendAllowed_agrees_with_existing_on_compatible hw0.reported).2.1 hReq _).mpr
          (by rw [hNotEnded]; exact hAll)⟩
    | bootstrapRevoked hReq _ hZero _ hRevoked =>
      exact Or.inr ⟨.sourceNotLocal, .inr hFit,
        ((retainedSendAllowed_agrees_with_existing_on_compatible hw0.reported).2.1 hReq _).mpr
          (current_rfc_replay_bootstrapRevoked_refuse hw0.reported hReq hZero hRevoked).1⟩
    | ordinaryCurrent hZero hGrp hNotEnded hHeld _ =>
      exact Or.inl ⟨hNotEnded,
        retainedSendAllowed_allows_implicit_held_drift hw0 hWire0 hZero hGrp hNotEnded hHeld rfl hFit⟩
    | ordinaryRetainedDrift hZero hGrp hNotEnded _ hHeld _ =>
      exact Or.inl ⟨hNotEnded,
        retainedSendAllowed_allows_implicit_held_drift hw0 hWire0 hZero hGrp hNotEnded hHeld rfl hFit⟩
    | ordinaryLost hZero _ _ hLost =>
      exact Or.inr ⟨.sourceNotLocal, .inr hFit,
        retainedSendAllowed_refuses_ordinary_lost_sourceNotLocal hw0.reported hZero hLost⟩
  · exact Or.inr ⟨.doesNotFit, .inl rfl,
      (retainedSendAllowed_agrees_with_existing_on_compatible hw0.reported).1.mpr
        (current_rfc_replay_unfit_doesNotFit hFit).1⟩

end RetainedShadowSim

#print axioms RetainedSendOf.with_ports_boots
#print axioms RetainedUdpNormalBody.toEmptyTxSim
#print axioms RetainedUdpNormalBody.of_nonTxSim
#print axioms find_loop_sameNonTx
#print axioms find_acquiring_loop_sameNonTx
#print axioms sender_loop_sameNonTx
#print axioms port_shared_loop_sameNonTx
#print axioms RetainedSendOf.exists_retained_drain

end StackGlue.Poll
