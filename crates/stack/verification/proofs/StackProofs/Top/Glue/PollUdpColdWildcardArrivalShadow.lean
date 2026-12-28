import StackProofs.Top.Glue.PollUdpRetainedBundleShadow

/-! # UDP table facts that no send queue takes part in

`UdpNonTxBody` holds what a UDP table keeps outside its send queues: the
configuration, the bound ports, the receive queues and the bootstrap ports. It
moves between two tables that agree outside their send queues
(`SameNonTxRows`), gives a `Sim` on a table whose send queues are cleared, and
is read back from a `Sim` on such a table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section NonTxBody

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsNt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem NonTxEq.sameSocket {s1 s2 : Socket U P} (agree : NonTxEq s1 s2) : SameSocket s2 s1 :=
  ⟨agree.port.symm, agree.bootstrap.symm, agree.address.symm, agree.remote.symm⟩

/-- The handle and receive queue of one socket row. -/
structure UdpNonTxRow (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (held : List Udp.Host.Held) (ups : List Up') (i : Usize) (sock : Socket U P) : Prop where
  handle : handlePort ups i = if sock.port = 0#u16 then nullPort else portOfSock sock
  rx : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst c held sock es met pay

theorem UdpNonTxRow.congr {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {held : List Udp.Host.Held} {ups : List Up'} {i : Usize} {s1 s2 : Socket U P}
    (row : UdpNonTxRow mem c held ups i s1) (agree : NonTxEq s1 s2) :
    UdpNonTxRow mem c held ups i s2 := by
  have samePort := agree.portOfSock_eq
  obtain ⟨es, met, pay, rx⟩ := row.rx
  have sameEntry : heldOfEntry s2 pay.val = heldOfEntry s1 pay.val := by
    funext m; simp [heldOfEntry, samePort, agree.port]
  exact ⟨by rw [row.handle, agree.port, samePort],
    es, met, pay, by rw [← agree.rx]; exact rx.view, rx.cap, rx.datagrams,
    fun e => rx.unbound (by rw [agree.port]; exact e),
    fun e => by rw [sameEntry, ← samePort]; exact rx.held (by rw [agree.port]; exact e)⟩

/-- A UDP table outside its send queues. -/
structure UdpNonTxBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.Run) (ups : List Up') (n : Usize) : Prop where
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses
  bootstrapMode : s.bootstrap.mode = c.boot
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.ephemeralBinds % 2 ^ 64
  count : (uRowsNt mem).count s.rows = ok n
  slots : Udp.Host.udpSlotCount (uRowsNt mem) s.rows = c.slotCount
  ports : ∀ p, p ∈ q.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s'
  nodup : q.host.ports.Nodup
  apart : ∀ i j s' s'', i.val < n.val → j.val < n.val →
    (uRowsNt mem).row s.rows i = ok (some s') → (uRowsNt mem).row s.rows j = ok (some s'') →
    s'.port ≠ 0#u16 → s''.port ≠ 0#u16 → i ≠ j → ¬ (portOfSock s').Overlaps (portOfSock s'')
  heldPorts : ∀ d ∈ q.host.held, d.port ∈ q.host.ports
  errs : q.errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  sentBound : q.errors.length ≤ q.host.sent
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  boot : BootOk mem c s.rows q.host.bootstrap n
  emptyRow : ∀ i, i.val < n.val → (uRowsNt mem).row s.rows i = ok none → handlePort ups i = nullPort
  row : ∀ i sock, i.val < n.val → (uRowsNt mem).row s.rows i = ok (some sock) →
    UdpNonTxRow mem c q.host.held ups i sock

/-- The table facts move to any state that agrees outside its send queues and
keeps the configuration and the pending send error. No field reads the sends
taken. -/
theorem UdpNonTxBody.with_state {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s s' : UdpState} {q : Udp.Host.Run} {sending : List Udp.Host.Taken}
    {ups : List Up'} {n : Usize}
    (rows : RowsOk (uRowsNt mem)) (b : UdpNonTxBody mem c s q ups n)
    (agree : SameNonTxRows mem n s.rows s'.rows)
    (fields : s'.source4 = s.source4 ∧ s'.source6 = s.source6 ∧
      s'.size4_max = s.size4_max ∧ s'.size6_max = s.size6_max ∧
      s'.addresses = s.addresses ∧ s'.send_error = s.send_error ∧
      s'.send_error_at = s.send_error_at ∧ s'.bootstrap = s.bootstrap ∧
      s'.ephemeral_key = s.ephemeral_key ∧ s'.ephemeral_binds = s.ephemeral_binds) :
    UdpNonTxBody mem c s' { q with sending := sending } ups n := by
  obtain ⟨source4, source6, size4, size6, addresses, error, errorAt, bootstrap, key, binds⟩ := fields
  exact
  { b with
    config := by rw [source4, source6, size4, size6, addresses]; exact b.config
    bootstrapMode := by rw [bootstrap]; exact b.bootstrapMode
    ephemeral := by rw [key, binds]; exact b.ephemeral
    errs := by rw [error]; exact b.errs
    count := agree.count2
    slots := by
      refine (udpSlotCount_replace (uRowsNt mem) agree.count1 agree.count2 fun i hi => ?_).trans b.slots
      constructor
      · rintro ⟨s2, h2⟩
        obtain ⟨s1, h1, _⟩ := agree.row_some_of_right rows hi h2
        exact ⟨s1, h1⟩
      · rintro ⟨s1, h1⟩
        obtain ⟨s2, h2, _⟩ := agree.row_some_of_left rows hi h1
        exact ⟨s2, h2⟩
    ports := fun p => by
      rw [b.ports p]; constructor
      · rintro ⟨i, s1, hb, rfl⟩
        obtain ⟨s2, h2, heq⟩ := agree.row_some_of_left rows hb.lt hb.row
        exact ⟨i, s2, ⟨hb.lt, h2, by rw [← heq.port]; exact hb.bound⟩, heq.portOfSock_eq⟩
      · rintro ⟨i, s2, hb, rfl⟩
        obtain ⟨s1, h1, heq⟩ := agree.row_some_of_right rows hb.lt hb.row
        exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound⟩, heq.portOfSock_eq.symm⟩
    apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
      obtain ⟨oi, hOi, heqi⟩ := agree.row_some_of_right rows hi hRi
      obtain ⟨oj, hOj, heqj⟩ := agree.row_some_of_right rows hj hRj
      rw [← heqi.portOfSock_eq, ← heqj.portOfSock_eq]
      exact b.apart i j oi oj hi hj hOi hOj (by rw [heqi.port]; exact hPi)
        (by rw [heqj.port]; exact hPj) hNe
    boot := boot_congr b.boot rfl
      (fun i s0 hi h0 =>
        let ⟨s1, h1, heq⟩ := agree.row_some_of_left rows hi h0
        ⟨s1, h1, heq.sameSocket⟩)
      (fun i s1 hi h1 =>
        let ⟨s0, h0, heq⟩ := agree.row_some_of_right rows hi h1
        ⟨s0, h0, heq.sameSocket⟩)
    emptyRow := fun i hi hN => b.emptyRow i hi ((agree.none_iff i hi).mpr hN)
    row := fun i sock hi hR =>
      let ⟨s1, h1, heq⟩ := agree.row_some_of_right rows hi hR
      (b.row i s1 hi h1).congr heq }

/-- `Sim` holds the same facts. -/
theorem UdpNonTxBody.of_sim {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (sim : Sim mem c s q ups n) : UdpNonTxBody mem c s q ups n := by
  obtain ⟨_, live, empty, _⟩ := sim.rows
  exact
    { config := sim.config, bootstrapMode := sim.bootstrapMode, ephemeral := sim.ephemeral
      count := sim.count, slots := sim.slots, ports := sim.ports, nodup := sim.nodup
      apart := sim.apart, heldPorts := sim.heldPorts, errs := sim.errs, sentBound := sim.sentBound
      far := sim.far, boot := sim.boot
      emptyRow := fun i hi hN => (empty i hi hN).2
      row := fun i sock hi hR => ⟨(live i sock hi hR).handle, (live i sock hi hR).rx⟩ }

/-- Every send queue of the table reads back, with room for `c.cap` octets. -/
def UdpTxReads (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (n : Usize) (r : Rows) : Prop :=
  ∀ i sock, i.val < n.val → (uRowsNt mem).row r i = ok (some sock) →
    ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧ c.cap ≤ pay.length

/-- Clearing every send queue, with none left to wait, leaves a table that agrees everywhere else. -/
theorem exists_clearedTxRows {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {n : Usize} {r : Rows}
    (rows : RowsOk (uRowsNt mem)) (count : (uRowsNt mem).count r = ok n) (reads : UdpTxReads mem c n r) :
    ∃ r0, SameNonTxRows mem n r r0 ∧
      ∀ i sock, i.val < n.val → (uRowsNt mem).row r0 i = ok (some sock) →
        sock.waiting = 0#usize ∧ ∃ met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx [] met pay ∧ c.cap ≤ pay.length := by
  have upTo : ∀ k, k ≤ n.val → ∃ r0, SameNonTxRows mem n r r0 ∧ UdpTxReads mem c n r0 ∧
      ∀ i sock, i.val < k → (uRowsNt mem).row r0 i = ok (some sock) →
        sock.waiting = 0#usize ∧ ∃ met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx [] met pay ∧ c.cap ≤ pay.length := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨r, .refl count, reads, fun _ _ hi => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨r0, agree, reads0, cleared0⟩ := ih (by omega)
      have hkb : k < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
      let idx : Usize := UScalar.ofNatCore k hkb
      have idxVal : idx.val = k := UScalar.ofNatCore_val_eq hkb
      have atIdx : ∀ i : Usize, i.val < k + 1 → ¬ i.val < k → i = idx := fun i h1 h2 =>
        UScalar.eq_of_val_eq (by omega)
      obtain ⟨o, back, acc⟩ := rows.law.agree r0 idx
      cases o with
      | none =>
        refine ⟨r0, agree, reads0, fun i sock hi hR => ?_⟩
        by_cases hlt : i.val < k
        · exact cleared0 i sock hlt hR
        · rw [atIdx i hi hlt, acc.row] at hR; cases Library.ok_inj hR
      | some sk =>
        obtain ⟨_, met, pay, view, cap⟩ := reads0 idx sk (by omega) acc.row
        have empty := (clear_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          mem.coreconvertAsMutSelf_PayloadSliceU8Inst view).2
        let sk' : Socket U P := { sk with tx := cleared sk.tx, waiting := 0#usize }
        have write := rows.law.write r0 idx sk back acc.row_mut sk'
        refine ⟨back (some sk'), ⟨count, write.count.trans agree.count2, fun i hi => ?_,
          fun i s1 s2 hi h1 h2 => ?_⟩, fun i sock hi hR => ?_, fun i sock hi hR => ?_⟩
        · rw [agree.none_iff i hi, write.rows i]
          by_cases hE : i = idx
          · subst hE; simp [acc.row]
          · rw [ite_eq_right hE]
        · rw [write.rows i] at h2
          by_cases hE : i = idx
          · subst hE
            simp only [↓reduceIte, ok.injEq, Option.some.injEq] at h2; subst s2
            exact (agree.some_eq idx s1 sk hi h1 acc.row).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · rw [ite_eq_right hE] at h2; exact agree.some_eq i s1 s2 hi h1 h2
        · rw [write.rows i] at hR
          by_cases hE : i = idx
          · subst hE
            simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sock
            exact ⟨[], met, pay, empty, cap⟩
          · rw [ite_eq_right hE] at hR; exact reads0 i sock hi hR
        · rw [write.rows i] at hR
          by_cases hE : i = idx
          · subst hE
            simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sock
            exact ⟨rfl, met, pay, empty, cap⟩
          · rw [ite_eq_right hE] at hR
            exact cleared0 i sock (by by_contra h; exact hE (atIdx i hi h)) hR
  obtain ⟨r0, agree, _, all⟩ := upTo n.val (le_refl _)
  exact ⟨r0, agree, all⟩

/-- The table with every send queue cleared satisfies `Sim` with no send taken. -/
theorem UdpNonTxBody.toEmptyTxSim {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (rows : RowsOk (uRowsNt mem)) (b : UdpNonTxBody mem c s q ups n)
    (reads : UdpTxReads mem c n s.rows) :
    ∃ r0, SameNonTxRows mem n s.rows r0 ∧
      Sim mem c { s with rows := r0 } { q with sending := [] } ups n := by
  obtain ⟨r0, agree, empty⟩ := exists_clearedTxRows rows b.count reads
  have b0 : UdpNonTxBody mem c { s with rows := r0 } { q with sending := [] } ups n :=
    b.with_state rows agree ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨r0, agree,
    { config := b0.config, bootstrapMode := b0.bootstrapMode, ephemeral := b0.ephemeral
      count := b0.count, slots := b0.slots, ports := b0.ports, nodup := b0.nodup
      apart := b0.apart, heldPorts := b0.heldPorts, errs := b0.errs, sentBound := b0.sentBound
      far := b0.far, boot := b0.boot, waits := fun _ i sock hi hR => (empty i sock hi hR).1
      rows := ⟨fun _ => [], fun i sock hi hR =>
          let ⟨_, met, pay, view, cap⟩ := empty i sock hi hR
          ⟨(b0.row i sock hi hR).handle, (b0.row i sock hi hR).rx, [], met, pay, view, cap, .nil⟩,
        fun i hi hN => ⟨rfl, b0.emptyRow i hi hN⟩, by simp⟩ }⟩

end NonTxBody

#print axioms UdpNonTxBody.with_state
#print axioms UdpNonTxBody.of_sim
#print axioms UdpNonTxBody.toEmptyTxSim

end StackGlue.Poll
