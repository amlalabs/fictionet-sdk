import StackProofs.Top.Glue.PollUdpRetainedBundleShadow
import UdpLayer.Top.RowsOk
import UdpLayer.Top.SocketsKept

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
    (held : List Udp.Host.Held) (ups : List Up') (i : Usize) (sock : Socket U P) : Prop where
  handle : handlePort ups i = if sock.port = 0#u16 then nullPort else portOfSock sock
  rx : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst held sock es met pay

theorem UdpNonTxRow.congr {mem : memory.Memory UM U P Rows Addr}
    {held : List Udp.Host.Held} {ups : List Up'} {i : Usize} {s1 s2 : Socket U P}
    (row : UdpNonTxRow mem held ups i s1) (agree : NonTxEq s1 s2) :
    UdpNonTxRow mem held ups i s2 := by
  have samePort := agree.portOfSock_eq
  obtain ⟨es, met, pay, rx⟩ := row.rx
  have sameEntry : heldOfEntry s2 pay.val = heldOfEntry s1 pay.val := by
    funext m; simp [heldOfEntry, samePort, agree.port]
  exact ⟨by rw [row.handle, agree.port, samePort],
    es, met, pay, by rw [← agree.rx]; exact rx.view, rx.datagrams,
    fun e => rx.unbound (by rw [agree.port]; exact e),
    fun e => by rw [sameEntry, ← samePort]; exact rx.held (by rw [agree.port]; exact e)⟩

/-- The agreement, row by row. -/
theorem SameNonTxRows.each {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r1 r2 : Rows} (rows : RowsOk (uRowsNt mem))
    (same_ : SameNonTxRows mem n r1 r2) : EachRow mem NonTxEq r1 r2 where
  count := same_.count2.trans same_.count1.symm
  none_ i none_ := by
    by_cases inside : i.val < n.val
    · exact (same_.none_iff i inside).mp none_
    · exact rows.past _ _ _ same_.count2 (Nat.le_of_not_lt inside)
  some_ i _ read := same_.row_some_of_left rows (rows.inside same_.count1 read) read

/-- A UDP table outside its send queues. -/
structure UdpNonTxBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.Run) (ups : List Up') (n : Usize) : Prop where
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses
  bootstrapMode : s.bootstrap.mode = c.boot
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.ephemeralBinds % 2 ^ 64
  count : (uRowsNt mem).count s.rows = ok n
  /-- Rows that agree with these outside the send queues stand for the sockets. -/
  sockets : ∃ r0, EachRow mem NonTxEq s.rows r0 ∧ SocketsAre mem r0 q.sockets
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
    UdpNonTxRow mem q.host.held ups i sock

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
    sockets :=
      have ⟨r0, same_, are⟩ := b.sockets
      ⟨r0, .trans NonTxEq.trans (agree.symm.each rows) same_, are⟩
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
      count := sim.count
      sockets := ⟨_, .refl .refl _, sim.sockets⟩
      ports := sim.ports, nodup := sim.nodup
      apart := sim.apart, heldPorts := sim.heldPorts, errs := sim.errs, sentBound := sim.sentBound
      far := sim.far, boot := sim.boot
      emptyRow := fun i hi hN => (empty i hi hN).2
      row := fun i sock hi hR => ⟨(live i sock hi hR).handle, (live i sock hi hR).rx⟩ }

/-- Every send queue of the table reads back, and the rows stand for the sockets of `rfc/udp`. -/
structure UdpTxReads (mem : memory.Memory UM U P Rows Addr) (sockets : Udp.Host.Sockets) (n : Usize) (r : Rows) : Prop where
  views : ∀ i sock, i.val < n.val → (uRowsNt mem).row r i = ok (some sock) →
    ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay
  are : SocketsAre mem r sockets

/-- Clearing every send queue, with none left to wait, leaves a table that agrees everywhere else. -/
theorem exists_clearedTxRows {mem : memory.Memory UM U P Rows Addr} {n : Usize} {r : Rows}
    (rows : RowsOk (uRowsNt mem)) (count : (uRowsNt mem).count r = ok n) :
    ∃ r0, SameNonTxRows mem n r r0 ∧ ∀ i sock, i.val < n.val → (uRowsNt mem).row r0 i = ok (some sock) →
      sock.waiting = 0#usize ∧ ∃ old, (uRowsNt mem).row r i = ok (some old) ∧ sock.tx = cleared old.tx := by
  have upTo : ∀ k, k ≤ n.val → ∃ r0, SameNonTxRows mem n r r0 ∧
      ∀ i sock, i.val < n.val → (uRowsNt mem).row r0 i = ok (some sock) →
        ∃ old, (uRowsNt mem).row r i = ok (some old) ∧
          if i.val < k then sock.waiting = 0#usize ∧ sock.tx = cleared old.tx else sock = old := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨r, .refl count, fun _ sock _ read => ⟨sock, read, by simp⟩⟩
    | succ k ih =>
      intro inside
      obtain ⟨r0, agree, each⟩ := ih (by omega)
      let at_ : Usize := UScalar.ofNatCore k (by have := n.hBounds; scalar_tac)
      have atVal : at_.val = k := UScalar.ofNatCore_val_eq _
      obtain ⟨o, back, acc⟩ := rows.law.agree r0 at_
      cases o with
      | none =>
        refine ⟨r0, agree, fun i sock hi read => ?_⟩
        obtain ⟨old, was, is⟩ := each i sock hi read
        have other : i.val ≠ k := fun alike => by
          rw [UScalar.eq_of_val_eq (alike.trans atVal.symm), acc.row] at read; cases Library.ok_inj read
        exact ⟨old, was, by simpa only [show i.val < k + 1 ↔ i.val < k from by omega] using is⟩
      | some sk =>
        let next : Socket U P := { sk with tx := cleared sk.tx, waiting := 0#usize }
        have write := rows.law.write r0 at_ sk back acc.row_mut next
        obtain ⟨old, was, is⟩ := each at_ sk (by omega) acc.row
        rw [atVal, ite_eq_right (lt_irrefl k)] at is
        subst is
        refine ⟨back (some next), ⟨count, write.count.trans agree.count2, fun i hi => ?_, fun i s1 s2 hi h1 h2 => ?_⟩,
          fun i sock hi read => ?_⟩
        · rw [agree.none_iff i hi, write.rows i]
          by_cases here : i = at_
          · subst here; simp [acc.row]
          · rw [ite_eq_right here]
        · rw [write.rows i] at h2
          by_cases here : i = at_
          · subst here
            cases Library.ok_inj ((ite_eq_left rfl).symm.trans h2)
            cases Library.ok_inj (was.symm.trans h1)
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · rw [ite_eq_right here] at h2; exact agree.some_eq i s1 s2 hi h1 h2
        · rw [write.rows i] at read
          by_cases here : i = at_
          · subst here
            cases Library.ok_inj ((ite_eq_left rfl).symm.trans read)
            exact ⟨sk, was, by simp [atVal, next]⟩
          · rw [ite_eq_right here] at read
            obtain ⟨old, was, is⟩ := each i sock hi read
            have other : i.val ≠ k := fun alike => here (UScalar.eq_of_val_eq (alike.trans atVal.symm))
            exact ⟨old, was, by simpa only [show i.val < k + 1 ↔ i.val < k from by omega] using is⟩
  obtain ⟨r0, agree, each⟩ := upTo n.val (le_refl _)
  refine ⟨r0, agree, fun i sock hi read => ?_⟩
  obtain ⟨old, was, is⟩ := each i sock hi read
  rw [ite_eq_left hi] at is
  exact ⟨is.1, old, was, is.2⟩

/-- The table with every send queue cleared satisfies `Sim` with no send taken. -/
theorem UdpNonTxBody.toEmptyTxSim {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (rows : RowsOk (uRowsNt mem)) (b : UdpNonTxBody mem c s q ups n)
    (reads : UdpTxReads mem q.sockets n s.rows) :
    ∃ r0, SameNonTxRows mem n s.rows r0 ∧
      Sim mem c { s with rows := r0 } { q with sending := [] } ups n := by
  obtain ⟨r0, agree, empty⟩ := exists_clearedTxRows rows b.count
  have b0 : UdpNonTxBody mem c { s with rows := r0 } { q with sending := [] } ups n :=
    b.with_state rows agree ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨r0, agree,
    { config := b0.config, bootstrapMode := b0.bootstrapMode, ephemeral := b0.ephemeral
      count := b0.count, ports := b0.ports, nodup := b0.nodup
      sockets := reads.are.back (fun read => by
          have inside := rows.inside b0.count read
          obtain ⟨_, old, was, tx⟩ := empty _ _ inside read
          have alike := agree.some_eq _ _ _ inside was read
          exact ⟨old, was, { rx := alike.rx ▸ .refl _, tx := tx ▸ ⟨.refl _, .refl _⟩ }, alike.port.symm,
            alike.portOfSock_eq.symm⟩)
        ((agree.symm.each rows).none_ _)
      apart := b0.apart, heldPorts := b0.heldPorts, errs := b0.errs, sentBound := b0.sentBound
      far := b0.far, boot := b0.boot, waits := fun _ i sock hi hR => (empty i sock hi hR).1
      rows := ⟨fun _ => [], fun i sock hi hR => by
          obtain ⟨_, old, was, tx⟩ := empty i sock hi hR
          obtain ⟨es, met, pay, view⟩ := reads.views i old hi was
          exact ⟨(b0.row i sock hi hR).handle, (b0.row i sock hi hR).rx, ⟨[], met, pay, tx ▸ (clear_view
            mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view).2, .nil⟩,
            nofun⟩,
        fun i hi hN => ⟨rfl, b0.emptyRow i hi hN⟩, by simp⟩ }⟩

end NonTxBody

#print axioms UdpNonTxBody.with_state
#print axioms UdpNonTxBody.of_sim
#print axioms UdpNonTxBody.toEmptyTxSim

end StackGlue.Poll
