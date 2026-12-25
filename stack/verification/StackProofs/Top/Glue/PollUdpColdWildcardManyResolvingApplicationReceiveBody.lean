import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationReceiveNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyArrive
import StackProofs.Top.Glue.PollUdpRetainedBundleCalls

/-! # One datagram taken by the application, as the model's receive: the table

The public `recv` and `recv_slice` are not calls of the UDP layer. The native
state they leave is the one the layer's `Receive` leaves with a buffer of the
datagram's own length, so the history records that receive. Its octets are the
run of the datagram, data first and IP options after. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Record

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The layer's `Receive` of the datagram `m` from `row`, into the buffer `run` of
its own octets, gives `copied` and the buffer `run'`. Read together they are the
datagram the model holds. -/
structure UdpReceiveRecord (mem : memory.Memory UM U P Rows Addr) (slot : Usize) (row : Socket U P)
    (rx' : Queue U P) (m : Meta) (pay : Slice U8) (run run' : Slice U8)
    (copied : fictionet_interface_datagrams_with_ports.Held Usize) : Prop where
  octets : run.val = octetsOf pay.val m
  receive : Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst row slot run =
      ok (some (.Received slot (some copied)), { row with rx := rx' }, run')
  held : heldOf copied run'.val = heldOfEntry row pay.val m
  tells : HeldTells copied pay.val m

/-- The model's receive of the datagram `m`, and its call and answer at the UDP
boundary. -/
def udpReceivedEvents (slot : Usize) (row : Socket U P) (m : Meta) (pay run run' : Slice U8)
    (copied : fictionet_interface_datagrams_with_ports.Held Usize) : ColdWildcardEgressEvents :=
  ⟨[.configured (.pull (.base (.ordinary (.step (.receive (portOfSock row) (some run.length))
      (.received (some (heldOfEntry row pay.val m)))))))],
    [.above (.call (.inl (.Receive slot, run))),
      .up (.answer (.inl (some (.Received slot (some copied)), run')))], []⟩

private abbrev uRowsRe (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `Socket.receive` reads the port, the addresses and the receive queue, and
writes the receive queue. -/
theorem socket_receive_congr {mem : memory.Memory UM U P Rows Addr} {a b : Socket U P} {rx' : Queue U P}
    {slot : Usize} {out out' : Slice U8}
    {up : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)}
    (port : b.port = a.port) (address : b.address = a.address) (remote : b.remote = a.remote) (rx : b.rx = a.rx)
    (run : Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst a slot out =
        ok (up, { a with rx := rx' }, out')) :
    Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst b slot out =
        ok (up, { b with rx := rx' }, out') := by
  have copied : ∀ m, Socket.copied mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst b slot m =
      Socket.copied mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst a slot m := fun m => by
    unfold Socket.copied
    rw [UdpEffect.socket_receive_port_eq, UdpEffect.socket_receive_port_eq, port, address, remote]
  have early : ∀ {s' : Socket U P}, a = s' → s' = { a with rx := rx' } → b = { b with rx := rx' } := by
    rintro _ rfl same_
    have := congrArg Socket.rx same_
    rw [← show b.rx = rx' from rx.trans this]
  unfold Socket.receive at run ⊢
  rw [rx]
  obtain ⟨front, read, run⟩ := Library.bind_ok_inv run
  rw [read, Std.bind_ok]
  cases front with
  | none =>
    obtain ⟨rfl, last⟩ := Prod.mk.inj (Library.ok_inj run)
    obtain ⟨same_, rfl⟩ := Prod.mk.inj last
    dsimp only; rw [← early rfl same_]
  | some m =>
    by_cases long : m.len > Slice.len out
    · simp only [long, ↓reduceIte] at run ⊢
      obtain ⟨rfl, last⟩ := Prod.mk.inj (Library.ok_inj run)
      obtain ⟨same_, rfl⟩ := Prod.mk.inj last
      rw [← early rfl same_]
    · simp only [long, ↓reduceIte] at run ⊢
      rw [copied m]
      obtain ⟨told, h1, run⟩ := Library.bind_ok_inv run
      obtain ⟨octets, h2, run⟩ := Library.bind_ok_inv run
      obtain ⟨options, h3, run⟩ := Library.bind_ok_inv run
      rw [h1, Std.bind_ok, h2, Std.bind_ok, h3, Std.bind_ok]
      by_cases over : options > Slice.len octets
      · simp only [over, ↓reduceIte] at run ⊢
        obtain ⟨rfl, last⟩ := Prod.mk.inj (Library.ok_inj run)
        obtain ⟨same_, rfl⟩ := Prod.mk.inj last
        rw [← early rfl same_]
      · simp only [over, ↓reduceIte] at run ⊢
        obtain ⟨_, h4, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, h5, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, h6, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, h7, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, h8, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, h9, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, h10, run⟩ := Library.bind_ok_inv run
        obtain ⟨left, h11, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, last⟩ := Prod.mk.inj (Library.ok_inj run)
        obtain ⟨same_, rfl⟩ := Prod.mk.inj last
        obtain rfl := congrArg Socket.rx same_
        simp only [h4, h5, h6, h7, h8, h9, h10, h11, Std.bind_ok, uncurry_apply_pair]

/-- A receive that answered with a datagram popped it. -/
theorem socket_receive_pop {mem : memory.Memory UM U P Rows Addr} {a a' : Socket U P} {slot at_ : Usize}
    {out out' : Slice U8} {copied : fictionet_interface_datagrams_with_ports.Held Usize}
    (run : Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst a slot out =
        ok (some (.Received at_ (some copied)), a', out')) :
    ∃ left, Queue.pop mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst a.rx = ok left ∧
      a' = { a with rx := left } := by
  unfold Socket.receive at run
  obtain ⟨front, _, run⟩ := Library.bind_ok_inv run
  cases front with
  | none => cases (Prod.mk.inj (Library.ok_inj run)).1
  | some m =>
    dsimp only at run
    split at run
    · cases (Prod.mk.inj (Library.ok_inj run)).1
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · cases (Prod.mk.inj (Library.ok_inj run)).1
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨left, pop, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, last⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨left, pop, (Prod.mk.inj last).1.symm⟩

/-- The record does not read the lookup of the row. -/
theorem UdpReceiveRecord.clear {mem : memory.Memory UM U P Rows Addr} {slot : Usize} {row : Socket U P}
    {rx' : Queue U P} {m : Meta} {pay run run' : Slice U8}
    {copied : fictionet_interface_datagrams_with_ports.Held Usize}
    (record : UdpReceiveRecord mem slot row rx' m pay run run' copied) (l : ColdWildcardLookup) :
    UdpReceiveRecord mem slot (l.clear row) rx' m pay run run' copied ∧
      udpReceivedEvents slot (l.clear row) m pay run run' copied =
        udpReceivedEvents slot row m pay run run' copied := by
  cases l <;>
    exact ⟨⟨record.octets, socket_receive_congr (a := row) rfl rfl rfl rfl record.receive, record.held,
      record.tells⟩, rfl⟩

/-- A write that keeps the row's send queue and lookup keeps every send queue. -/
theorem UdpRowWritten.sameTx {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsRe mem))
    {s s' : UdpState} {slot : Usize} {row row' : Socket U P} (w : UdpRowWritten mem s s' slot row row')
    (tx : row'.tx = row.tx) (wait : row'.wait_v6 = row.wait_v6) : SameSendQueues mem s.rows s'.rows := by
  intro i
  obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
  by_cases here : i = slot
  · subst here; exact .inr ⟨_, _, w.read, w.written, tx, wait⟩
  · cases o with
    | none => exact .inl ⟨acc.row, (w.other i here).trans acc.row⟩
    | some old => exact .inr ⟨old, old, acc.row, (w.other i here).trans acc.row, rfl, rfl⟩

/-- The table after the datagram left. Every send queue and an owed refusal stay. -/
theorem ColdWildcardManyBody.datagram_taken {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsRe mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s' : UdpState} {l : List RetainedUdpEvent}
    {h : List UdpPullHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {slot : Usize} {row : Socket U P} {rx' : Queue U P} {m : Meta} {pay run run' : Slice U8}
    {copied : fictionet_interface_datagrams_with_ports.Held Usize}
    (body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) s q.res (ups (projectUdpHistory h)) n tagged
      tracked refusal)
    (runs : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (w : UdpRowWritten mem s s' slot row { row with rx := rx' }) (bound : row.port ≠ 0#u16)
    (record : UdpReceiveRecord mem slot row rx' m pay run run' copied) :
    ∃ udp' : Udp.Host.Run,
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (l ++ (udpReceivedEvents slot row m pay run run' copied).ordinary)
        { q with res := { q.res with udp := udp' } } ∧
      Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ (udpReceivedEvents slot row m pay run run' copied).ordinary)
        (h ++ (udpReceivedEvents slot row m pay run run' copied).pulls) ∧
      ColdWildcardManyBody mem (cfgWithLive c₀ q.live) s' { q.res with udp := udp' }
        (ups (projectUdpHistory (h ++ (udpReceivedEvents slot row m pay run run' copied).pulls))) n tagged
        tracked refusal ∧
      (q.res.ReportSlotSound → Udp.Host.RunWithResolution.ReportSlotSound { q.res with udp := udp' }) := by
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (w.read.symm.trans (rows.past _ _ slot body.count (Nat.le_of_not_lt past)))
  obtain ⟨before, reads⟩ := body.toNonTx
  have sameRows := coldWildcardOrdinaryState_rows refusal s
  have sameRows' := coldWildcardOrdinaryState_rows refusal s'
  rw [← sameRows] at reads
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  have read : (uRowsRe mem).row (coldWildcardOrdinaryState refusal s).rows slot = ok (some row) := by
    rw [sameRows]; exact w.read
  obtain ⟨shadow, readShadow, agree⟩ := agree0.row_some_of_left rows inside read
  have named : handlePort (ups (projectUdpHistory h)) slot = portOfSock row := by
    rw [(before.row slot row inside read).handle, ite_eq_right bound]
  obtain ⟨x, next0, out0, native⟩ := receive_sim mem rows sim0 0#u64 slot run
  obtain ⟨reply, host, effect, _⟩ := native.after
  obtain ⟨_, back0, access⟩ := rows.law.agree r0 slot
  obtain rfl := Library.ok_inj (access.row.symm.trans readShadow)
  have receive := socket_receive_congr agree.port.symm agree.address.symm agree.remote.symm agree.rx.symm
      record.receive
  have called : Udp.call mem { coldWildcardOrdinaryState refusal s with rows := r0 } 0#u64 (.Receive slot) run =
      ok (some (.Received slot (some copied)), { coldWildcardOrdinaryState refusal s with
        rows := back0 (some { shadow with rx := rx' }) }, run') := by
    simp only [Udp.call, access.row_mut, Std.bind_ok, uncurry_apply_pair, receive]
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.returns.symm.trans called))
  obtain rfl : reply = .received (some (heldOfEntry row pay.val m)) := by
    rw [← record.held]
    exact Udp.Host.Up.result.inj effect.answer
  let event : Udp.Host.Ev Msg := .step (.receive (portOfSock row) (some run.length))
    (.received (some (heldOfEntry row pay.val m)))
  let udp' : Udp.Host.Run := { q.res.udp with host := host }
  have hostStep := effect.step
  rw [named] at hostStep
  have ordinary : Udp.Host.RunStep (Message := Msg) q.res.udp event udp' :=
    Udp.Host.runStep_step_iff.mpr
      { send_error_room := fun _ eq => by cases eq
        unreachable := fun _ _ _ eq => by cases eq
        step := hostStep
        sending := (Udp.Host.sending_after_eq_self (fun _ eq _ => by cases eq) _).symm
        errors := rfl
        ephemeral_binds := rfl }
  have resStep : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary event) { q.res with udp := udp' } :=
    ⟨body.agrees, body.agrees, trivial, ordinary,
      (Udp.Host.pending_after_eq_self (fun _ eq _ => by cases eq) _).symm⟩
  have runs' := Rfc.Runs.snoc runs
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary event))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have kept' := kept_append_retained_base_events (events := [.ordinary event])
    (step := (udpReceivedEvents slot row m pay run run' copied).pulls) kept ⟨_, runs'⟩ rfl
    (by
      change [Sum.inl (Udp.Host.Call.receive (portOfSock row) (some run.length))] =
        [udpPullReading.above (ups h) (.call (.inl (.Receive slot, run)))]
      rw [udpPullReading_above_call_inl, ← named]; rfl)
    (by
      change List.Forall₂ udpPullReading.up [.answer (.inl (some (.Received slot (some copied)), run'))]
        [Sum.inl (.result (.received (some (heldOfEntry row pay.val m))))]
      exact .cons ((udpReading_up_iff (.answer (some (.Received slot (some copied)), run'))
        (.result (.received (some (heldOfEntry row pay.val m))))).2 effect.answer) .nil)
    .nil
  have write0 := rows.law.write r0 slot shadow back0 access.row_mut { shadow with rx := rx' }
  have agree' : SameNonTxRows mem n (back0 (some { shadow with rx := rx' }))
      (coldWildcardOrdinaryState refusal s').rows := by
    rw [sameRows']
    rw [sameRows] at agree0
    refine ⟨write0.count.trans agree0.count2, w.count.trans body.count, fun i hi => ?_, fun i a b hi ha hb => ?_⟩
    · rw [write0.rows i]
      by_cases here : i = slot
      · subst here; rw [w.written]; simp
      · rw [ite_eq_right here, w.other i here]; exact (agree0.none_iff i hi).symm
    · rw [write0.rows i] at ha
      by_cases here : i = slot
      · subst here
        rw [ite_eq_left rfl] at ha
        obtain rfl := Option.some.inj (Library.ok_inj ha)
        obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans hb))
        exact ⟨agree.port.symm, agree.address.symm, agree.remote.symm, rfl, agree.deferred.symm,
          agree.bootstrap.symm, agree.wait_v6.symm, agree.checked4.symm, agree.checked6.symm⟩
      · rw [ite_eq_right here] at ha
        rw [w.other i here] at hb
        exact (agree0.some_eq i b a hi hb ha).symm
  have fields := w.fields
  have table : UdpNonTxBody mem (cfgWithLive c₀ q.live) (coldWildcardOrdinaryState refusal s') udp'
      (ups (projectUdpHistory (h ++ (udpReceivedEvents slot row m pay run run' copied).pulls))) n := by
    rw [projectUdpHistory_append, ups_append]
    refine (UdpNonTxBody.of_sim effect.sim).with_state (sending := q.res.udp.sending) rows agree' ?_
    rw [fields]
    cases refusal <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sameTx := w.sameTx rows rfl rfl
  exact ⟨udp', runs', kept', (body.with_nonTx table sameTx rfl (by rw [fields]) (by rw [fields]; exact ⟨rfl, rfl⟩)).1,
    fun sound => sound.ordinary resStep fun _ eq => by simp [event] at eq⟩

end Record

#print axioms socket_receive_congr
#print axioms ColdWildcardManyBody.datagram_taken

end StackGlue.Poll
