import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationFrame
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveNative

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

end Record

#print axioms socket_receive_congr
end StackGlue.Poll
