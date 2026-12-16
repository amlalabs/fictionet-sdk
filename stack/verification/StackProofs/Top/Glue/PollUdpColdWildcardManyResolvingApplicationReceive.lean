import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationReceiveRecord

/-! # Public `recv` and `recv_slice` while IPv6 lookups are active -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- `m`, the oldest datagram of row `slot`, went to the application, and the
history at the returned sockets records it. Every send queue, wildcard, lookup
and owed refusal is the one before. -/
def ColdWildcardResolvingReceived (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (history : ColdWildcardResolvingHistory) (set : Sockets)
    (us' : UdpSocks) (handle : sockets.UdpHandle) (pay : Slice U8) (m : Meta) : Prop :=
  ∃ slot row rest met rx' run run' copied,
    UdpDatagramTaken udp set.udp us' handle slot row m rest met pay rx' ∧
    (∃ sp ch k, DatagramAt m sp ch k) ∧
    UdpReceiveRecord (udpMemOf udp) slot row rx' m pay run run' copied ∧
    (∀ t ∈ history.base.tracked, t.Kept (udpMemOf udp) set.udp.udp.rows us'.udp.rows) ∧
    (history.next (udpReceivedEvents slot row m pay run run' copied) history.base.tracked
      history.base.refusal history.lookups []).At udp c₀ facts₀ n { set with udp := us' }

/-- The receive queues of the sockets a history describes read back. -/
theorem ColdWildcardResolvingHistory.At.receive_reads
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} (storage : UdpStorageLaws (udpMemOf udp))
    (initial : history.At udp c₀ facts₀ n set) : UdpReceiveReads udp set.udp := by
  obtain ⟨_, _, _, _, st⟩ := initial
  intro slot row read
  have inside : slot.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (storage.rows.2.2.1 _ _ slot st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨_, ⟨es, met, pay, rx⟩, _⟩ := st.body.fifo slot row inside read
  exact ⟨es, met, pay, rx.view, rx.datagrams⟩

private theorem ColdWildcardResolvingHistory.At.received
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    {slot : Usize} {row : Socket U P} {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    {rx' : Queue U P} (storage : UdpStorageLaws (udpMemOf udp)) (initial : history.At udp c₀ facts₀ n set)
    (taken : UdpDatagramTaken udp set.udp us' handle slot row m rest met pay rx') :
    ColdWildcardResolvingReceived udp c₀ facts₀ n history set us' handle pay m := by
  obtain ⟨es, _, _, view, datagrams⟩ := initial.receive_reads storage slot row taken.write.read
  obtain ⟨rfl, rfl, rfl⟩ := view_det taken.before view
  obtain ⟨run, run', copied, record, kept, at_⟩ := initial.datagram_taken storage taken
  exact ⟨slot, row, rest, _, rx', run, run', copied, taken, datagrams m List.mem_cons_self, record, kept, at_⟩

/-- Every answer of the native `recv`. -/
theorem coldWildcardResolving_recv_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    (storage : UdpStorageLaws (udpMemOf udp))
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (initial : history.At udp c₀ facts₀ n set)
    (ran : sockets.udp_calls.UdpSockets.recv udp set.udp handle = ok (answer, us')) :
    match answer with
    | .Ok (data, peer) => ∃ (pay : Slice U8) (m : Meta), data.val = udpDatagramOctets pay.val m ∧ peer =
        udpDatagramPeer m ∧
        ColdWildcardResolvingReceived udp c₀ facts₀ n history set us' handle pay m
    | .Err why => UdpReceiveRefused udp set.udp handle why ∧
        UdpRowsExtEq (udpMemOf udp) set.udp.udp us'.udp ∧
        history.At udp c₀ facts₀ n { set with udp := us' } := by
  have native := udp_recv_of_run storage (initial.receive_reads storage) ran
  cases answer with
  | Ok pair =>
    obtain ⟨slot, row, m, rest, met, pay, rx', taken, octets, peer⟩ := native
    exact ⟨pay, m, octets, peer, initial.received storage taken⟩
  | Err why =>
    obtain ⟨refused, same_, fields⟩ := native
    exact ⟨refused, same_, initial.same_rows storage (by rw [fields]) same_⟩

/-- Every answer of the native `recv_slice`. `Truncated` leaves
the datagram in its queue and the caller's buffer as it was. -/
theorem coldWildcardResolving_recv_slice_of_run
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks} {handle : sockets.UdpHandle}
    (storage : UdpStorageLaws (udpMemOf udp))
    {out out' : Slice U8} {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (initial : history.At udp c₀ facts₀ n set)
    (ran : sockets.udp_calls.UdpSockets.recv_slice udp set.udp handle out = ok (answer, us', out')) :
    match answer with
    | .Ok (size, peer) => ∃ (pay : Slice U8) (m : Meta), size.val = (udpDatagramOctets pay.val m).length ∧
        size.val ≤ out.length ∧
        out'.val = udpDatagramOctets pay.val m ++ out.val.drop size.val ∧ peer = udpDatagramPeer m ∧
        ColdWildcardResolvingReceived udp c₀ facts₀ n history set us' handle pay m
    | .Err .Truncated => out' = out ∧ (∃ slot row m rest met pay,
        sockets.udp.UdpSockets.row_of udp set.udp handle = ok (.Ok slot) ∧
        (udpRowsOf udp).row set.udp.udp.rows slot = ok (some row) ∧
        View (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst
          (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst row.rx (m :: rest) met pay ∧
        out.length < (udpDatagramOctets pay.val m).length) ∧
        UdpRowsExtEq (udpMemOf udp) set.udp.udp us'.udp ∧
        history.At udp c₀ facts₀ n { set with udp := us' }
    | .Err why => out' = out ∧ UdpReceiveRefused udp set.udp handle why ∧
        UdpRowsExtEq (udpMemOf udp) set.udp.udp us'.udp ∧
        history.At udp c₀ facts₀ n { set with udp := us' } := by
  have native := udp_recv_slice_of_run storage (initial.receive_reads storage) ran
  cases answer with
  | Ok pair =>
    obtain ⟨slot, row, m, rest, met, pay, rx', taken, size, room, octets, peer⟩ := native
    exact ⟨pay, m, size, room, octets, peer, initial.received storage taken⟩
  | Err why =>
    cases why with
    | Truncated | InvalidHandle | WouldBlock =>
      obtain ⟨buffer, refused, same_, fields⟩ := native
      exact ⟨buffer, refused, same_, initial.same_rows storage (by rw [fields]) same_⟩

#print axioms coldWildcardResolving_recv_of_run
#print axioms coldWildcardResolving_recv_slice_of_run

end StackGlue.Poll
