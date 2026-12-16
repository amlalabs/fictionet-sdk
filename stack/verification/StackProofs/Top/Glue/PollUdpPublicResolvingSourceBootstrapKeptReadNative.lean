import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv_slice
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_recv

/-! # What recv and recv_slice write

At most the receive queue of one row, whatever they answer. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)

/-- Nothing was written, or the receive queue of one row. -/
inductive UdpRxWritten (udp : sockets.UdpMemory UM UE U P Rows Addr) (before : UdpSocks) : UdpSocks → Prop
  | nothing : UdpRxWritten udp before before
  | row {slot : Usize} {row : Socket U P} {back : Option (Socket U P) → Rows} (rx : Queue U P)
      (access : (rowsOf udp).row_mut before.udp.rows slot = ok (some row, back)) :
      UdpRxWritten udp before { before with udp := { before.udp with rows := back (some { row with rx := rx }) } }

variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : sockets.udp.UdpSockets UM UE U P Rows Addr}
  {handle : sockets.UdpHandle}

theorem udpSockets_recv_written (laws : RowsLawful (rowsOf udp))
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (run : sockets.udp_calls.UdpSockets.recv udp before handle = ok (answer, after)) :
    UdpRxWritten udp before after := by
  unfold sockets.udp_calls.UdpSockets.recv at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact .nothing
  | Ok slot =>
  dsimp only at run
  obtain ⟨⟨o, back⟩, access, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    rw [laws.2.2.2 _ _ _ access]
    exact .nothing
  | some row =>
    obtain ⟨front, _, run⟩ := Library.bind_ok_inv run
    cases front with
    | none =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .row row.rx access
    | some m =>
      obtain ⟨q, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact .row q access

theorem udpSockets_recv_slice_written (laws : RowsLawful (rowsOf udp)) {out out' : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (run : sockets.udp_calls.UdpSockets.recv_slice udp before handle out = ok (answer, after, out')) :
    UdpRxWritten udp before after := by
  unfold sockets.udp_calls.UdpSockets.recv_slice at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ =>
    obtain ⟨_, run⟩ := Prod.mk.inj (Library.ok_inj run)
    obtain ⟨rfl, _⟩ := Prod.mk.inj run
    exact .nothing
  | Ok slot =>
  dsimp only at run
  obtain ⟨⟨o, back⟩, access, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨_, run⟩ := Prod.mk.inj (Library.ok_inj run)
    obtain ⟨rfl, _⟩ := Prod.mk.inj run
    rw [laws.2.2.2 _ _ _ access]
    exact .nothing
  | some row =>
    obtain ⟨front, _, run⟩ := Library.bind_ok_inv run
    cases front with
    | none =>
      obtain ⟨_, run⟩ := Prod.mk.inj (Library.ok_inj run)
      obtain ⟨rfl, _⟩ := Prod.mk.inj run
      exact .row row.rx access
    | some m =>
      dsimp only at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, run⟩ := Prod.mk.inj (Library.ok_inj run)
        obtain ⟨rfl, _⟩ := Prod.mk.inj run
        exact .row row.rx access
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨q, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, run⟩ := Prod.mk.inj (Library.ok_inj run)
        obtain ⟨rfl, _⟩ := Prod.mk.inj run
        exact .row q access

end StackGlue.Poll
