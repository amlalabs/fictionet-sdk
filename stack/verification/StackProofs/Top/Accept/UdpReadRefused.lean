import StackProofs.Top.Accept.UdpReceiveHead
import StackProofs.Top.Accept.UdpReceiveQueue

/-! # Why a read of a UDP socket is refused

`ReadRefused`, and what `TellsUdp` says beside it of the datagram shown, for `peek`, `peek_slice`, `recv` and
`recv_slice`.

Part of the clause `CallShows.tells`, not the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p} {handle : sockets.UdpHandle} {e : sockets.udp.UdpRecvError} {out filled : Slice U8}
  {next : p.UdpTable}

/-- The refusal `e` of a read into `most` octets, as `TellsUdp` has it. -/
abbrev TellsReadRefused (s : Settings) (r : Records) (g : Program) (h : sockets.UdpHandle) (most : Nat)
    (e : sockets.udp.UdpRecvError) : Prop :=
  ReadRefused s r g h most e ∧ (e = .WouldBlock → g.next h = none)

/-- A read that found no datagram: the program does not hold the socket, or a RECEIVE may give none. -/
private theorem nothing_found (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (nothing : UdpNoHead p.udp before.sockets.udp handle e next) (most : Nat) : TellsReadRefused s r g handle most e := by
  cases nothing with
  | stale refused =>
    refine ⟨.handle fun held => ?_, nofun⟩
    obtain ⟨_, -, ⟨_, read, here⟩, tag⟩ := (stands.program.udps handle).mp held
    exact udp_named_not_refused read here tag refused
  | missing selected noRow =>
    obtain ⟨_, _, at_⟩ := udp_socket_there stands.reached stands.holds selected
    cases Library.ok_inj (noRow.symm.trans at_.rowAt)
  | empty selected read _ none_ =>
    obtain ⟨_, _, at_⟩ := udp_socket_there stands.reached stands.holds selected
    cases Library.ok_inj (at_.rowAt.symm.trans read)
    obtain ⟨⟨_, _, _, view, _⟩, _⟩ := stands.reached.udpQueuesRead _ _ read
    have no : ∀ slot port, g.port handle = some (slot, port) →
        ∀ octets from_, ¬ ReceivableDatagram s r slot octets from_ := by
      intro slot port bound octets from_ may
      cases stands.program.udp_slot minted at_ bound
      have some_ := (may.queued stands.reached stands.records stands.holds read view).1
      rw [none_] at some_
      exact absurd some_ (by decide)
    refine ⟨.none_ no, fun _ => Option.eq_none_iff_forall_ne_some.mpr fun shown here => ?_⟩
    obtain ⟨slot, port, bound, may⟩ := stands.program.next handle shown.1 shown.2 here
    exact no slot port bound _ _ may

/-- A buffer too short for the oldest datagram. -/
private theorem too_short (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (minted : handle.tag ≠ 0#u64) {slot : Usize} {row : Socket p.U p.P} {back : Option (Socket p.U p.P) → p.Rows}
    {d : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (head : UdpHeadFound p.udp before.sockets.udp handle slot row back d rest met pay) {most : Nat}
    (short : most < (udpReadOctets pay.val d).length) : TellsReadRefused s r g handle most .Truncated :=
  have ⟨port, bound⟩ := udp_head_bound stands names minted head
  ⟨.short slot port bound _ _ (receivable_head stands minted head) short, nofun⟩

theorem udpRecv_refused (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.recv p.udp before.sockets.udp handle = ok (.Err e, next)) (most : Nat) :
    TellsReadRefused s r g handle most e :=
  nothing_found stands minted (native_udp_recv_of_run p.storage.udpLayer
    (stands.reached.udp.carrier.rows.readable p.storage.udpLayer) ran) most

theorem udpRecvSlice_refused (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.recv_slice p.udp before.sockets.udp handle out = ok (.Err e, next, filled)) :
    TellsReadRefused s r g handle out.length e := by
  have native := native_udp_recv_slice_of_run p.storage.udpLayer
    (stands.reached.udp.carrier.rows.readable p.storage.udpLayer) ran
  cases e with
  | Truncated =>
    obtain ⟨-, _, _, _, _, _, _, _, head, short, -⟩ := native
    exact too_short stands names minted head short
  | InvalidHandle | WouldBlock => exact nothing_found stands minted native.2 _

/-- What `peek` refuses, `recv` refuses. -/
private theorem peek_refused (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (read : UdpPeekRead p.udp before.sockets.udp handle (.Err e)) (most : Nat) :
    TellsReadRefused s r g handle most e := by
  cases read with
  | stale refused => exact nothing_found stands minted (.stale refused) most
  | missing _ selected noRow => exact nothing_found stands minted (.missing selected noRow) most
  | empty slot _ _ at_ none_ =>
    obtain ⟨_, _, read, access⟩ := p.storage.udpLayer.rows.1 before.sockets.udp.udp.rows slot
    cases Library.ok_inj (read.symm.trans at_.rowAt)
    exact nothing_found stands minted (.empty at_.selected read access none_) most

theorem udpPeek_refused (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok (.Err e)) (most : Nat) :
    TellsReadRefused s r g handle most e :=
  peek_refused stands minted
    (.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran) most

theorem udpPeekSlice_refused (stands : StandsWith o s n before m g r) (names : UdpNamesHeld before g)
    (minted : handle.tag ≠ 0#u64)
    (ran : sockets.udp_calls.UdpSockets.peek_slice p.udp before.sockets.udp handle out = ok (.Err e, filled)) :
    TellsReadRefused s r g handle out.length e := by
  cases UdpPeekSliceRead.of_run p.storage.udpEntries p.storage.udpLayer stands.reached.udpQueuesRead ran with
  | refused _ read => exact peek_refused stands minted read _
  | tooShort data _ read short =>
    cases read with
    | datagram slot _ row d rest _ octets _ at_ view kind value =>
      obtain ⟨_, back, read, access⟩ := p.storage.udpLayer.rows.1 before.sockets.udp.udp.rows slot
      cases Library.ok_inj (read.symm.trans at_.rowAt)
      refine too_short stands names minted ⟨at_.selected, read, access, view, kind⟩ ?_
      rw [udpReadOctets, ← value]
      exact short

#print axioms udpRecv_refused
#print axioms udpRecvSlice_refused
#print axioms udpPeek_refused
#print axioms udpPeekSlice_refused

end StackAccept
