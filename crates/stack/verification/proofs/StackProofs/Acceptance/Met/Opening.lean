import StackProofs.Acceptance.HeldBack.Host
import StackProofs.Acceptance.WrongListeners
import StackProofs.Acceptance.WrongRefusedListener
import StackProofs.Acceptance.WrongTcpSizes
import StackProofs.Acceptance.WrongUdpSizes
import StackProofs.Effect.Iface.Asked
import StackProofs.Lemmas.TcpPlacesOf

/-! # Openings of sockets that the theorems on them refuse

Each example applies a theorem of `WrongListeners`, `WrongRefusedListener`, `WrongTcpSizes` or `WrongUdpSizes` to concrete
answers of a stack, so its premises hold together. The answers are written by hand: they are none of our code. The
record is empty: `unfinished_refuted` and `left_listening_refuted` hold there because it has no connection at all. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.Met

/-- A host on which a socket gets its memory when it is opened. -/
private noncomputable def settings : Settings := { HeldBack.settings with tcpAtOpen := true, udpAtOpen := true }

private def program : Program := { limit := 1500#usize, now := 0 }
private def step : Step :=
  { call := .other, now := 0, read := [], wrote := [], refused := [], addressing := StackEffect.noAddressing }
private def buffers : sockets.layout.TcpBuffers := ⟨1024#usize, 1024#usize, some 4#usize⟩
private def at_ : sockets.ListenEndpoint := ⟨none, 80#u16⟩
private def socket : sockets.TcpHandle := ⟨1#u64, 0#u32⟩
private def connection : fictionet_interface_streams.tcp.TcpName := ⟨0#usize, 1#u64⟩

private def withSocket : Program := { program with tcps := [socket] }

/-- The place `row` gets other memory. -/
private def fitted (row : Nat) : TcpLayerTopJoin.TcpSettleEv := .settleClean row (some ⟨0#usize, 0#usize, 0#usize, 0#usize⟩)

/-- A listener with `held` of the two sockets asked for. -/
private def listener (held : Usize) : sockets.listener.Listening :=
  ⟨some socket, some socket, held, 2#usize, at_, buffers, newTcpOptions⟩

private theorem places : tcpPlacesNow settings {} ≤ U32.max := by show 4 ≤ U32.max; scalar_tac

private theorem room (n : Nat) : RoomFor settings {} step program buffers n where
  names := by simp [NamesUsed, userCalls, U64.max, U64.numBits]
  fit := by unfold TcpMisfit buffers; scalar_tac
  places := ⟨fun _ => id, places⟩

variable {o : Offsets}

example : ¬ OpensListener o settings {} step [] program program at_ 2#usize buffers newTcpOptions (.Ok (listener 1#usize)) :=
  fewer_refuted (by decide)

example : ¬ OpensListener o settings {} step [] program program at_ 2#usize buffers newTcpOptions (.Ok (listener 2#usize)) :=
  deaf_refuted (by decide)

example : ¬ OpensListener o settings {} step [] program withSocket at_ 2#usize buffers newTcpOptions (.Err .Full) :=
  kept_on_full_refuted (List.cons_ne_nil _ _)

example : ¬ OpensListener o settings {} step [] program program at_ 2#usize buffers newTcpOptions (.Err .Full) :=
  turned_down_refuted (room _)

example : ¬ Accepts o settings {} step {} [] program program (listener 2#usize) (listener 1#usize) (.Ok (some socket)) :=
  place_left_empty_refuted (room _) (by decide)

/-- No connection is on record, so none has done its handshake, or ended. -/
private theorem no_connection {nm P} : ¬ ConnectionNow o settings {} nm P := by rintro ⟨_, _, _, no, -⟩; cases no

example : ¬ Accepts o settings {} step {} [] program program (listener 2#usize) (listener 2#usize) (.Ok (some socket)) :=
  unfinished_refuted fun _ _ => no_connection

example {call} : ¬ OpensListener o settings {} step [.opened call connection] program program at_ 2#usize
    buffers newTcpOptions (.Err .Full) :=
  left_listening_refuted no_connection

/-- A place number 4 is made, where the host had four, and the call opened nothing. -/
example {call} : ¬ MakesTcpPlace settings {} { tcpLog := [fitted 4] } program program call :=
  spare_place_refuted (row := 4#u32) (given := []) rfl (by decide) (by decide)
    (by rintro (⟨_, no, -⟩ | ⟨_, no, -⟩ | no) <;> first | cases no | exact absurd no (by simp [program, U32.max, U32.numBits]))
    List.not_mem_nil

example {gently} : ¬ GivesUp o settings {} step gently {} [] withSocket [socket] withSocket (.Ok ()) :=
  one_left_open_refuted (List.mem_singleton_self _) (List.mem_singleton_self _)

example {calls e} : ¬ TellsTcp o settings {} step calls program program (.tcpAdd buffers (.Err e)) :=
  refuses_every_tcp_opening_refuted rfl (fun _ => id) places (by unfold buffers; scalar_tac) (by unfold buffers; scalar_tac)

/-- The program asked for 1,024 octets, and the record has the 65,535 that the place came with. -/
example : ¬ Tells o settings {} {} program withSocket { step with call := .tcpAdd buffers (.Ok socket) } := by
  obtain ⟨_, _, asked, -⟩ := StackEffect.tcpPlaces_at_open buffers
  exact other_memory_refuted rfl asked rfl fun same =>
    absurd (congrArg (·.receive_bytes.val) same) (by decide +kernel : 65535 ≠ 1024)

example {call} : ¬ TellsMemory settings [fitted 0] withSocket withSocket call :=
  memory_taken_away_refuted (List.mem_singleton_self socket) rfl (List.mem_singleton_self _) rfl

example {now sends calls e} : ¬ TellsUdp settings {} StackEffect.noAddressing now (fun _ => False) sends calls program program
    (.udpAdd ⟨4#usize, 9000#usize⟩ (.Err e)) :=
  refuses_every_opening_refuted rfl (fun _ => id) (by show 4 ≤ U32.max; scalar_tac) (by unfold UdpBuffersFit; scalar_tac)

private def asks : sockets.UdpHandle := ⟨1#u64, 0#u32⟩

example {g'} : ¬ Tells o settings {} { udpRun := [.configured .grow, .configured (.refit 0 ⟨8, 1500⟩ true)] } program g'
    { step with call := .udpAdd ⟨4#usize, 9000#usize⟩ (.Ok asks) } :=
  other_queues_refuted rfl rfl rfl

example {now to_} : ¬ DatagramRefused settings {}
    { program with port := fun _ => some (0#usize, 53#u16), udpQueues := fun _ => ⟨4#usize, 9000#usize⟩ }
    StackEffect.noAddressing now asks 1460 to_ .WouldBlock :=
  own_size_refuted rfl rfl rfl

/-- One with 1,452 octets, in the same place. -/
example {now to_} : ¬ DatagramRefused settings {} { program with udpQueues := fun _ => ⟨2#usize, 1452#usize⟩ }
    StackEffect.noAddressing now asks 1460 to_ .WouldBlock :=
  small_waits_refuted rfl

example {octets done} : ¬ TellsQueues settings [⟨0, octets, done⟩] { program with udps := [asks] } .other :=
  taken_away_refuted (h := asks) (step := step) (List.mem_singleton_self _) nofun octets done

end StackAccept.Met
