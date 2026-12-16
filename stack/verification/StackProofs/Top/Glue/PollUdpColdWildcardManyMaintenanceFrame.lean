import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow

/-! # UDP table facts under a change made to every socket

`UdpNonTxBody.with_sockets` is the frame for a native loop that applies one
function to every populated row, when the function keeps the socket's name and
receive queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpEverySocket

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsEv (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `after` is `before` with `f` applied to every socket. -/
structure UdpEverySocket (mem : memory.Memory UM U P Rows Addr) (f : Socket U P → Socket U P)
    (before after : Rows) : Prop where
  count : (uRowsEv mem).count after = (uRowsEv mem).count before
  row : ∀ i, (uRowsEv mem).row after i = do
    let place ← (uRowsEv mem).row before i
    ok (place.map f)

namespace UdpEverySocket

variable {mem : memory.Memory UM U P Rows Addr} {f : Socket U P → Socket U P} {before after : Rows}

theorem fwd (all : UdpEverySocket mem f before after) {i : Usize} {sock : Socket U P}
    (read : (uRowsEv mem).row before i = ok (some sock)) :
    (uRowsEv mem).row after i = ok (some (f sock)) := by
  rw [all.row, read, Std.bind_ok, Option.map_some]

theorem back (all : UdpEverySocket mem f before after) {i : Usize} {sock : Socket U P}
    (read : (uRowsEv mem).row after i = ok (some sock)) :
    ∃ old, (uRowsEv mem).row before i = ok (some old) ∧ sock = f old := by
  rw [all.row] at read
  obtain ⟨place, old, read⟩ := Library.bind_ok_inv read
  cases place with
  | none => cases Library.ok_inj read
  | some sk => exact ⟨sk, old, (Option.some.inj (Library.ok_inj read)).symm⟩

theorem none_fwd (all : UdpEverySocket mem f before after) {i : Usize}
    (read : (uRowsEv mem).row before i = ok none) : (uRowsEv mem).row after i = ok none := by
  rw [all.row, read, Std.bind_ok, Option.map_none]

theorem none_back (all : UdpEverySocket mem f before after) {i : Usize}
    (read : (uRowsEv mem).row after i = ok none) : (uRowsEv mem).row before i = ok none := by
  rw [all.row] at read
  obtain ⟨place, old, read⟩ := Library.bind_ok_inv read
  cases place with
  | none => exact old
  | some sk => cases Library.ok_inj read

/-- A function that keeps the send queue and the IPv6 wait keeps every row's. -/
theorem sameSendQueues (all : UdpEverySocket mem f before after)
    (rows : RowsOk (uRowsEv mem))
    (keeps : ∀ sock, (f sock).tx = sock.tx ∧ (f sock).wait_v6 = sock.wait_v6) :
    SameSendQueues mem before after := by
  intro i
  obtain ⟨place, _, acc⟩ := rows.law.agree before i
  cases place with
  | none => exact .inl ⟨acc.row, all.none_fwd acc.row⟩
  | some sock => exact .inr ⟨sock, f sock, acc.row, all.fwd acc.row, (keeps sock).1, (keeps sock).2⟩

end UdpEverySocket

/-- Frame for a change made to every socket that keeps its name and its receive
queue. `d` is the deferral time after it. -/
theorem UdpNonTxBody.with_sockets {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    {f : Socket U P → Socket U P} {after : Rows} (b : UdpNonTxBody mem c s q ups n) (d : U64)
    (all : UdpEverySocket mem f s.rows after)
    (keeps : ∀ sock, SameSocket (f sock) sock ∧ (f sock).rx = sock.rx) :
    UdpNonTxBody mem c { s with rows := after, deferred_at := d } q ups n :=
  have hCount : (uRowsEv mem).count after = ok n := all.count.trans b.count
  { b with
    count := hCount
    slots := (udpSlotCount_replace (uRowsEv mem) b.count hCount fun i _ =>
      ⟨fun ⟨_, read⟩ => let ⟨old, read', _⟩ := all.back read; ⟨old, read'⟩,
        fun ⟨_, read⟩ => ⟨_, all.fwd read⟩⟩).trans b.slots
    ports := fun p => by
      rw [b.ports p]; constructor
      · rintro ⟨i, sk, hb, rfl⟩
        exact ⟨i, f sk, ⟨hb.lt, all.fwd hb.row, by rw [(keeps sk).1.port]; exact hb.bound⟩,
          (keeps sk).1.portOfSock.symm⟩
      · rintro ⟨i, sk, hb, rfl⟩
        obtain ⟨old, read, rfl⟩ := all.back hb.row
        exact ⟨i, old, ⟨hb.lt, read, by rw [← (keeps old).1.port]; exact hb.bound⟩,
          (keeps old).1.portOfSock⟩
    apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
      obtain ⟨oi, readI, rfl⟩ := all.back hRi
      obtain ⟨oj, readJ, rfl⟩ := all.back hRj
      rw [(keeps oi).1.portOfSock, (keeps oj).1.portOfSock]
      exact b.apart i j oi oj hi hj readI readJ (by rw [← (keeps oi).1.port]; exact hPi)
        (by rw [← (keeps oj).1.port]; exact hPj) hNe
    boot := boot_congr b.boot rfl
      (fun i sk _ read => ⟨f sk, all.fwd read, (keeps sk).1⟩)
      (fun i sk _ read => by
        obtain ⟨old, read', rfl⟩ := all.back read
        exact ⟨old, read', (keeps old).1⟩)
    emptyRow := fun i hi read => b.emptyRow i hi (all.none_back read)
    row := fun i sk hi read => by
      obtain ⟨old, read', rfl⟩ := all.back read
      obtain ⟨handle, rx⟩ := b.row i old hi read'
      obtain ⟨kept, sameRx⟩ := keeps old
      exact ⟨by rw [kept.port, kept.portOfSock]; exact handle,
        RxQueue.socket rx sameRx kept.port kept.address kept.remote⟩ }

end UdpEverySocket

#print axioms UdpEverySocket.sameSendQueues
#print axioms UdpNonTxBody.with_sockets

end StackGlue.Poll
