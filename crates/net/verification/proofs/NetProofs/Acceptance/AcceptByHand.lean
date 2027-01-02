import NetProofs.Acceptance.HeapNetwork
import NetProofs.Lemmas.Calls.TcpEntriesTo
import NetProofs.Top.Calls.Accept
import StackProofs.Top.Accept.TcpAddFits

/-! # A listener that no call gave out can lack a socket on a heap that refuses nothing

So the clause `accept` of `ConnectionsGrow` is about listeners that `listen` gave out (`ListenerMinted`). A program has no
others, for their fields are private. One made by hand can ask for buffers longer than half of what a `usize` counts, which
`listen` refuses: then `accept` finds no socket for it, on the heap `plenty`, which grants every request. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackAccept NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

/-- The heap that grants every request. -/
def plenty : fictionet_net.iface.heap.Heap Unit Unit where
  LATER := ok true
  places := fun _ _ n value => ok (some (same value n), ())
  room := fun {T} _ n => ok (some ⟨alloc.vec.Vec.new T, n⟩, ())
  grow := fun _ table places => ok (true, (), { table with size := places })
  give_back := fun _ _ => ok ()

theorem plenty_grows : Grows plenty where
  later := ⟨true, rfl⟩
  nothing _ _ _ _ _ value := ⟨same value 0#usize, rfl⟩
  places _ _ _ n value := ⟨some (same value n), (), rfl, by rintro _ ⟨⟩; exact same_val value n⟩
  grow _ _ _ := ⟨true, _, _, rfl, rfl, fun _ => le_rfl, nofun⟩
  give_back _ _ := ⟨(), rfl⟩

/-- It refused nothing. -/
theorem plenty_counts : CountsRefusals plenty fun _ => 0 where
  places run := by cases Library.ok_inj run; rfl
  grow run := by cases Library.ok_inj run; rfl
  give_back _ := rfl

private def huge : TcpBuffers := ⟨core.num.Usize.MAX, core.num.Usize.MAX, some 8#usize⟩

private theorem accept_run_by_hand {p : PublicProfile} {n : NetOf p} {ss : p.Sockets} {buffers : TcpBuffers}
    (names : fictionet_layer_tcp.stream.Tcp.names_left p.tcp.fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host = ok true)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp n.sockets buffers = ok (.Err (), ss)) :
    nativeOpens.accept p n (lacksOne buffers) = ok (.Ok none, withSockets n ss, lacksOne buffers) := by
  simp only [nativeOpens, accept_eq, lacksOne]
  unfold sockets.listener.SocketSet.accept sockets.listener.SocketSet.made sockets.listener.SocketSet.made_loop
    sockets.listener.SocketSet.fill sockets.listener.SocketSet.fill_loop sockets.listener.SocketSet.listen_fresh
  simp [told, core.result.Result.Insts.CoreOpsTry.branch, names, add, withSockets]

theorem by_hand_lacks (right : NewNetworkMeets native.{1}) :
    ∃ (n left : NetOf (heapOf false (quiet (bareCaps 1500#usize)) plenty_grows)) (listener : TcpListener), Reached n ∧
      nativeOpens.accept _ n listener = ok (.Ok none, left, listener) ∧
      listener.listening.held.val < listener.listening.backlog.val ∧
      ¬ (NoPlaceOnHeap n left (TcpRoom left listener.listening.buffers 1) ∨ NoNames left) := by
  obtain ⟨n, new⟩ := one_row right plenty_grows ()
  have reached := new.reached
  obtain ⟨dev, _, start⟩ := reached.between
  have sized := reached.tcp_sized
  obtain ⟨said, now, is_⟩ := TcpTop.names_left_spec (ownedTcp plenty).fictionet_layer_tcpmemoryMemoryInst n.sockets.tcp.host
  obtain rfl : said = true := Bool.eq_true_of_not_eq_false fun no => new.names (now.trans (congrArg ok no))
  obtain ⟨_, live⟩ := reached.live
  obtain ⟨answer, ss, add⟩ := live.returns (.addTcp huge) rfl trivial
  have add : sockets.SocketSet.add_tcp (ownedTcp plenty) (ownedUdp false plenty) n.sockets huge = ok (answer, ss) := add
  cases answer with
  | Ok h => exact (add_tcp_fits (p := heapOf false _ plenty_grows) (owned_tcp_at_open plenty) sized add
      (.inl (by simp only [huge]; scalar_tac))).elim
  | Err _ =>
    refine ⟨n, withSockets n ss, lacksOne huge, reached, accept_run_by_hand now add, by simp [lacksOne], ?_⟩
    obtain ⟨_, looked⟩ := StackEffect.add_tcp_refused (heapOf false _ plenty_grows).storage.tcpLayer
      (heapOf false _ plenty_grows).storage.tcpMemory (heapOf false _ plenty_grows).storage.tcpEntries sized add
    obtain ⟨more, grown, given, -⟩ := looked.took (owned_tcp_lawful plenty_grows) (owned_tcp_memory plenty_grows) sized
    obtain ⟨_, readNow, is⟩ := grown.storage.entries _ (table_as_ref _)
    cases Library.ok_inj ((table_as_ref _).symm.trans readNow)
    have short : ss.tcp.entries.written.len.val ≤ 2 := by
      have one_ : n.sockets.tcp.entries.written.slice.val.length = 1 := new.tcp
      change ss.tcp.entries.written.slice.val.length ≤ 2
      refine (congrArg (·.written.slice.val.length) given.entries).trans_le ((congrArg List.length is).trans_le ?_)
      rw [List.length_append, List.length_replicate, one_]
      exact Nat.add_le_add_left (Bool.toNat_le more) 1
    rintro (no | none_)
    · rcases no.gives rfl plenty_counts with less | many | many
      · exact lt_irrefl _ less
      · have := many.trans_le short; scalar_tac
      · have := many.trans short; scalar_tac
    · obtain ⟨_, again, still⟩ := TcpTop.names_left_spec (ownedTcp plenty).fictionet_layer_tcpmemoryMemoryInst ss.tcp.host
      cases Library.ok_inj (none_.symm.trans again)
      rw [(start.add_tcp_host add).2] at still
      exact nomatch still.mpr (is_.mp rfl)

end NetAccept
