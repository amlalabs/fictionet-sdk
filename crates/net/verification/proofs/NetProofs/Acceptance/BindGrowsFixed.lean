import NetProofs.Acceptance.HeapNetwork
import NetProofs.Acceptance.HeapWitness
import NetProofs.Top.BindAnswers
import NetProofs.Top.BindGrows

/-! # Where no memory comes later, `Full` needs no refusal

Without its premise that memory comes later, `NoQueuesOnHeap.gives` is false of the calls that run
(`full_without_request`): a network made for no UDP socket, on a heap that has nothing to give later, answers `Full`,
asks for nothing and has no row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

variable {A G D : Type} {acquire : Bool} {driver : device.Device D} {later : fictionet_net.iface.heap.Heap G A}
  {grows : Grows later} {n left : NetOf (heapOf acquire driver grows)}

/-- A table without rows has none for a socket. -/
private theorem none_added {dev : D} {m} {buffers : UdpBuffers} {answer next} (reached : PublicReached _ (NetCalls.stateOf n dev) m)
    (keeps : later.LATER = ok false) (none_ : n.sockets.udp.entries.written.len.val = 0)
    (added : sockets.SocketSet.add_udp (ownedTcp later) (ownedUdp acquire later) n.sockets buffers = ok (answer, next)) :
    answer = .Err () := by
  have laws := owned_udp_lawful acquire later
  have memory := owned_udp_memory grows acquire
  have table := udp_table_of reached
  obtain ⟨add, -⟩ := socketSet_add_udp_native_exact laws (table_lawful _ _) memory table added
  generalize next.udp = after at add
  cases add with
  | misfit | full => rfl
  | named _ _ sweep found =>
    obtain ⟨_, again, _, _, swept, -⟩ := udpSockets_sweep_leaving_table laws (table_lawful _ _) memory table
    cases Library.ok_inj (sweep.symm.trans again)
    obtain ⟨_, suits, -⟩ := udpSockets_free_row_picked laws swept (found.looked ((owned_udp_at_open acquire later).trans keeps))
    obtain ⟨_, counted, inside⟩ := suits.inside
    cases Library.ok_inj (swept.rowCount.symm.trans counted)
    exact absurd ((entries_length table).symm.trans none_) (Nat.ne_zero_of_lt inside)

/-- So every bind there that asks for a row answers `Full`, and asks the heap for nothing. -/
private theorem full_there {T : Type} {into : core.convert.Into T LocalEnd} {at_ : T} {buffers : UdpBuffers}
    {options : UdpOptions} {named : LocalEnd} {answer} (reached : Reached n)
    (fromNew : MadeByNew options.ip_options) (keeps : later.LATER = ok false)
    (none_ : n.sockets.udp.entries.written.len.val = 0) (fit : StackAccept.UdpBuffersFit buffers)
    (hops : options.hop_limit ≠ some 0#u8) (converted : into.into at_ = ok named) (port : named.port ≠ .Number 0#u16)
    (ran : nativeOpens.bindUdp (heapOf acquire driver grows) into n at_ buffers options = ok (answer, left)) :
    answer = .Err .Full ∧ left.sockets.udp.udp.rows.heap = n.sockets.udp.udp.rows.heap ∧
      left.sockets.udp.entries.written.len.val = 0 := by
  obtain ⟨dev, _, first, _⟩ := reached.live
  obtain ⟨_, again, calls, made⟩ := bind_udp (dev := dev) fromNew ran
  cases Library.ok_inj (again.symm.trans converted)
  generalize after : NetCalls.stateOf left dev = last at calls made
  have same : last.sockets = left.sockets := by rw [← after]; rfl
  cases made with
  | full next added =>
    obtain rfl : next = left.sockets := same
    obtain ⟨rows, heap⟩ := no_row keeps first added
    exact ⟨rfl, heap, (congrArg UScalar.val rows).trans none_⟩
  | invalid why => exact (why.elim (absurd fit) hops).elim
  | noPort asks => exact absurd (forStack_none.mp asks) port
  | refused _ _ _ added | taken _ _ _ added =>
    cases none_added first keeps none_ added

theorem full_without_request (right : NewNetworkMeets native.{1}) :
    CountsRefusals (shut counted) (·.2) ∧
      ∃ n left : NetOf (heapOf false (quiet (bareCaps 1500#usize)) (shut_grows counted_grows)), Reached n ∧
        nativeOpens.bindUdp _ ⟨ok⟩ n { address := none, port := .Number 7#u16 } defaultUdp StackAccept.newUdpOptions =
          ok (.Err .Full, left) ∧
        left.sockets.udp.udp.rows.heap.2 = n.sockets.udp.udp.rows.heap.2 ∧
        left.sockets.udp.entries.written.len.val = 0 := by
  refine ⟨shut_counts counted_counts, ?_⟩
  obtain ⟨n, new⟩ := unused right (shut_grows counted_grows) (0, 0) no_udp_good
  obtain ⟨⟨_, left⟩, ran⟩ := bind_udp_returns (into := ⟨ok⟩) (at_ := { address := none, port := .Number 7#u16 })
    (buffers := defaultUdp) (options := StackAccept.newUdpOptions) (fun _ next => ⟨next, rfl⟩) new.reached (.inl rfl) rfl
  obtain ⟨rfl, heap, rows⟩ :=
    full_there new.reached (.inl rfl) rfl new.udp (no_udp_good.taken.2.2.1 _ (List.mem_singleton_self _)) (by decide) rfl (by simp) ran
  exact ⟨n, left, new.reached, ran, congrArg (·.2) heap, rows⟩

end NetAccept
