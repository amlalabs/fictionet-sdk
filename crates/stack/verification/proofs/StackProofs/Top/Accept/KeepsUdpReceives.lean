import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsUdpRan
import StackProofs.Top.Accept.ProgramOfUdpFrame
import StackProofs.Top.Accept.ProgramOfUdpOne
import StackProofs.Top.Accept.UdpCallItems
import StackProofs.Top.Glue.PollNetTraceStepUdpRecv
import StackProofs.Top.Glue.PollNetTraceStepUdpRecvSlice

/-! # The step law for the RECEIVEs of a UDP socket

A RECEIVE takes the first datagram of one queue, and the ledger knows none that is shown there after it. A refused one
leaves every row as it reads.

Two of the calls of the step law, not a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {n : Nat} {m next : PublicModel p}
  {seen : List (PublicObservation p)} {items : List UdpItem} {g told : Program} {r : Records} {step : Step}
  {tcpNow : Nat} {now : p.UdpTable} {handle : sockets.UdpHandle}

/-- A RECEIVE that took the first datagram. -/
private theorem keeps_taken {slot : Usize} {row : Socket p.U p.P} {back : Option (Socket p.U p.P) → p.Rows}
    {rx' : Queue p.U p.P} {d : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    {call : PublicCall p before (before.withUdp (udpRowPut before.sockets.udp back { row with rx := rx' }))}
    (stands : StandsWith o s n before m g r) (saw : call.Saw m next seen) (shown : StepOf call step)
    (on : onUdpSocket (shownBy call) = true) (minted : handle.tag ≠ 0#u64)
    (head : UdpHeadFound p.udp before.sockets.udp handle slot row back d rest met pay)
    (popped : UdpHeadPopped p.udp row rx' rest met pay)
    (record : ∃ record, UdpRecvTaken p.udp before.sockets.udp handle record ∧ seen = record.seen)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (clock : TcpClock g step tcpNow) (taken : told = { g with next := put g.next handle {} }) :
    ProgramOf o s (before.withUdp (udpRowPut before.sockets.udp back { row with rx := rx' }))
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, rfl⟩ := record
  have is := items_of_ran read
  subst taken
  have table := stands.program.udpTable
  have old := table.at_ handle
  have write := (stands.reached.udp.carrier.rows.received p.storage.udpLayer head popped).write
  obtain ⟨-, entry, -, -, place, named⟩ := udp_selected_named minted head.rowOf
  have held : handle ∈ g.udps := (table.udps handle).mpr ⟨entry, named⟩
  have records : ∀ slot,
      boundAt slot (udpCalls (ordinaryIn (r.udpLog ++ items))) = boundAt slot (udpCalls (ordinaryIn r.udpLog)) ∧
        permittedAt slot (ordinaryIn (r.udpLog ++ items)) false = permittedAt slot (ordinaryIn r.udpLog) false :=
    fun slot => by
      rw [is]
      exact ⟨boundAt_append_call .., permittedAt_append_call ..⟩
  refine stands.keeps_udp saw shown on tells clock rfl (fun _ _ => by rw [is]; rfl) { Program.SameTcp.refl g with }
    (table.at_one (table.apart held) (fun _ _ _ => .rfl) ⟨_, named.2.1⟩ ?_
      (fun j was ne found => ⟨was, (write.other j fun is => ne (is ▸ place)).trans found, .refl _⟩)
      (fun h ne => ⟨.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [put, ne]⟩) (fun _ _ => rfl)
      table.udpOnce (fun slot _ => records slot) (by simp [Records.and])
      { old with
        socket := fun e named => { old.socket e named with }
        bound := fun held slot place => (records slot).1.trans (old.bound held slot place)
        permitted := fun held slot place => (old.permitted held slot place).trans (records slot).2.symm
        next := by simp [put]
        drafted := old.drafted.trans (by simp [Records.and]) }
      fun out => (out held).elim)
  rintro e here
  cases named.entry_at here
  exact ⟨table.udpRows _ _ here, .inl named.2.2⟩

theorem keepsProgram_udpRecv (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.recv p.udp before.sockets.udp handle = ok (answer, now)) :
    KeepsProgram o s (PublicCall.udpRecv (p := p) (before := before) handle minted answer now ran) := by
  rw [StackEffect.udp_view_recv] at ran
  intro n m next seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  have told_ := tells.2.1
  rw [shown.said] at told_
  have native := native_udp_recv_of_run p.storage.udpLayer
    (stands.reached.udp.carrier.rows.readable p.storage.udpLayer) ran
  have record := (saw.udp_record rfl rfl).resolve_right id
  cases answer with
  | Ok _ =>
    obtain ⟨_, _, _, _, _, _, _, _, head, popped, rfl, -, -⟩ := native
    exact keeps_taken stands saw shown rfl minted head popped record read tells clock told_.2.2.2
  | Err _ =>
    obtain ⟨_, rfl, rfl⟩ := record
    have entries : now.entries = before.sockets.udp.entries := by cases native <;> rfl
    obtain rfl := no_items read rfl
    exact stands.keeps_udp_told_nothing saw shown rfl tells clock rfl (fun _ _ => rfl) told_.2.2.1 entries
      (.of_same (native.same_rows p.storage.udpLayer).rowEq) (by simp)

theorem keepsProgram_udpRecvSlice (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError) (now : p.UdpTable)
    (filled : Slice U8)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.recv_slice p.udp before.sockets.udp handle out = ok (answer, now, filled)) :
    KeepsProgram o s
      (PublicCall.udpRecvSlice (p := p) (before := before) handle minted out answer now filled ran) := by
  rw [StackEffect.udp_view_recv_slice] at ran
  intro n m next seen g told r step items tcpNow stands saw ⟨_, _, valid, _, _, _⟩ reached ⟨shown, _⟩ read tells placed clock
  have told_ := tells.2.1
  rw [shown.said] at told_
  have native := native_udp_recv_slice_of_run p.storage.udpLayer
    (stands.reached.udp.carrier.rows.readable p.storage.udpLayer) ran
  have record := (saw.udp_record rfl rfl).resolve_right id
  cases answer with
  | Ok _ =>
    obtain ⟨_, _, _, _, _, _, _, _, head, popped, rfl, -, -⟩ := native
    exact keeps_taken stands saw shown rfl minted head popped record read tells clock told_.2.2.2
  | Err why =>
    obtain ⟨_, rfl, rfl⟩ := record
    obtain rfl := no_items read rfl
    have refused := fun entries queues => stands.keeps_udp_told_nothing saw shown rfl tells clock rfl (fun _ _ => rfl)
      told_.2.2.1 entries queues (by simp)
    cases why with
    | Truncated =>
      obtain ⟨_, _, _, _, _, _, _, _, head, _, rfl⟩ := native
      exact refused rfl (.of_same (UdpRowsExtEq.of_row_write_same p.storage.udpLayer.rows head.read head.access).rowEq)
    | InvalidHandle | WouldBlock =>
      exact refused (by cases native.2 <;> rfl) (.of_same (native.2.same_rows p.storage.udpLayer).rowEq)

#print axioms keepsProgram_udpRecv
#print axioms keepsProgram_udpRecvSlice

end StackAccept
