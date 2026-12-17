import StackProofs.Top.Glue.PollEntryPrefixPullRuns

/-! # How a UDP drain ends

`UdpSockets.pull_all` stops only after a pull that answers `Nothing`, and such a
pull finds the `send_error` slot empty and leaves it empty. So the drain never
leaves a SEND error owed, and `pull_transports` calls no drain only when none is
owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O UM UE U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- A pull that answers `Nothing` found no SEND error owed and leaves none. -/
theorem udp_pull_nothing_no_error (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64}
    (run : (udpLayerTakes mem).pull u now = ok (.Nothing, u')) :
    u.send_error = none ∧ u'.send_error = none := by
  dsimp only [udpLayerTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at run
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull at run
  cases free : u.send_error with
  | some why =>
    simp only [free] at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases (Library.ok_pair_inj run).1
  | none =>
    refine ⟨rfl, ?_⟩
    simp only [free] at run
    obtain ⟨⟨s1, chosen⟩, select, run⟩ := Library.bind_ok_inv run
    have free1 : s1.send_error = none := by
      split at select
      · obtain ⟨_, _, select⟩ := Library.bind_ok_inv select
        cases (Library.ok_pair_inj select).1; exact free
      · obtain ⟨⟨_, s2⟩, deferred, select⟩ := Library.bind_ok_inv select
        cases (Library.ok_pair_inj select).1
        unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred at deferred
        split at deferred
        · obtain ⟨s3, clear, deferred⟩ := Library.bind_ok_inv deferred
          obtain ⟨_, _, deferred⟩ := Library.bind_ok_inv deferred
          cases (Library.ok_pair_inj deferred).2
          unfold fictionet_layer_udp.Udp.clear_deferred at clear
          obtain ⟨_, _, clear⟩ := Library.bind_ok_inv clear
          obtain ⟨_, _, clear⟩ := Library.bind_ok_inv clear
          rw [← Library.ok_inj clear]; exact free
        · obtain ⟨_, _, deferred⟩ := Library.bind_ok_inv deferred
          cases (Library.ok_pair_inj deferred).2; exact free
    cases chosen with
    | none => cases (Library.ok_pair_inj run).2; exact free1
    | some i =>
      obtain ⟨head, _, run⟩ := Library.bind_ok_inv run
      cases head with
      | none => cases (Library.ok_pair_inj run).2; exact free1
      | some m =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · cases (Library.ok_pair_inj run).2; exact free1
        · generalize answer : fictionet_core.layer.Pulled.Nothing = p at run
          cases UdpLayerSim.unsendable_to_run mem run with
          | deferred _ wait =>
            unfold fictionet_layer_udp.Udp.deferred_chosen at wait
            obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
            split at wait
            · obtain ⟨⟨_, _⟩, _, wait⟩ := Library.bind_ok_inv wait
              obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
              obtain ⟨_, _, wait⟩ := Library.bind_ok_inv wait
              split at wait <;> (cases Library.ok_inj wait; exact free1)
            · cases Library.ok_inj wait; exact free1
          | checked _ drop _ =>
            cases drop with
            | kept => exact free1
            | dropped _ => simp [UdpLayerSim.answerOf] at answer; split at answer <;> cases answer

private theorem pull_once_false (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {now : U64}
    (run : sockets.udp.pull_once mem u now = ok (false, u')) :
    (udpLayerTakes mem).pull u now = ok (.Nothing, u') := by
  unfold sockets.udp.pull_once at run
  obtain ⟨⟨p, u1⟩, native, run⟩ := Library.bind_ok_inv run
  cases p with
  | Nothing => cases (Library.ok_pair_inj run).2; exact native
  | _ => cases (Library.ok_pair_inj run).1

/-- The UDP state in the result of the loop over several rows. -/
private abbrev headsResult {E : Type}
    (res : U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
      Option fictionet_interface_datagrams.SendRefusal × Usize × Array U8 32#usize × U64 × U64 ×
      fictionet_layer_udp.BootstrapMode UM × Option fictionet_interface_datagrams.TooBig × E) :
    fictionet_layer_udp.Udp UM U P Rows Addr :=
  let (_, rows, turn, chosen, source4, source6, addresses, size4_max, size6_max, send_error,
    send_error_at, ephemeral_key, ephemeral_binds, deferred_at, bootstrap, too_big, _) := res
  { rows, turn, chosen, source4, source6, addresses, size4_max, size6_max, send_error,
    send_error_at, ephemeral_key, ephemeral_binds, deferred_at, bootstrap, too_big }

/-- What a drain loop has shown about its result. -/
private abbrev EndsIdle (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) (now : U64)
    (out : fictionet_layer_udp.Udp UM U P Rows Addr) : Prop :=
  ∃ u, (udpLayerTakes mem).pull u now = ok (.Nothing, out)

/-- One loop of `pull_single`, by the induction principle of its fixed point. -/
local macro "single_loop_ends" induct:term : tactic => `(tactic| (
  refine ($induct) ?_ ?_
  · exact Loop.answers_admissible1 _
  · intro loop ih u u' run
    obtain ⟨⟨b, u1⟩, once, run⟩ := Library.bind_ok_inv run
    cases b with
    | false => cases Library.ok_inj run; exact ⟨u, pull_once_false _ once⟩
    | true => exact ih u1 u' run))

/-- The last pull of a drain answers `Nothing`. -/
theorem udp_pull_all_last (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s out : sockets.udp.UdpSockets UM UE U P Rows Addr} {now : U64}
    (run : sockets.udp.UdpSockets.pull_all udp s now = ok out) :
    ∃ u, (udpLayerTakes udp.fictionet_layer_udpmemoryMemoryInst).pull u now = ok (.Nothing, out.udp) := by
  have loop0 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop0 udp u now = ok u' →
      EndsIdle udp.fictionet_layer_udpmemoryMemoryInst now u' := by
    single_loop_ends (sockets.udp.UdpSockets.pull_single_loop0.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → EndsIdle _ now u'))
  have loop1 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop1 udp u now = ok u' →
      EndsIdle udp.fictionet_layer_udpmemoryMemoryInst now u' := by
    single_loop_ends (sockets.udp.UdpSockets.pull_single_loop1.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → EndsIdle _ now u'))
  have loop2 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop2 udp u now = ok u' →
      EndsIdle udp.fictionet_layer_udpmemoryMemoryInst now u' := by
    single_loop_ends (sockets.udp.UdpSockets.pull_single_loop2.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → EndsIdle _ now u'))
  have loop3 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop3 udp u now = ok u' →
      EndsIdle udp.fictionet_layer_udpmemoryMemoryInst now u' := by
    single_loop_ends (sockets.udp.UdpSockets.pull_single_loop3.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → EndsIdle _ now u'))
  have loop4 : ∀ u u', sockets.udp.UdpSockets.pull_single_loop4 udp u now = ok u' →
      EndsIdle udp.fictionet_layer_udpmemoryMemoryInst now u' := by
    single_loop_ends (sockets.udp.UdpSockets.pull_single_loop4.fixpoint_induct udp now
      (motive := fun loop => ∀ u u', loop u = ok u' → EndsIdle _ now u'))
  unfold sockets.udp.UdpSockets.pull_all at run
  obtain ⟨_, count, run⟩ := Library.bind_ok_inv run
  split at run
  · rename_i single; subst single
    unfold sockets.udp.UdpSockets.pull_single at run
    cases owed : s.udp.send_error with
    | some _ =>
      simp only [owed, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; exact loop4 _ _ drain
    | none =>
      simp only [owed, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at run
      by_cases clear : s.udp.deferred_at = core.num.U64.MAX
      · simp only [clear, ↓reduceIte] at run
        obtain ⟨place, row, run⟩ := Library.bind_ok_inv run
        cases place with
        | none => obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; exact loop0 _ _ drain
        | some sock =>
          obtain ⟨front, head, run⟩ := Library.bind_ok_inv run
          cases front with
          | none => obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; exact loop1 _ _ drain
          | some m =>
            obtain ⟨b, sendable, run⟩ := Library.bind_ok_inv run
            cases b with
            | true =>
              cases Library.ok_inj run
              exact ⟨s.udp, UdpLayerSim.pull_sendable_single _ s.udp now sock m count row head owed clear sendable⟩
            | false => obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; exact loop2 _ _ drain
      · simp only [clear, ↓reduceIte] at run
        obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run; cases Library.ok_inj run; exact loop3 _ _ drain
  · unfold sockets.udp.UdpSockets.pull_heads at run
    have heads : ∀ st res, sockets.udp.UdpSockets.pull_heads_loop udp st now = ok res →
        EndsIdle udp.fictionet_layer_udpmemoryMemoryInst now (headsResult res) := by
      apply sockets.udp.UdpSockets.pull_heads_loop.fixpoint_induct udp now
        (motive := fun loop => ∀ st res, loop st = ok res →
          EndsIdle udp.fictionet_layer_udpmemoryMemoryInst now (headsResult res))
      · exact Loop.answers_admissible1 _
      · intro loop ih st res run
        obtain ⟨⟨b, u1⟩, once, run⟩ := Library.bind_ok_inv run
        cases b with
        | true => exact ih { st with udp := u1 } res run
        | false =>
          change (if u1.turn = st.udp.turn then _ else _) = ok res at run
          split at run
          · cases Library.ok_inj run; exact ⟨st.udp, pull_once_false _ once⟩
          · exact ih { st with udp := u1 } res run
    obtain ⟨res, drain, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact heads s res drain

/-- No SEND error is owed after a transport pull, and one that leaves the UDP
sockets alone found none owed. -/
theorem socket_pull_transports_no_error
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before after : Socks} {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    after.udp.udp.send_error = none ∧
    (after.udp_quiet = true → before.udp.udp.send_error = none) := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨quiet, waits, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    have free : before.udp.udp.send_error = none := by
      cases owed : before.udp.udp.send_error with
      | none => rfl
      | some _ => simp [owed, core.option.Option.is_none] at waits
    cases Library.ok_inj run
    exact ⟨free, fun _ => free⟩
  | false =>
    obtain ⟨_, drain, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨_, last⟩ := udp_pull_all_last udp drain
    exact ⟨(udp_pull_nothing_no_error _ last).2, fun h => by cases h⟩

#print axioms udp_pull_nothing_no_error
#print axioms udp_pull_all_last
#print axioms socket_pull_transports_no_error

end StackGlue.Poll
