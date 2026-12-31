import LayerTcpAcceptance.StackCalls
import RfcFormTcpR3Fixtures
import LayerTcpAcceptance.SettleAnswersWrong

/-! # Wrong functions that `StackCalls` refuses

On a new host without a place: a CLOSE by place that is always taken, a write that takes octets, a read that
gives one, a place said to be in LISTEN, a place said to have its SYN acknowledged, a host always in use, one
with no name left, one that always waits, a wake that is not the wake, and a lesson no ICMP error taught. On
written-out logs: a write that takes fewer octets than fit, octets ready that are not given, a wrong state, a
SYN said to be acknowledged before the handshake is done or not after it, a host with a reset to send that is
not in use, and one that gave its last name.
`the_reads_can_be_met` shows that the right answers meet the rules. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop
open fictionet_interface_streams.tcp (TcpError TcpName)

set_option autoImplicit false

namespace TcpLayerAcceptance

/-! ## On a new host -/

/-- What `StackCalls` says of the new host without a place. -/
private theorem of_new_host {fns : Fns} (claim : StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall fns) :
    ∃ Rel, ReadsOk topMem (fns topMem) (tcpTakes topMem) topInit topHost [] ∧
      PlaceCallsOk topMem (fns topMem) (tcpTakes topMem) topInit Rel topHost [] [] ∧
      BelowOk topMem (fns topMem) (tcpTakes topMem) topInit Rel topHost [] [] := by
  obtain ⟨Rel, starts, meets⟩ := claim topMem top_laws top_counts
  obtain ⟨o, given, start⟩ := starts topInit
  have start := start topHost (Library.ok_inj (given.symm.trans top_starts))
  obtain ⟨-, said⟩ := (meets topMemoryOf topInit).2 topHost [] [] start
  exact ⟨Rel topInit, said⟩

/-- No name is held before the first call. -/
private theorem held_nil {nm : Nat} : ¬ NameHeld [] nm := fun ⟨⟨_, inside, _⟩, _⟩ => nomatch inside

private theorem given_nil {nm : Nat} : ¬ NameGiven [] nm := fun ⟨_, inside, _⟩ => nomatch inside

/-- `Tcp::close_at` that says a CLOSE was taken, whatever the place. -/
def closesAll : Fns := fun mem => { stackFns mem with closeAt := fun s _ _ => ok (some (.Ok ()), s) }

theorem closes_all_refused : ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall closesAll := by
  intro claim
  obtain ⟨Rel, -, ⟨close, -⟩, -⟩ := of_new_host claim
  obtain ⟨o, s', who, run, -, -, right⟩ := close 0#u64 0#usize
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj run)
  obtain ⟨cs, reads⟩ := reads_nil topMem topInit
  cases (right cs reads).1 held_nil

/-- `Tcp::write_send_at` that says it took everything, whatever the place. -/
def takesAll : Fns := fun mem => { stackFns mem with writeAt := fun s _ _ data => ok (.Ok (Slice.len data), s) }

theorem takes_all_refused : ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall takesAll := by
  intro claim
  obtain ⟨Rel, -, ⟨-, -, write, -⟩, -⟩ := of_new_host claim
  obtain ⟨o, s', run, free, -⟩ := write 0#u64 0#usize (Slice.new U8)
  obtain ⟨-, why, refused⟩ := free fun _ _ => held_nil
  cases (Prod.mk.inj (Library.ok_inj run)).1.trans refused

/-- `Tcp::read_recv_at` that gives one octet, whatever the place. -/
def givesOne : Fns := fun mem =>
  { stackFns mem with readAt := fun s _ _ out => ok (.Ok (1#usize, false), s, out) }

theorem gives_one_refused : ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall givesOne := by
  intro claim
  obtain ⟨Rel, -, ⟨-, -, -, read⟩, -⟩ := of_new_host claim
  obtain ⟨o, s', out', run, -, free, -⟩ := read 0#u64 0#usize (Slice.new U8)
  cases (Prod.mk.inj (Library.ok_inj run)).1.trans (free fun _ _ => held_nil).2.1

/-- `Tcp::row_state` that names LISTEN for every place. -/
def listensEverywhere : Fns := fun mem =>
  { stackFns mem with
    places := fun s slot => do
      let r ← (stackFns mem).places s slot
      ok { r with state := some .Listen } }

theorem listens_everywhere_refused : ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall listensEverywhere := by
  intro claim
  obtain ⟨Rel, ⟨-, places, -⟩, -⟩ := of_new_host claim
  obtain ⟨r, run, free, -⟩ := places 0#usize
  obtain ⟨r₀, -, run⟩ := Library.bind_ok_inv run
  have nothing := free fun nm given => absurd given given_nil
  rw [← Library.ok_inj run] at nothing
  cases congrArg PlaceReads.state nothing

/-- `Tcp::row_syn_acknowledged` that says yes for every place: `accept` would hand over a row whose handshake is
not done. -/
def acknowledgedEverywhere : Fns := fun mem =>
  { stackFns mem with
    places := fun s slot => do
      let r ← (stackFns mem).places s slot
      ok { r with synAcknowledged := true } }

theorem acknowledged_everywhere_refused :
    ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall acknowledgedEverywhere := by
  intro claim
  obtain ⟨Rel, ⟨-, places, -⟩, -⟩ := of_new_host claim
  obtain ⟨r, run, free, -⟩ := places 0#usize
  obtain ⟨r₀, -, run⟩ := Library.bind_ok_inv run
  have nothing := free fun nm given => absurd given given_nil
  rw [← Library.ok_inj run] at nothing
  cases congrArg PlaceReads.synAcknowledged nothing

/-- `Tcp::in_use` that always says yes: no new host could be given to the stack. -/
def alwaysInUse : Fns := fun mem => { stackFns mem with inUse := fun _ => ok true }

theorem always_in_use_refused : ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall alwaysInUse := by
  intro claim
  obtain ⟨Rel, ⟨-, -, ⟨said, run, use⟩, -⟩, -⟩ := of_new_host claim
  obtain ⟨cs, reads⟩ := reads_nil topMem topInit
  rcases (use cs reads).2 (Library.ok_inj run).symm with keeps | ⟨nm, given, -⟩
  · rcases keeps with ⟨owed, none_, some_⟩ | ⟨slot, nm, inside, -⟩ | ⟨nm, last, held, -⟩
    · obtain rfl : owed = OwedState.empty := (Option.some.inj none_).symm
      exact some_.elim (fun more => more rfl) fun more => more rfl
    · cases inside
    · exact held_nil held
  · exact given_nil given

/-- `Tcp::names_left` that always says no: the stack could never accept. -/
def noNameLeft : Fns := fun mem => { stackFns mem with namesLeft := fun _ => ok false }

theorem no_name_left_refused : ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall noNameLeft := by
  intro claim
  obtain ⟨Rel, ⟨-, -, -, ⟨said, run, left⟩, -⟩, -⟩ := of_new_host claim
  exact Bool.false_ne_true ((Library.ok_inj run).trans (left.mpr fun ⟨_, inside, _⟩ => nomatch inside))

/-- `Tcp::waits_below` that always says yes: the stack would never rest. -/
def alwaysWaits : Fns := fun mem => { stackFns mem with waitsBelow := fun _ => ok true }

theorem always_waits_refused : ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall alwaysWaits := by
  intro claim
  obtain ⟨Rel, ⟨-, -, -, -, -, ⟨said, s₁, -, -, -, over⟩, -⟩, -⟩ := of_new_host claim
  cases Library.ok_inj over

/-- `Tcp::single_row_idle_wake` that names the time 1. -/
def wakesAtOne : Fns := fun mem => { stackFns mem with idleWake := fun _ => ok 1#u64 }

theorem wakes_at_one_refused : ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall wakesAtOne := by
  intro claim
  obtain ⟨Rel, ⟨-, -, -, -, ⟨w, run, wake⟩, -⟩, -⟩ := of_new_host claim
  obtain rfl := Library.ok_inj run
  exact absurd (Library.ok_inj (topHost_wake_far.symm.trans (wake (by decide)))) (by decide +kernel)

/-- `Tcp::learned` that always tells the lesson `t`. -/
def alwaysTells (t : fictionet_interface_datagrams.TooBig) : Fns := fun mem =>
  { stackFns mem with learned := fun s => ok (some t, s) }

theorem always_tells_refused (t : fictionet_interface_datagrams.TooBig) :
    ¬ StackCalls tcpTakes Tcp.settle Tcp.refit inPlaceCall (alwaysTells t) := by
  intro claim
  obtain ⟨Rel, -, -, -, -, ⟨o, s', run, -, clear, -⟩, -⟩ := of_new_host claim
  cases Library.ok_inj clear

/-! ## On written-out logs -/

section Logs

open TcpAuditR3Witnesses

/-- A connection that took the octets 65 and 66 and acknowledged them; no RECEIVE yet. -/
private def twoIn : List (Entry Unit) :=
  [.user 0 (.openActive (some addr1) false none), .sent openSyn sMore, .received peerSynAck rMore,
    .sent synAckAck sMore, .received (mkRx 15 5001 1001 fAck 5001 (data := [65, 66])) rMore,
    .sent (mkTx 16 1001 5003 fAck) sMore]

private theorem two_ready : ready agreed twoIn = 2 := by decide +kernel
private theorem established : stateNow agreed twoIn .connected = some .Established := by
  have synced : phase agreed (proj twoIn) = .synchronized := by decide +kernel
  have noFin : peerFinSeq agreed (proj twoIn) = none := by decide +kernel
  have noOwn : (ourFinSeq (proj twoIn)).isSome = false := by decide +kernel
  have noClose : activeClose agreed (proj twoIn) = false := by decide +kernel
  simp [stateNow, connState, synced, timeWait, closing, lastAck, finWait2, noFin, noOwn, noClose]
private theorem open_ : twoIn.any Entry.closeCall = false := by decide +kernel
private theorem none_unacked : unacked agreed twoIn = 0 := by decide +kernel
private theorem none_acked : ackedStreamOffset agreed (proj twoIn) = 0 := by decide +kernel
private theorem none_given : (receivedStream twoIn).length = 0 := by decide +kernel
private theorem accepted : acceptedBytes agreed (proj twoIn) = [(0, 65), (1, 66)] := by decide +kernel

/-- The rules can be met: the log of a connection in ESTABLISHED with the octets 65 and 66 ready. -/
theorem the_reads_can_be_met :
    stateNow agreed twoIn .connected = some .Established ∧
    ReadyOctets agreed twoIn [65#u8, 66#u8] ∧ MaySend agreed twoIn .connected ∧
    WriteAnswer 512 agreed twoIn 10 (.Ok 10#usize) .connected ∧
    WriteAnswer 5 agreed twoIn 10 (.Ok 5#usize) .connected := by
  refine ⟨established, ⟨two_ready.symm, ?_⟩, ⟨.inl established, open_⟩, ?_, ?_⟩
  · rw [none_given, accepted]
    decide +kernel
  all_goals
    simp only [WriteAnswer, open_, none_unacked]
    exact .inl ⟨_, rfl, by decide⟩

/-- A write that takes fewer octets than fit, or refuses for want of room. -/
theorem short_write_refused :
    ¬ WriteAnswer 512 agreed twoIn 10 (.Ok 9#usize) .connected ∧
    ∀ why, ¬ WriteAnswer 512 agreed twoIn 10 (.Err why) .connected := by
  simp only [WriteAnswer, open_, none_unacked, none_acked]
  refine ⟨?_, fun why => ?_⟩ <;> rintro (⟨n, same, count⟩ | ⟨same, spent⟩)
  · cases same; exact absurd count (by decide)
  · cases same
  · cases same
  · exact absurd spent (by decide)

/-- Octets ready that are not given, or another octet. -/
theorem wrong_octets_refused :
    ¬ ReadyOctets agreed twoIn [65#u8] ∧ ¬ ReadyOctets agreed twoIn [65#u8, 67#u8] := by
  refine ⟨fun said => absurd (said.1.trans two_ready) (by decide), fun said => ?_⟩
  have second := said.2 1 (by decide)
  rw [none_given, accepted] at second
  exact absurd second (by decide +kernel)

/-- Any other state than ESTABLISHED. -/
theorem wrong_state_refused : stateNow agreed twoIn .connected ≠ some .CloseWait := by
  rw [established]; exact nofun

/-- A SYN said to be acknowledged when only the SYN has gone: the handshake is not done. -/
theorem early_acknowledged_refused (buffer : Nat) (r : PlaceReads) (said : r.synAcknowledged = true) :
    ¬ r.Say buffer agreed (twoIn.take 2) .connected := fun say =>
  absurd (say.2.2.2.2.2.2.mp said).2 (by decide +kernel)

/-- A SYN said not to be acknowledged after the handshake is done. -/
theorem late_unacknowledged_refused (buffer : Nat) (r : PlaceReads) (said : r.synAcknowledged = false) :
    ¬ r.Say buffer agreed twoIn .connected := fun say =>
  Bool.false_ne_true (said.symm.trans (say.2.2.2.2.2.2.mpr ⟨rfl, by decide +kernel⟩))

end Logs

/-- A host with a reset to send that is not in use. -/
theorem unused_with_a_reset_refused (cs : Nat → List (Inc Msg)) (t : Nat) (a : Arriving) (reply : Segment)
    (octets : Bytes) : ¬ InUseOk cs [.base (.closedOwe t a reply octets)] false := by
  intro said
  refine Bool.false_ne_true (said.1 (.inl ⟨_, rfl, .inl ?_⟩))
  exact List.cons_ne_nil _ _

/-! ## Who waits for a next hop -/

def anOpen : Tagged Msg :=
  ⟨some R3Witnesses.p2, some (.active 12346 R3Witnesses.p2.remoteSocket),
    .entry (.user 2 (.openActive (some R3Witnesses.p2.localSocket.address) false none))⟩

/-- The connection 2 was opened, and its <SYN> waits for the next hop 7. -/
private def itWaits : List TcpSettleEv :=
  [.base (.host (.conn 2 anOpen)), .base (.resolution (.waiting 7 (some 2)))]

def itsLog : Inc Msg := ⟨⟨.fresh, exWireAgreed, [], [anOpen.ev]⟩, R3Witnesses.p2⟩

/-- It waits by the rule; so a host that tells no connection of the failure is refused, and one that tells
it is not. -/
theorem nobody_told_refused :
    ¬ ToldOk (fun _ => [itsLog]) itWaits 7 [] ∧ Waiting (fun _ => [itsLog]) itWaits 2 7 := by
  have holds : (recordAt (fun _ => [itsLog]) [HostEv.conn 2 anOpen] 2).tcbs.isEmpty = false := by
    decide +kernel
  have waits : Waiting (fun _ => [itsLog]) itWaits 2 7 := by
    refine ⟨[.host (.conn 2 anOpen)], [], rfl, ?_, ?_, ?_, fun mid rest split => ?_⟩
    · exact fun _ inside => List.not_mem_nil inside
    · exact fun _ inside => List.not_mem_nil inside
    · exact fun _ _ _ inside => absurd inside List.not_mem_nil
    · obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp split.symm
      intro none_
      change (recordAt (fun _ => [itsLog]) [HostEv.conn 2 anOpen] 2).tcbs = [] at none_
      rw [none_] at holds
      cases holds
  have reports : reportsOn tcpEndpointConfig (entries itsLog.log) = true := by decide +kernel
  exact ⟨fun ok => List.not_mem_nil (ok 2 itsLog waits rfl reports), waits⟩

/-- After an OPEN that got the last name, none is left. -/
theorem last_name_given_refused : ¬ NamesLeft [.base (.host (.conn (2 ^ 64 - 1) anOpen))] :=
  fun left => left ⟨2 ^ 64 - 1, by decide +kernel, by decide⟩

/-- One port for every draw. -/
theorem one_port_refused (port : U16) : ¬ EphemeralPort fun _ => ok port := by
  intro drawn
  obtain ⟨p, same, first⟩ := drawn 0#u32
  obtain ⟨q, same', second⟩ := drawn 1#u32
  obtain rfl := (Library.ok_inj same).symm.trans (Library.ok_inj same')
  rw [first] at second
  exact absurd second (by decide)

end TcpLayerAcceptance
