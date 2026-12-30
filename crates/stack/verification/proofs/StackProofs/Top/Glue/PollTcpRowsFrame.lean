import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollTcpRoomsEnded
import TcpLayer.Top.Join.SettleOthers

/-! # The frame of a poll over the rows and the entries of the TCP table

`TcpRowsFrame tcp start Q`: `Q` holds of a table after a phase of a poll at `start` and after a settlement, if it held
before. Then a poll keeps it (`TcpRowsFrame.polled`), and so does `free_if_settled`, which ends a call on a socket that
its program gives back. Two uses: a poll keeps the number of rows (`TcpTablePolled.rows`), and the initial numbers that it
chooses are the clock's from its time on (`TcpTablePolled.chosen`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines (callTime)
open Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopJoin (RunsKept)
open TcpTop (Counted NumbersFrom)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two : sockets.tcp.TcpSockets TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The settlement of a row: its entry stays where TCP kept the row, and is made free where TCP let it go. -/
def TcpEntrySettled (tcp : sockets.TcpMemory TM TE B G C O) (at_ : Usize) (one two : TcpSocks) : Prop :=
  ∃ did, fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ = ok (did, two.host) ∧
    (did = false ∧ two.entries = one.entries ∨
      did = true ∧ ∃ es back, tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back) ∧
        two.entries = back (es.set_opt at_ (es[at_]?.map fun e => { e with state := .Free })))

structure TcpRowsFrame (tcp : sockets.TcpMemory TM TE B G C O) (start : Nat) (Q : TcpSocks → Prop) : Prop where
  /-- A phase of a poll: each row is held as it was, no receive ring starts later, a number that is new is the clock's
  from `start` on, and each entry has the state, the tag and the count it had. -/
  phase : ∀ {a b : TcpSocks}, RunsKept tcp.fictionet_layer_tcpmemoryMemoryInst a.host b.host →
    (Counted tcp.fictionet_layer_tcpmemoryMemoryInst a.host →
      NumbersFrom tcp.fictionet_layer_tcpmemoryMemoryInst start a.host b.host) →
    TcpEntriesMetaEq tcp a b → Q a → Q b
  settled : ∀ {a b : TcpSocks} {at_ : Usize}, TcpEntrySettled tcp at_ a b → Q a → Q b

theorem TcpEntriesMetaEq.of_entries (entries : two.entries = one.entries) : TcpEntriesMetaEq tcp one two := by
  unfold TcpEntriesMetaEq
  rw [entries]
  exact TcpEntriesMetaEq.refl tcp one

/-- What the end of a poll does to the TCP table: it leaves the host and what names an entry, or it
runs `settle_pending` on a table with both as they were. -/
private theorem finish_egress_poll_tcp (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) :
    (after.tcp.host = ss.tcp.host ∧ TcpEntriesMetaEq tcp ss.tcp after.tcp) ∨
      ∃ from_ : sockets.tcp.TcpSockets TM TE B G C O, from_.host = ss.tcp.host ∧ TcpEntriesMetaEq tcp ss.tcp from_ ∧
        ∃ reported, sockets.tcp.TcpSockets.settle_pending tcp from_ = ok (reported, after.tcp) := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : ss.tcp.touched with
  | false =>
    simp only [touched, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact .inl ⟨rfl, .refl tcp _⟩
  | true =>
    simp only [touched, ↓reduceIte] at run
    obtain ⟨⟨_, _, _⟩, marks, run⟩ := Library.bind_ok_inv run
    have rooms := roomsEnded_metaEq tcpEntries (StackEffect.rooms_ended marks)
    simp only [uncurry_apply_pair] at run
    cases pending : ss.tcp.pending with
    | false =>
      simp only [pending, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl⟩ := run
      exact .inl ⟨rfl, rooms⟩
    | true =>
      simp only [pending, ↓reduceIte] at run
      obtain ⟨⟨reported, _⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      refine .inr ⟨_, ?_, ?_, reported, settle⟩ <;> [rfl; exact rooms]

section

variable {start : Nat} {Q : sockets.tcp.TcpSockets TM TE B G C O → Prop} (frame : TcpRowsFrame tcp start Q)
include frame

private theorem TcpRowsFrame.same (host : two.host = one.host) (entries : two.entries = one.entries) (holds : Q one) :
    Q two :=
  frame.phase (.of_rows (congrArg _ host)) (fun _ => host ▸ .refl _) (.of_entries entries) holds

private theorem TcpRowsFrame.walk {rows i : Usize} (walk : StackEffect.Swept tcp rows i one two) (holds : Q one) :
    Q two := by
  induction walk with
  | over => exact holds
  | stays _ _ _ _ ih => exact ih holds
  | owes _ _ _ settle _ ih => exact ih (frame.settled ⟨_, settle, .inl ⟨rfl, rfl⟩⟩ holds)
  | frees _ _ _ settle lent _ ih => exact ih (frame.settled ⟨_, settle, .inr ⟨rfl, _, _, lent, rfl⟩⟩ holds)

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include laws tcpEntries

private theorem TcpRowsFrame.pull_reports {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp one now = ok (pulled, two)) (holds : Q one) : Q two :=
  frame.phase (tcp_pull_reports_numbered laws run) ((tcp_pull_reports_to_run tcp run).1.chosen laws)
    (tcpSockets_pull_reports_metaEq tcpEntries run).2.2 holds

theorem TcpRowsFrame.free_if_settled {slot : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp one slot = ok two) (holds : Q one) : Q two := by
  obtain ⟨_, _, _, _, pull, settle, last⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp run
  refine frame.settled (at_ := slot) ?_ (frame.pull_reports laws tcpEntries pull holds)
  rcases last with ⟨rfl, rfl⟩ | ⟨rfl, _, _, lent, rfl⟩
  · exact ⟨_, settle, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, settle, .inr ⟨rfl, _, _, lent, rfl⟩⟩

omit frame in
theorem TcpRowsFrame.polled {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (frame : TcpRowsFrame tcp (callTime reads) Q) (moved : TcpTablePolled tcp udp reads one after) (holds : Q one) : Q after.tcp := by
  cases moved with
  | polled kept => exact frame.phase (kept.numbers laws) (kept.chosen laws) kept.entries holds
  | swept kept sweep same_ =>
    rw [same_]
    have holds := frame.phase (kept.numbers laws) (kept.chosen laws) kept.entries holds
    rcases finish_egress_poll_tcp tcpEntries sweep with ⟨host, entries⟩ | ⟨_, host, entries, _, settle⟩
    · exact frame.phase (.of_rows (congrArg _ host)) (fun _ => host ▸ .refl _) entries holds
    · obtain ⟨_, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp settle
      obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
      have holds := frame.walk walk (frame.pull_reports laws tcpEntries pull
        (frame.phase (.of_rows (congrArg _ host)) (fun _ => host ▸ .refl _) entries holds))
      rcases last with ⟨_, is⟩ | ⟨_, _, _, _, is⟩ | ⟨_, _, is⟩ <;> exact frame.same (by rw [is]) (by rw [is]) holds

end

/-- A poll keeps the number of rows. -/
theorem TcpTablePolled.rows {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (moved : TcpTablePolled tcp udp reads one after)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) :
    sockets.tcp.TcpSockets.rows tcp after.tcp = sockets.tcp.TcpSockets.rows tcp one := by
  have frame : TcpRowsFrame tcp (callTime reads) fun two => sockets.tcp.TcpSockets.rows tcp two = sockets.tcp.TcpSockets.rows tcp one :=
    { phase := fun held _ _ same => by
        rw [StackEffect.tcpSockets_rows_eq] at same ⊢
        exact held.count.trans same
      settled := fun ⟨_, settle, _⟩ same => by
        rw [StackEffect.tcpSockets_rows_eq] at same ⊢
        exact (TcpTop.settle_others laws settle).count.trans same }
  exact frame.polled laws tcpEntries moved rfl

/-- The initial numbers that a poll chooses are the clock's from its time on. -/
theorem TcpTablePolled.chosen {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (moved : TcpTablePolled tcp udp reads one after)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
    (counted : Counted tcp.fictionet_layer_tcpmemoryMemoryInst one.host) :
    NumbersFrom tcp.fictionet_layer_tcpmemoryMemoryInst (callTime reads) one.host after.tcp.host := by
  have frame : TcpRowsFrame tcp (callTime reads) fun two =>
      NumbersFrom tcp.fictionet_layer_tcpmemoryMemoryInst (callTime reads) one.host two.host :=
    { phase := fun _ chosen _ before => before.trans (chosen (before.counted counted))
      settled := fun ⟨_, settle, _⟩ before => before.trans (.of_settle laws settle) }
  exact frame.polled laws tcpEntries moved (.refl _)

#print axioms TcpRowsFrame.polled
#print axioms TcpTablePolled.rows
#print axioms TcpTablePolled.chosen

end StackGlue.Poll
