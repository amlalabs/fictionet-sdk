import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Lemmas.TcpSettledRows
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollTcpEnded

/-! # The frame of a poll over the rows and the entries of the TCP table

`TcpRowsFrame tcp start Q`: `Q` holds of a table after a phase of a poll at `start` and after a settlement, if it held
before. Then a poll keeps it (`TcpRowsFrame.polled`), and so does `free_if_settled`, which ends a call on a socket that
its program gives back: both are such phases and then settlements (`TcpRowsSettled`). Two uses: a poll keeps the number of
rows (`TcpTablePolled.rows`), and the initial numbers that it chooses are the clock's from its time on
(`TcpTablePolled.chosen`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines (callTime)
open Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open StackEffect (TcpSettled)
open TcpLayerTopJoin (RunsKept)
open StackEffect.StorageSliceVec (TcpMemoryLaws)
open TcpTop (Counted NumbersFrom)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two : sockets.tcp.TcpSockets TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

variable (tcp) in
/-- The settlement of a row: its entry stays where TCP kept the row, and is made free where TCP let it go. -/
def TcpEntrySettled (at_ : Usize) (one two : TcpSocks) : Prop :=
  ∃ did, TcpSettled tcp one.host at_ did two.host ∧
    (did = false ∧ two.entries = one.entries ∨
      did = true ∧ ∃ es back, tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back) ∧
        two.entries = back (es.set_opt at_ (es[at_]?.map fun e => { e with state := .Free })))

variable (tcp) in
/-- What a poll at `start` does to the rows and the entries, in order: phases that hold each row as it was and choose
numbers from `start` on, then settlements. -/
def TcpRowsSettled (start : Nat) (one two : TcpSocks) : Prop :=
  ∃ mid last, RunsKept Mem one.host mid.host ∧ (Counted Mem one.host → NumbersFrom Mem start one.host mid.host) ∧
    TcpEntriesMetaEq tcp one mid ∧
    Relation.ReflTransGen (fun a b => ∃ at_, TcpEntrySettled tcp at_ a b) mid last ∧
    two.host = last.host ∧ two.entries = last.entries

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

theorem TcpRowsFrame.settles {start : Nat} {Q : TcpSocks → Prop} (frame : TcpRowsFrame tcp start Q)
    (settled : TcpRowsSettled tcp start one two) (holds : Q one) : Q two := by
  obtain ⟨mid, last, kept, chosen, entries, steps, host, same⟩ := settled
  refine frame.phase (.of_rows (congrArg _ host)) (fun _ => host ▸ .refl _) (.of_entries same) ?_
  clear host same
  induction steps with
  | refl => exact frame.phase kept chosen entries holds
  | tail _ step ih => exact step.elim fun _ settled => frame.settled settled ih

section

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)

private theorem swept_settles {rows i : Usize} (walk : StackEffect.Swept tcp rows i one two) :
    Relation.ReflTransGen (fun a b => ∃ at_, TcpEntrySettled tcp at_ a b) one two := by
  induction walk with
  | over => exact .refl
  | stays _ _ _ _ ih => exact ih
  | owes _ _ _ settle _ ih => exact .head (by exact ⟨_, _, settle, .inl ⟨rfl, rfl⟩⟩) ih
  | frees _ _ _ settle lent _ ih => exact .head ⟨_, _, settle, .inr ⟨rfl, _, _, lent, rfl⟩⟩ ih

include laws tcpEntries

theorem free_if_settled_settles {start : Nat} {slot : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp one slot = ok two) : TcpRowsSettled tcp start one two := by
  obtain ⟨_, _, _, _, pull, settle, last⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp run
  refine ⟨_, _, tcp_pull_reports_numbered laws pull, (tcp_pull_reports_to_run tcp pull).1.chosen laws,
    (tcpSockets_pull_reports_metaEq tcpEntries pull).2.2, .single ⟨slot, ?_⟩, rfl, rfl⟩
  rcases last with ⟨rfl, rfl⟩ | ⟨rfl, _, _, lent, rfl⟩
  · exact ⟨_, settle, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, settle, .inr ⟨rfl, _, _, lent, rfl⟩⟩

theorem TcpTablePolled.settles {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (moved : TcpTablePolled tcp udp reads one after) : TcpRowsSettled tcp (callTime reads) one after.tcp := by
  cases moved with
  | polled kept => exact ⟨_, _, kept.numbers laws, kept.chosen laws, kept.entries, .refl, rfl, rfl⟩
  | swept kept sweep same_ =>
    rw [same_]
    have rows := kept.numbers laws
    have still {ended : TcpSocks} (host : ended.host = _) (entries : TcpEntriesMetaEq tcp _ ended) :
        TcpRowsSettled tcp (callTime reads) one ended :=
      ⟨_, _, rows.trans (.of_rows (congrArg _ host)), host ▸ kept.chosen laws, kept.entries.trans entries, .refl, rfl, rfl⟩
    cases finish_egress_poll_ended tcpEntries sweep with
    | untouched _ same => exact same ▸ still rfl (.refl tcp _)
    | unasked _ host entries => exact still host entries
    | settled _ _ host entries settle =>
      obtain ⟨left, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp settle
      obtain ⟨_, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
      refine ⟨_, left, (rows.trans (.of_rows (congrArg _ host))).trans (tcp_pull_reports_numbered laws pull),
        fun counted => ?_, (kept.entries.trans entries).trans (tcpSockets_pull_reports_metaEq tcpEntries pull).2.2,
        swept_settles walk, ?_⟩
      · have before := host ▸ kept.chosen laws counted
        exact before.trans ((tcp_pull_reports_to_run tcp pull).1.chosen laws (before.counted counted))
      · rcases last with ⟨_, is⟩ | ⟨_, _, _, _, is⟩ | ⟨_, _, is⟩ <;> rw [is] <;> exact ⟨rfl, rfl⟩

end

section

variable {start : Nat} {Q : sockets.tcp.TcpSockets TM TE B G C O → Prop} (frame : TcpRowsFrame tcp start Q)
  (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include laws tcpEntries

include frame in
theorem TcpRowsFrame.free_if_settled {slot : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp one slot = ok two) : Q one → Q two :=
  frame.settles (free_if_settled_settles laws tcpEntries run)

theorem TcpRowsFrame.polled {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (frame : TcpRowsFrame tcp (callTime reads) Q) (moved : TcpTablePolled tcp udp reads one after) :
    Q one → Q after.tcp :=
  frame.settles (moved.settles laws tcpEntries)

end

/-- A poll keeps the number of rows. -/
theorem TcpTablePolled.rows {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (moved : TcpTablePolled tcp udp reads one after)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (memory : TcpMemoryLaws tcp) :
    sockets.tcp.TcpSockets.rows tcp after.tcp = sockets.tcp.TcpSockets.rows tcp one := by
  have frame : TcpRowsFrame tcp (callTime reads) fun two => sockets.tcp.TcpSockets.rows tcp two = sockets.tcp.TcpSockets.rows tcp one :=
    { phase := fun held _ _ same => by
        rw [StackEffect.tcpSockets_rows_eq] at same ⊢
        exact held.count.trans same
      settled := fun ⟨_, settled, _⟩ same => by
        rw [StackEffect.tcpSockets_rows_eq] at same ⊢
        exact (settled.others laws memory).count.trans same }
  exact frame.polled laws tcpEntries moved rfl

/-- The initial numbers that a poll chooses are the clock's from its time on. -/
theorem TcpTablePolled.chosen {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {reads : U64}
    (moved : TcpTablePolled tcp udp reads one after)
    (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
    (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
      tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst) (memory : TcpMemoryLaws tcp)
    (counted : Counted tcp.fictionet_layer_tcpmemoryMemoryInst one.host) :
    NumbersFrom tcp.fictionet_layer_tcpmemoryMemoryInst (callTime reads) one.host after.tcp.host := by
  have frame : TcpRowsFrame tcp (callTime reads) fun two =>
      NumbersFrom tcp.fictionet_layer_tcpmemoryMemoryInst (callTime reads) one.host two.host :=
    { phase := fun _ chosen _ before => before.trans (chosen (before.counted counted))
      settled := fun ⟨_, settled, _⟩ before => settled.keep memory
        (fun before _ settle => before.trans (.of_settle laws (before.counted counted) settle)) before }
  exact frame.polled laws tcpEntries moved (.refl _)

#print axioms TcpRowsFrame.polled
#print axioms TcpTablePolled.rows
#print axioms TcpTablePolled.chosen

end StackGlue.Poll
