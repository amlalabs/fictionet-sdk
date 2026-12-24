import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Top.Glue.PollPublicClockContextObservationsTcpPollWhole
import StackProofs.Top.Glue.PollTcpFreeUnnamed

/-! # The row of a free entry keeps generation 0 through a poll

The phases of a poll number no row and free no entry. The sweep that ends a poll frees an entry when
TCP settled its row, and the settlement leaves generation 0 there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerTopJoin (HoldersKept settle_numbers)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two : sockets.tcp.TcpSockets TM TE B G C O}
/-- What the end of a poll does to the TCP table: it leaves the host and the entries, or it runs
`settle_pending` on a table with both as they were. -/
theorem finish_egress_poll_tcp {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) :
    (after.tcp.host = ss.tcp.host ∧ after.tcp.entries = ss.tcp.entries) ∨
      ∃ from_ : sockets.tcp.TcpSockets TM TE B G C O, from_.host = ss.tcp.host ∧ from_.entries = ss.tcp.entries ∧
        ∃ reported, sockets.tcp.TcpSockets.settle_pending tcp from_ = ok (reported, after.tcp) := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : ss.tcp.touched with
  | false =>
    simp only [touched, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    exact .inl ⟨rfl, rfl⟩
  | true =>
    simp only [touched, ↓reduceIte] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    cases pending : ss.tcp.pending with
    | false =>
      simp only [pending, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, rfl⟩ := run
      exact .inl ⟨rfl, rfl⟩
    | true =>
      simp only [pending, ↓reduceIte] at run
      obtain ⟨⟨reported, _⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      refine .inr ⟨_, ?_, ?_, reported, settle⟩ <;> rfl

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include laws tcpEntries

theorem TcpFreeUnnamed.pull_reports (free : TcpFreeUnnamed tcp one) {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp one now = ok (pulled, two)) : TcpFreeUnnamed tcp two :=
  free.keep (opens := fun _ => False) tcpEntries (tcp_pull_reports_numbered laws run).numbers
    (tcpSockets_pull_reports_metaEq tcpEntries run).2.2 fun _ no => no.elim

/-- A settlement that did not let the row go. -/
theorem TcpFreeUnnamed.unsettled (free : TcpFreeUnnamed tcp one) {at_ : Usize} {did : Bool} {host}
    (settle : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ = ok (did, host)) :
    TcpFreeUnnamed tcp { one with host } :=
  free.keep (opens := fun _ => False) tcpEntries (settle_numbers laws settle).1
    (fun es read => TcpEntriesMetaEq.refl tcp one es read) fun _ no => no.elim

/-- An entry made free after its row was let go. -/
theorem TcpFreeUnnamed.settled (free : TcpFreeUnnamed tcp one) {at_ : Usize} {host} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {next : Option sockets.TcpEntry}
    (settle : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ = ok (true, host))
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (hosts : two.host = host) (wrote : two.entries = back (es.set_opt at_ next)) : TcpFreeUnnamed tcp two :=
  free.write tcpEntries (hosts ▸ (settle_numbers laws settle).1) lent wrote fun _ _ _ =>
    hosts ▸ (settle_numbers (opens := fun _ => False) laws settle).2 rfl

theorem TcpFreeUnnamed.walk {rows i : Usize} (walk : StackEffect.Swept tcp rows i one two)
    (free : TcpFreeUnnamed tcp one) : TcpFreeUnnamed tcp two := by
  induction walk with
  | over => exact free
  | stays _ _ _ _ ih => exact ih free
  | owes _ _ _ settle _ ih => exact ih (free.unsettled laws tcpEntries settle)
  | frees _ _ _ settle lent _ ih => exact ih (free.settled laws tcpEntries settle lent rfl rfl)

/-- The run comes first: it says which table is settled. -/
theorem TcpFreeUnnamed.settle_pending {reported : Bool}
    (run : sockets.tcp.TcpSockets.settle_pending tcp one = ok (reported, two))
    (free : TcpFreeUnnamed tcp one) : TcpFreeUnnamed tcp two := by
  obtain ⟨mid, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  obtain ⟨pulled, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
  have free := (free.pull_reports laws tcpEntries pull).walk laws tcpEntries walk
  rcases last with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact free.same rfl rfl

theorem TcpFreeUnnamed.finish_egress_poll {ss after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {swept : Bool}
    (free : TcpFreeUnnamed tcp ss.tcp)
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, after)) : TcpFreeUnnamed tcp after.tcp := by
  rcases finish_egress_poll_tcp run with ⟨host, entries⟩ | ⟨from_, host, entries, _, settle⟩
  · exact free.same host entries
  · exact TcpFreeUnnamed.settle_pending laws tcpEntries settle (free.same host entries)

/-- A poll keeps it. -/
theorem TcpTablePolled.free_unnamed {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {reads : U64} (moved : TcpTablePolled tcp udp reads one after) (free : TcpFreeUnnamed tcp one) : TcpFreeUnnamed tcp after.tcp := by
  have phases {two} (kept : TcpSocketsPolled tcp reads one two) : TcpFreeUnnamed tcp two :=
    free.keep (opens := fun _ => False) tcpEntries (kept.numbers laws).numbers kept.entries fun _ no => no.elim
  cases moved with
  | polled kept => exact phases kept
  | swept kept sweep => exact (phases kept).finish_egress_poll laws tcpEntries sweep

end StackGlue.Poll
