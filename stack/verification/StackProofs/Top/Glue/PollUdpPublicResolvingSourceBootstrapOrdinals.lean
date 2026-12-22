import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapSend
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapTable
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Mem" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "RowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (Mem udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp)
  (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

abbrev BootstrapUdpOrdinal := BootstrapUdpOccurrence × Nat

/-- The projection of immutable acceptance indices onto live bootstrap queue
entries, in chronological order. Other indices have no bootstrap projection. -/
def BootstrapUdpOrdinalAligned (positions : List (Option BootstrapUdpOrdinal))
    (entries : List BootstrapUdpTracked) : Prop :=
  positions.filterMap id = entries.map fun entry => (entry.occ, entry.pos)

private theorem aligned_append {positions : List (Option BootstrapUdpOrdinal)} {entries : List BootstrapUdpTracked}
    (aligned : BootstrapUdpOrdinalAligned positions entries) (entry : BootstrapUdpTracked) :
    BootstrapUdpOrdinalAligned (positions ++ [some (entry.occ, entry.pos)]) (entries ++ [entry]) := by
  simpa [BootstrapUdpOrdinalAligned, List.filterMap_append] using
    congrArg (fun queued : List BootstrapUdpOrdinal => queued ++ [(entry.occ, entry.pos)]) aligned

/-- Granting a new permission may revoke a native check, but does not replace
any stored acceptance coordinate. An end leaves every descriptor as it was. -/
theorem BootstrapUdpOrdinalAligned.permittedOn {positions : List (Option BootstrapUdpOrdinal)}
    {entries : List BootstrapUdpTracked} (aligned : BootstrapUdpOrdinalAligned positions entries) (port : U16) :
    BootstrapUdpOrdinalAligned positions (entries.map (·.permittedOn port)) := by
  unfold BootstrapUdpOrdinalAligned at *
  rw [aligned, List.map_map]
  exact List.map_congr_left fun entry _ => Prod.ext (BootstrapUdpTracked.permittedOn_occ port entry).1.symm (BootstrapUdpTracked.permittedOn_occ port entry).2.symm

theorem bootstrapUdp_permit_keeps_ordinals
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (Mem udp))
    {before after : Sockets} {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.BootstrapError}
    {n : Usize} {entries : List BootstrapUdpTracked} {positions : List (Option BootstrapUdpOrdinal)}
    (table : BootstrapUdpTable (Mem udp) n before.udp.udp entries)
    (aligned : BootstrapUdpOrdinalAligned positions entries)
    (run : sockets.SocketSet.permit_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    (BootstrapUdpTable (Mem udp) n after.udp.udp entries ∧ BootstrapUdpOrdinalAligned positions entries ∧
      UdpSplitRowsSame udp before.udp.udp.rows after.udp.udp.rows) ∨
    ∃ (slot : Usize) (row : Socket U P), answer = .Ok () ∧ UdpMayPermit (Mem udp) before.udp.udp slot row ∧ row.bootstrap = .Off ∧
      sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot) ∧
      UdpRowsRechecked (Mem udp) (revokeMeta row.port) before.udp.udp.rows after.udp.udp.rows ∧
      BootstrapUdpTable (Mem udp) n after.udp.udp (entries.map (·.permittedOn row.port)) ∧
      BootstrapUdpOrdinalAligned positions (entries.map (·.permittedOn row.port)) := by
  rcases (socketSet_permit_ipv4_bootstrap_call storage.rows run).table storage table with
    ⟨kept, rows⟩ | ⟨slot, row, accepted, may, off, named, rechecked, next⟩
  · exact .inl ⟨kept, aligned, rows⟩
  · exact .inr ⟨slot, row, accepted, may, off, named, rechecked, next, aligned.permittedOn row.port⟩

theorem bootstrapUdp_end_keeps_ordinals
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (laws : RowsLawful (RowsOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : Sockets} {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.InvalidHandle}
    {n : Usize} {entries : List BootstrapUdpTracked} {positions : List (Option BootstrapUdpOrdinal)}
    (table : BootstrapUdpTable (Mem udp) n before.udp.udp entries)
    (aligned : BootstrapUdpOrdinalAligned positions entries)
    (run : sockets.SocketSet.end_ipv4_bootstrap tcp udp before handle = ok (answer, after)) :
    BootstrapUdpTable (Mem udp) n after.udp.udp entries ∧ BootstrapUdpOrdinalAligned positions entries ∧
    UdpRowsRechecked (Mem udp) id before.udp.udp.rows after.udp.udp.rows := by
  obtain ⟨next, rows⟩ := (socketSet_end_ipv4_bootstrap_call laws entriesLaw run).table laws table
  exact ⟨next, aligned, rows⟩

theorem bootstrapUdp_send_slice_keeps_ordinals
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (Mem udp))
    (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {n : Usize} {entries : List BootstrapUdpTracked}
    {positions : List (Option BootstrapUdpOrdinal)}
    (table : BootstrapUdpTable (Mem udp) n before.udp entries)
    (aligned : BootstrapUdpOrdinalAligned positions entries)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (run : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (.Ok (), after)) :
    ∃ (slot : Usize) (row : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8)
      (atId : Option BootstrapUdpOrdinal),
      sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot) ∧
      (RowsOf udp).row before.udp.rows slot = ok (some row) ∧ UdpTxView (Mem udp) row.tx es met pay ∧
      let next := positions ++ [atId]
      next[positions.length]? = some atId ∧ (∀ j : Nat, j < positions.length → next[j]? = positions[j]?) ∧
      ((atId = none ∧ ¬ (row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) ∧
        BootstrapUdpTable (Mem udp) n after.udp entries ∧ BootstrapUdpOrdinalAligned next entries) ∨
        ∃ entry occ, atId = some (occ, es.length) ∧ row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero ∧
          UdpSplitEntryAt udp before handle slot entry ∧
          occ.slot = slot ∧ to_.remote.address = .V4 occ.remote ∧ occ.srcPort = row.port ∧
          occ.dstPort = to_.remote.port ∧ occ.hop = entry.hop_limit ∧ occ.df = entry.df_mode ∧
          occ.payload = data.val ∧
          BootstrapUdpTable (Mem udp) n after.udp (entries ++ [⟨occ, es.length, .Unspecified⟩]) ∧
          BootstrapUdpOrdinalAligned next (entries ++ [⟨occ, es.length, .Unspecified⟩])) := by
  obtain ⟨slot, row, es, met, pay, named, read, view, answer⟩ := bootstrapUdp_send_slice storage entriesLaw table run
  have last (item : Option BootstrapUdpOrdinal) : (positions ++ [item])[positions.length]? = some item := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have old (item : Option BootstrapUdpOrdinal) (j : Nat) (prior : j < positions.length) :
      (positions ++ [item])[j]? = positions[j]? := List.getElem?_append_left prior
  rcases answer with ⟨other, next⟩ | ⟨entry, occ, acquiring, local_, selected, i, rem, src, dst, hop, df, octs, next⟩
  · exact ⟨slot, row, es, met, pay, none, named, read, view, last none, old none,
      .inl ⟨rfl, other, next, by simpa [BootstrapUdpOrdinalAligned, List.filterMap_append] using aligned⟩⟩
  · exact ⟨slot, row, es, met, pay, some (occ, es.length), named, read, view, last _, old _,
      .inr ⟨entry, occ, rfl, acquiring, local_, selected, i, rem, src, dst, hop, df, octs, next,
        aligned_append aligned ⟨occ, es.length, .Unspecified⟩⟩⟩

theorem bootstrapUdp_send_written_assigns_ordinal
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (Mem udp))
    (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {handle : sockets.UdpHandle}
    {n slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {entries : List BootstrapUdpTracked} {positions : List (Option BootstrapUdpOrdinal)}
    (table : BootstrapUdpTable (Mem udp) n before.udp entries)
    (aligned : BootstrapUdpOrdinalAligned positions entries)
    (selected : UdpSplitEntryAt udp before handle slot entry) (reserved : UdpBootstrapReserved entry.pending)
    (read : (RowsOf udp).row before.udp.rows slot = ok (some row)) (bound : row.port ≠ 0#u16)
    (on : BootstrapMode.acquiring (Mem udp) before.udp.bootstrap = ok true)
    (run : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (.Ok (), after)) :
    ∃ occ es met pay, UdpTxView (Mem udp) row.tx es met pay ∧ occ.slot = slot ∧
      entry.pending.remote = .V4 occ.remote ∧ occ.srcPort = row.port ∧ occ.dstPort = entry.pending.port ∧
      occ.hop = entry.hop_limit ∧ occ.df = entry.df_mode ∧
      occ.payload = udpRunAt pay.val entry.pending.place.val entry.pending.len.val ∧
      BootstrapUdpTable (Mem udp) n after.udp (entries ++ [⟨occ, es.length, .Unspecified⟩]) ∧
      let next := positions ++ [some (occ, es.length)]
      BootstrapUdpOrdinalAligned next (entries ++ [⟨occ, es.length, .Unspecified⟩]) ∧
      next[positions.length]? = some (some (occ, es.length)) ∧
      ∀ j : Nat, j < positions.length → next[j]? = positions[j]? := by
  obtain ⟨occ, es, met, pay, view, i, rem, src, dst, hop, df, octs, next⟩ :=
    bootstrapUdp_send_written storage entriesLaw table selected reserved read bound on run
  exact ⟨occ, es, met, pay, view, i, rem, src, dst, hop, df, octs, next,
    aligned_append aligned ⟨occ, es.length, .Unspecified⟩,
    by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl,
    fun _ prior => List.getElem?_append_left prior⟩

#print axioms BootstrapUdpOrdinalAligned.permittedOn
#print axioms bootstrapUdp_permit_keeps_ordinals
#print axioms bootstrapUdp_end_keeps_ordinals
#print axioms bootstrapUdp_send_slice_keeps_ordinals
#print axioms bootstrapUdp_send_written_assigns_ordinal

end StackGlue.Poll
