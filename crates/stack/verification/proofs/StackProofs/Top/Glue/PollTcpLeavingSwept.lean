import StackProofs.Effect.Sockets.TcpLeaving
import StackProofs.Effect.Sockets.TcpRows
import StackProofs.Effect.Sockets.TcpSweepLeaving
import StackProofs.Lemmas.TcpSettledRows
import StackProofs.Top.Glue.PollPublicUdpLifecycleStorage
import TcpLayer.Top.Calls.RowOver
import TcpLayer.Top.Join.SettleOthers

/-! # A row that still leaves after a sweep has something left

`TcpLeavingLeft`: no row that its socket left is over (`TcpTop.RowOver`). It holds after `settle_pending` where TCP
has no report (`settle_pending_left`): the sweep asked each such row once, and nothing wrote it after that. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (PlaceRests slotSome_of_read)
open TcpProtoSpec.HostCalls (rowPlaces)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s b : sockets.tcp.TcpSockets TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

def TcpLeavingLeft (tcp : sockets.TcpMemory TM TE B G C O) (table : TcpSocks) : Prop :=
  ∀ i row, sockets.tcp.TcpSockets.leaving tcp table i = ok true →
    SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst table.host i row → ¬ TcpTop.RowOver row

/-- `leaving` reads the state of the entry. -/
theorem leaving_entry {i : Usize} : sockets.tcp.TcpSockets.leaving tcp s i = ok true ↔
    ∃ es e, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref s.entries = ok es ∧ es[i]? = some e ∧
      e.state = .Leaving := by
  have reads (e : sockets.TcpEntry) : StackEffect.isLeaving e = true ↔ e.state = .Leaving := by
    unfold StackEffect.isLeaving; cases e.state <;> simp
  simp only [StackEffect.tcpSockets_leaving_iff, eq_comm (a := true), Option.any_eq_true, reads, exists_and_left]

private theorem next_le {i j next : Usize} (add : i + 1#usize = ok next) (from_ : i.val ≤ j.val) (ne : j ≠ i) :
    next.val ≤ j.val := by
  have apart : j.val ≠ i.val := fun same => ne (UScalar.eq_of_val_eq same)
  have next_ := Library.add_val add
  change next.val = i.val + 1 at next_
  omega

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
  (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

/-- With the entry at `i` made free, the others leave that left before. -/
theorem leaving_freed {i j : Usize} {es : Slice sockets.TcpEntry} {back : Slice sockets.TcpEntry → TE}
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut s.entries = ok (es, back))
    (wrote : b.entries = back (es.set_opt i (es[i]?.map fun e => { e with state := .Free })))
    (left : sockets.tcp.TcpSockets.leaving tcp b j = ok true) :
    j ≠ i ∧ sockets.tcp.TcpSockets.leaving tcp s j = ok true := by
  obtain ⟨es₀, _, read, lent', view⟩ := tcpEntries s.entries
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (lent'.symm.trans lent)
  obtain ⟨_, again, leaves⟩ := StackEffect.tcpSockets_leaving_iff.mp left
  rw [wrote] at again
  cases Library.ok_inj ((view _ (by simp [Slice.length])).symm.trans again)
  rw [StackEffect.tcpSockets_leaving_iff]
  cases there : es₀[i]? with
  | none =>
    rw [there, Option.map_none, slice_set_opt_none_getElem?] at leaves
    exact ⟨fun here => (by rw [here, there] at leaves; cases leaves), es₀, read, leaves⟩
  | some old =>
    rw [there, Option.map_some] at leaves
    by_cases here : j = i
    · subst here
      rw [slice_set_opt_some_getElem?_self _ _ _ (List.getElem?_eq_some_iff.mp there).1] at leaves
      cases leaves
    · rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm here)] at leaves
      exact ⟨here, es₀, read, leaves⟩

include laws

/-- A row that leaves after the walk left before it. Where the walk came to it, its settlement did not let it go; else it is
the row it was. -/
private theorem swept_left (memory : TcpMemoryLaws tcp) {rows i : Usize} (walk : StackEffect.Swept tcp rows i s b)
    (counted : (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.host.rows = ok rows)
    {j : Usize} {row : fictionet_layer_tcp.conn.Conn B G}
    (left : sockets.tcp.TcpSockets.leaving tcp b j = ok true) (slot : SlotSome Mem b.host j row) :
    sockets.tcp.TcpSockets.leaving tcp s j = ok true ∧ (j.val < i.val → SlotSome Mem s.host j row) ∧
      (i.val ≤ j.val → ∃ host mid, StackEffect.TcpSettled tcp host j false mid ∧ SlotSome Mem mid j row) := by
  induction walk with
  | over done =>
    obtain ⟨_, count, inside, _⟩ := id slot
    cases Library.ok_inj (counted.symm.trans count)
    exact ⟨left, fun _ => slot, fun from_ => (done (Nat.lt_of_le_of_lt from_ inside)).elim⟩
  | @stays i _ _ _ _ add stays _ ih =>
    obtain ⟨was, held, later⟩ := ih counted left slot
    have ne : j ≠ i := fun here => by cases Library.ok_inj (stays.symm.trans (here ▸ was))
    exact ⟨was, fun before => held (before.trans (Library.add_val add ▸ Nat.lt_succ_self _)), fun from_ => later (next_le add from_ ne)⟩
  | @owes i _ _ _ _ _ add _ settle _ ih =>
    have others := settle.others laws memory
    obtain ⟨was, held, later⟩ := ih (others.count.trans counted) left slot
    refine ⟨was, fun before => ?_, fun from_ => ?_⟩
    · obtain ⟨_, prior, same⟩ := others.back _ _ (held (before.trans (Library.add_val add ▸ Nat.lt_succ_self _)))
      obtain rfl := same fun here => Nat.lt_irrefl _ (here ▸ before)
      exact prior
    · by_cases here : j = i
      · subst here; exact ⟨_, _, settle, held (Library.add_val add ▸ Nat.lt_succ_self _)⟩
      · exact later (next_le add from_ here)
  | frees _ add _ settle lent _ ih =>
    have others := settle.others laws memory
    obtain ⟨was, held, later⟩ := ih (others.count.trans counted) left slot
    obtain ⟨ne, was⟩ := leaving_freed tcpEntries lent rfl was
    refine ⟨was, fun before => ?_, fun from_ => later (next_le add from_ ne)⟩
    obtain ⟨_, prior, same⟩ := others.back _ _ (held (before.trans (Library.add_val add ▸ Nat.lt_succ_self _)))
    obtain rfl := same ne
    exact prior

/-- A row that still leaves was settled, and nothing wrote it after that. -/
private theorem settle_pending_settled (memory : TcpMemoryLaws tcp) {reported : Bool}
    (run : sockets.tcp.TcpSockets.settle_pending tcp s = ok (reported, b)) {i : Usize}
    {row : fictionet_layer_tcp.conn.Conn B G} (left : sockets.tcp.TcpSockets.leaving tcp b i = ok true)
    (slot : SlotSome Mem b.host i row) : ∃ host mid, StackEffect.TcpSettled tcp host i false mid ∧ SlotSome Mem mid i row := by
  obtain ⟨_, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  obtain ⟨_, _, _, count, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
  rw [StackEffect.tcpSockets_rows_eq] at count
  rcases last with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact (swept_left laws tcpEntries memory walk count left slot).2.2 (Nat.zero_le _)

variable {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {mtu : U32} {log : List TcpLayerTopJoin.TcpSettleEv}
  {events : List TcpLayerTopJoin.LayerEvSettle}

theorem settle_pending_left (memory : TcpMemoryLaws tcp) {reported : Bool}
    (run : sockets.tcp.TcpSockets.settle_pending tcp s = ok (reported, b))
    {now : U64} (none_ : TcpTop.pull Mem b.host now = ok (.Nothing, b.host))
    (rel : ∃ sized, fictionet_layer_tcp.Tcp.set_device_mtu Mem b.host mtu = ok sized ∧
      TcpTop.TcpRel Mem laws config key cookieKey mtu sized log events) : TcpLeavingLeft tcp b := by
  intro i row left slot
  obtain ⟨_, _, settled, held⟩ := settle_pending_settled laws tcpEntries memory run left slot
  obtain ⟨_, set, rel⟩ := rel
  exact settled.left laws held rel set none_ slot

/-- Where a row takes its memory at an open, one that still leaves and is in TIME-WAIT has none. -/
theorem settle_pending_bare (memory : TcpMemoryLaws tcp) (gives : tcp.AT_OPEN = ok true) {reported : Bool}
    (run : sockets.tcp.TcpSockets.settle_pending tcp s = ok (reported, b)) {i : Usize}
    (left : sockets.tcp.TcpSockets.leaving tcp b i = ok true)
    (counted : ∃ n, (Mem).fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count b.host.rows = ok n)
    (rests : PlaceRests Mem b.host i) : ¬ (rowPlaces Mem b.host.rows i.val).HasMemory := by
  obtain ⟨row, read, rest⟩ := rests
  obtain ⟨_, _, settled, held⟩ :=
    settle_pending_settled laws tcpEntries memory run left (slotSome_of_read laws counted read)
  have now := held.choose_spec.2.2
  rw [TcpTop.row_places_same laws read now]
  exact settled.rests_bare laws memory gives (held.imp fun _ => And.left) ⟨row, now, rest⟩

#print axioms settle_pending_left
#print axioms settle_pending_bare

end StackGlue.Poll
