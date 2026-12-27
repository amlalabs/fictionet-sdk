import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapFrame
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten
import StackProofs.Top.Glue.UdpSendSliceCall
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource
import UdpLayer.Lemmas.Sim.Bind
import FictionetStack.Groups.sockets_udp_calls_UdpSockets_send_slice

/-! # The sends that queue a datagram from 0.0.0.0

`send_slice` queues one when the socket holds the permission and the caller names
0.0.0.0. So does `send_written`, by the permission at this call and the source its
`send_room` named. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)

/-- An address that reads zero is 0.0.0.0. -/
private theorem zero_of_read {a : Std.Array U8 4#usize} (zero : core.num.U32.from_be_bytes a = 0#u32) :
    addresses.Address.V4 a = bootstrapUdpZero := by
  have none_ : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
    apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
  unfold bootstrapUdpZero
  rw [← UdpLayerSim.to_from_u32 a, zero, ← none_, UdpLayerSim.to_from_u32]

private theorem read_zero : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
  apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide

/-- A row's own checks, as `bind` and the source check write them. -/
abbrev UdpRowChecksPlain (row : Socket U P) : Prop :=
  (row.checked4 = .Unchecked ∨ row.checked4 = .Held) ∧ (row.checked6 = .Unchecked ∨ row.checked6 = .Held)

private theorem source_of_unspecified
    {refM : core.convert.AsRef U (Slice Meta)} {mutM : core.convert.AsMut U (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)} {row : Socket U P}
    (plain : UdpRowChecksPlain row) {loc : addresses.Address} {source4 : U32} {source6 : U128}
    {check : SourceCheck} (ran : Socket.source_of refM mutM refP mutP row loc source4 source6 = ok check) :
    (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ loc = bootstrapUdpZero) ∧ check ≠ .Revoked := by
  have kept : (do
      let bound ← (match (generalizing := false) row.address with
        | none => (match (generalizing := false) loc with
          | .V4 a => do
            let i ← lift (core.num.U32.from_be_bytes a)
            ok (decide (i = source4))
          | .V6 a => do
            let i ← lift (core.num.U128.from_be_bytes a)
            ok (decide (i = source6)))
        | some _ => bound_to row.address loc)
      if bound then (match (generalizing := false) loc with
        | .V4 _ => ok row.checked4
        | .V6 _ => ok row.checked6) else ok SourceCheck.Unchecked) = ok check →
      check = .Unchecked ∨ check = .Held := by
    intro rest
    obtain ⟨bound, _, rest⟩ := Library.bind_ok_inv rest
    cases bound with
    | false => exact .inl (Library.ok_inj rest).symm
    | true =>
      cases loc with
      | V4 _ => rw [← Library.ok_inj rest]; exact plain.1
      | V6 _ => rw [← Library.ok_inj rest]; exact plain.2
  have no : ¬ (row.bootstrap = .Acquiring ∧ loc = bootstrapUdpZero) → (check = .Unchecked ∨ check = .Held) →
      (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ loc = bootstrapUdpZero) ∧ check ≠ .Revoked := by
    rintro not_ (rfl | rfl) <;> exact ⟨⟨fun h => (by cases h), fun h => (not_ h).elim⟩, by simp⟩
  unfold Socket.source_of at ran
  obtain boot | boot : row.bootstrap = .Off ∨ row.bootstrap = .Acquiring := by
    cases row.bootstrap <;> simp
  · rw [boot] at ran
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at ran
    exact no (by simp [boot]) (kept ran)
  · rw [boot] at ran
    simp only [Std.bind_ok, ↓reduceIte] at ran
    cases loc with
    | V6 a =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at ran
      exact no (by simp [bootstrapUdpZero]) (kept ran)
    | V4 a =>
      by_cases zero : core.num.U32.from_be_bytes a = 0#u32
      · simp only [lift, Std.bind_ok, zero, ↓reduceIte] at ran
        obtain rfl := Library.ok_inj ran
        exact ⟨⟨fun _ => ⟨boot, zero_of_read zero⟩, fun _ => rfl⟩, by simp⟩
      · simp only [lift, Std.bind_ok, zero, Bool.false_eq_true, ↓reduceIte] at ran
        refine no (fun h => zero ?_) (kept ran)
        rw [addresses.Address.V4.inj h.2]; exact read_zero

private theorem bootstrapUdpZero_zero : (UdpLayerRfc.toAddress bootstrapUdpZero).zero = true := by
  unfold bootstrapUdpZero
  rw [UdpLayerTop.toAddress_v4_zero, read_zero]
  rfl

/-- When native code gives a send the check `.Unspecified`: exactly when the socket
holds the permission and the caller names 0.0.0.0. -/
theorem udpSplitEnds_unspecified {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize} {loc : addresses.Address} {check : SourceCheck}
    (plain : UdpRowChecksPlain row)
    (found : udpSplitEnds udp table st row to_ len = ok (.Ok (loc, check))) :
    (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) ∧
      check ≠ .Revoked ∧
      (check = .Unspecified → loc = bootstrapUdpZero ∧ ∃ r, to_.remote.address = .V4 r ∧
        core.num.U32.from_be_bytes r ≠ 0#u32) := by
  obtain ⟨_, _, family, _, given, sourced, source⟩ := udpSplitEnds_source found
  have which : (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) ∧
      check ≠ .Revoked ∧ (check = .Unspecified → loc = bootstrapUdpZero) := by
    have kept : given.local = none → check = udpKeptCheck row loc →
        (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) ∧
          check ≠ .Revoked ∧ (check = .Unspecified → loc = bootstrapUdpZero) := by
      intro unnamed is_
      have asked : ¬ (row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) := by
        rintro ⟨boot, names⟩
        rw [boot] at sourced
        rw [sourced.permitted names, names] at unnamed
        cases unnamed
      have two : check = .Unchecked ∨ check = .Held := by
        rw [is_]; cases loc <;> [exact plain.1; exact plain.2]
      rcases two with rfl | rfl <;> simp [asked]
    cases source with
    | inCall asked checked =>
      obtain ⟨iff_, no⟩ := source_of_unspecified plain checked
      refine ⟨⟨fun h => ?_, fun h => iff_.mpr ⟨h.1, ?_⟩⟩, no, fun h => (iff_.mp h).2⟩
      · obtain ⟨boot, rfl⟩ := iff_.mp h
        exact ⟨boot, sourced.zero_asked asked bootstrapUdpZero_zero⟩
      · rw [h.1] at sourced
        obtain rfl := sourced.permitted h.2
        exact Option.some.inj (asked.symm.trans h.2)
    | bound asked _ checked => exact kept asked checked
    | wildcard asked _ _ checked => exact kept asked checked
  refine ⟨which.1, which.2.1, fun is_ => ⟨which.2.2 is_, ?_⟩⟩
  have zero := which.2.2 is_
  obtain ⟨given, sourced, found⟩ := udpEndsFrom_inv found
  unfold sockets.udp_calls.ends_of at found
  rw [sourced.remote] at found
  split at found
  · cases Library.ok_inj found
  cases remote : to_.remote.address with
  | V6 r => rw [zero, remote] at family; exact family.elim
  | V4 r =>
    simp only [remote, lift, Std.bind_ok] at found
    split at found
    · cases Library.ok_inj found
    rename_i nonzero
    exact ⟨r, rfl, by simpa using nonzero⟩

/-- An accepted `send_slice`: the record it adds, last on its row, or none. -/
theorem bootstrapUdp_send_slice {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (memOf udp))
    (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {n : Usize} {entries : List BootstrapUdpTracked}
    (table : BootstrapUdpTable (memOf udp) n before.udp entries)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before st handle data to_ = ok (.Ok (), after)) :
    ∃ slot row es met pay, sockets.udp.UdpSockets.row_of udp before handle = ok (.Ok slot) ∧
      (rowsOf udp).row before.udp.rows slot = ok (some row) ∧ UdpTxView (memOf udp) row.tx es met pay ∧
      ((¬ (row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) ∧
          BootstrapUdpTable (memOf udp) n after.udp entries) ∨
        ∃ entry occ, row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero ∧
          UdpSplitEntryAt udp before handle slot entry ∧
          occ.slot = slot ∧ to_.remote.address = .V4 occ.remote ∧ occ.srcPort = row.port ∧
          occ.dstPort = to_.remote.port ∧ occ.hop = entry.hop_limit ∧ occ.df = entry.df_mode ∧
          occ.payload = data.val ∧
          BootstrapUdpTable (memOf udp) n after.udp (entries ++ [⟨occ, es.length, .Unspecified⟩])) := by
  cases udpSockets_send_slice_call storage.rows entriesLaw ran with
  | @queued _ slot entry row tx loc check selected found _ push rows _ frame =>
    have ends := udpSendEnds_taken found
    have read := rows.read
    obtain ⟨es, met, pay, view⟩ := table.views slot row read
    obtain ⟨taken, tx', outRan, out⟩ := UdpLayerTop.push_joins _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
      (UdpLayerRfc.Lawful.of_chain storage.payload) view loc to_.remote.address to_.remote.port
      (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) data
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (push.symm.trans outRan))
    obtain ⟨place, waited, met', pay', queued⟩ := out.joined rfl
    obtain ⟨iff_, notRevoked, unspecified_⟩ :=
      udpSplitEnds_unspecified (udp := udp) (table.checks slot row read) ends
    obtain ⟨srcPort, dstPort, same_, _⟩ := udpSplitEnds_source (udp := udp) ends
    have family_ : same_family loc to_.remote.address = ok true := by
      revert same_
      cases loc <;> cases to_.remote.address <;> intro same_ <;> first | rfl | exact same_.elim
    refine ⟨slot, row, es, met, pay, selected.selected, read, view, ?_⟩
    by_cases boot : row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero
    · obtain rfl := iff_.mpr boot
      obtain ⟨rfl, remote, isRemote, nonzero⟩ := unspecified_ rfl
      refine .inr ⟨entry, ⟨slot, remote, row.port, to_.remote.port, entry.hop_limit, entry.df_mode, data.val, nonzero,
        srcPort, dstPort⟩, boot.1, boot.2, selected, rfl, isRemote, rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact table.push rows.count read rows.wrote rows.other (by rw [frame]) view queued.view queued.older family_
        (.inr ⟨_, _, rfl, rfl, ⟨.inl rfl, rfl, isRemote, rfl, queued.newest, rfl⟩,
          table.mode (.inr ⟨slot, row, read, boot.1⟩)⟩)
    · refine .inl ⟨boot, ?_⟩
      have done_ := table.push (added := []) rows.count read rows.wrote rows.other (by rw [frame]) view queued.view queued.older family_
        (.inl ⟨rfl, by
          rintro ⟨_, _, _, _, _, is_, two⟩
          obtain rfl := (Entry.Outbound.inj is_).2.1
          rcases two with two | two
          · exact boot (iff_.mp two)
          · exact notRevoked two⟩)
      rwa [List.append_nil] at done_

/-- An accepted `send_written`: the record it adds, last on its row, or none. The record has
the octets that lie in the run at this call, and the permission, source port, hop limit and
DF mode of this call. -/
theorem bootstrapUdp_send_written {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {n : Usize} {entries : List BootstrapUdpTracked}
    (table : BootstrapUdpTable (memOf udp) n before.udp entries)
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before st handle = ok (.Ok (), after)) :
    ∃ slot entry row es met pay, UdpSplitEntryAt udp before handle slot entry ∧
      (rowsOf udp).row before.udp.rows slot = ok (some row) ∧ UdpTxView (memOf udp) row.tx es met pay ∧
      ((¬ (row.bootstrap = .Acquiring ∧ entry.pending.to.local = some bootstrapUdpZero) ∧
          BootstrapUdpTable (memOf udp) n after.udp entries) ∨
        ∃ occ, row.bootstrap = .Acquiring ∧ entry.pending.to.local = some bootstrapUdpZero ∧
          occ.slot = slot ∧ entry.pending.to.remote.address = .V4 occ.remote ∧ occ.srcPort = row.port ∧
          occ.dstPort = entry.pending.to.remote.port ∧ occ.hop = entry.hop_limit ∧ occ.df = entry.df_mode ∧
          occ.payload = udpRunAt pay.val entry.pending.place.val entry.pending.len.val ∧
          BootstrapUdpTable (memOf udp) n after.udp (entries ++ [⟨occ, es.length, .Unspecified⟩])) := by
  cases udpSockets_send_written_call storage entriesLaw ran with
  | @queued _ slot entry row tx loc check selected _ placed _ appended rows _ frame found _ =>
    have ends := udpSendEnds_taken found
    have read := rows.read
    obtain ⟨es, met, pay, view⟩ := table.views slot row read
    obtain ⟨waited, met', pay', view', _, kept, bytes_, _⟩ := appended.view view
    obtain ⟨iff_, notRevoked, unspecified_⟩ :=
      udpSplitEnds_unspecified (udp := udp) (table.checks slot row read) ends
    obtain ⟨srcPort, dstPort, same_, _⟩ := udpSplitEnds_source (udp := udp) ends
    have family_ : same_family loc entry.pending.to.remote.address = ok true := by
      revert same_
      cases loc <;> cases entry.pending.to.remote.address <;> intro same_ <;> first | rfl | exact same_.elim
    refine ⟨slot, entry, row, es, met, pay, selected, read, view, ?_⟩
    by_cases boot : row.bootstrap = .Acquiring ∧ entry.pending.to.local = some bootstrapUdpZero
    · obtain rfl := iff_.mpr boot
      obtain ⟨rfl, remote, isRemote, nonzero⟩ := unspecified_ rfl
      refine .inr ⟨⟨slot, remote, row.port, entry.pending.to.remote.port, entry.hop_limit, entry.df_mode,
        udpRunAt pay.val entry.pending.place.val entry.pending.len.val, nonzero, srcPort, dstPort⟩, boot.1, boot.2, rfl,
        isRemote, rfl, rfl, rfl, rfl, rfl, ?_⟩
      exact table.push rows.count read rows.wrote rows.other (by rw [frame]) view view' kept family_
        (.inr ⟨_, _, rfl, rfl, ⟨.inl rfl, rfl, isRemote, rfl, bytes_, rfl⟩,
          table.mode (.inr ⟨slot, row, read, boot.1⟩)⟩)
    · refine .inl ⟨boot, ?_⟩
      have done_ := table.push (added := []) rows.count read rows.wrote rows.other (by rw [frame]) view view' kept family_
        (.inl ⟨rfl, by
          rintro ⟨_, _, _, _, _, is_, two⟩
          obtain rfl := (Entry.Outbound.inj is_).2.1
          rcases two with two | two
          · exact boot (iff_.mp two)
          · exact notRevoked two⟩)
      rwa [List.append_nil] at done_

end StackGlue.Poll
