import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapFrame
import StackProofs.Top.Glue.PollPublicUdpSplitSendWritten
import StackProofs.Top.Glue.PollPublicUdpSplitSendSource
import UdpLayer.Lemmas.Sim.Bind

/-! # The sends that queue a datagram from 0.0.0.0

`send_slice` queues one when the socket holds the permission and the caller names
0.0.0.0. `send_written` queues one when its reservation was made so and stands. -/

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
    (plain : UdpRowChecksPlain row) {loc : addresses.Address} {check : SourceCheck}
    (ran : Socket.source_of refM mutM refP mutP row loc = ok check) :
    (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ loc = bootstrapUdpZero) ∧ check ≠ .Revoked := by
  have kept : (do
      let bound ← (match (generalizing := false) row.address with
        | none => unspecified loc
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

/-- When native code gives a send the check `.Unspecified`: exactly when the socket
holds the permission and the caller names 0.0.0.0. -/
theorem udpSplitEnds_unspecified {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize} {loc rem : addresses.Address} {check : SourceCheck}
    (plain : UdpRowChecksPlain row)
    (found : udpSplitEnds udp table row to_ len = ok (.Ok (loc, rem, check))) :
    (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) ∧
      check ≠ .Revoked ∧
      (check = .Unspecified → loc = bootstrapUdpZero ∧ ∃ r, to_.remote.address = .V4 r ∧ rem = .V4 r ∧
        core.num.U32.from_be_bytes r ≠ 0#u32) := by
  obtain ⟨_, _, rfl, family, _, source⟩ := udpSplitEnds_source found
  have which : (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) ∧
      check ≠ .Revoked ∧ (check = .Unspecified → loc = bootstrapUdpZero) := by
    have kept : to_.local = none → check = udpKeptCheck row loc →
        (check = .Unspecified ↔ row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero) ∧
          check ≠ .Revoked ∧ (check = .Unspecified → loc = bootstrapUdpZero) := by
      intro asked is_
      have two : check = .Unchecked ∨ check = .Held := by
        rw [is_]; cases loc <;> [exact plain.1; exact plain.2]
      rcases two with rfl | rfl <;> simp [asked]
    cases source with
    | inCall asked checked =>
      obtain ⟨iff_, no⟩ := source_of_unspecified plain checked
      refine ⟨iff_.trans (by rw [asked, Option.some.injEq]), no, fun h => (iff_.mp h).2⟩
    | bound asked _ checked => exact kept asked checked
    | wildcard asked _ _ checked => exact kept asked checked
  refine ⟨which.1, which.2.1, fun is_ => ⟨which.2.2 is_, ?_⟩⟩
  have zero := which.2.2 is_
  unfold udpSplitEnds sockets.udp_calls.ends_of at found
  split at found
  · cases Library.ok_inj found
  cases remote : to_.remote.address with
  | V6 r => rw [zero, remote] at family; exact family.elim
  | V4 r =>
    simp only [remote, lift, Std.bind_ok] at found
    split at found
    · cases Library.ok_inj found
    rename_i nonzero
    exact ⟨r, rfl, rfl, by simpa using nonzero⟩

/-- An accepted `send_slice`: the record it adds, last on its row, or none. -/
theorem bootstrapUdp_send_slice {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (memOf udp))
    (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8}
    {to_ : sockets.udp.UdpTo} {n : Usize} {entries : List BootstrapUdpTracked}
    (table : BootstrapUdpTable (memOf udp) n before.udp entries)
    (ran : sockets.udp_calls.UdpSockets.send_slice udp before handle data to_ = ok (.Ok (), after)) :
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
  have laws := storage.rows
  unfold sockets.udp_calls.UdpSockets.send_slice at ran
  obtain ⟨r, named, ran⟩ := Library.bind_ok_inv ran
  cases r with
  | Err _ => cases (Prod.mk.inj (Library.ok_inj ran)).1
  | Ok slot =>
  dsimp only at ran
  obtain ⟨entriesOld, entriesBack, readEs, mutEs, _⟩ := entriesLaw before.entries
  obtain ⟨entry, selected⟩ := udpSplitEntryAt_of_row_of readEs named
  obtain ⟨_, readEs', at_⟩ := selected.read
  obtain rfl := Library.ok_inj (readEs.symm.trans readEs')
  have here : entriesOld[slot]? = some entry := at_
  rw [mutEs, Std.bind_ok] at ran
  simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, here] at ran
  obtain ⟨o, back, read, mutable⟩ := laws.1 before.udp.rows slot
  rw [mutable, Std.bind_ok] at ran
  simp only [uncurry_apply_pair] at ran
  cases o with
  | none => cases (Prod.mk.inj (Library.ok_inj ran)).1
  | some row =>
  obtain ⟨found, ends, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err why =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨given, residual, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ran)
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at residual
  | Ok three =>
  obtain ⟨loc, rem, check⟩ := three
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at ran
  obtain ⟨⟨taken, tx⟩, push, ran⟩ := Library.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  cases taken with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    cases (Prod.mk.inj (Library.ok_inj ran)).1
  | true =>
  simp only [↓reduceIte] at ran
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
  obtain ⟨es, met, pay, view⟩ := table.views slot row read
  have room : pay.length + data.length ≤ Usize.max := by
    have placed := push
    unfold Queue.push at placed
    obtain ⟨⟨place, _⟩, reserve, placed⟩ := Library.bind_ok_inv placed
    cases place with
    | none => cases (Prod.mk.inj (Library.ok_inj placed)).1
    | some place =>
      unfold Queue.reserve at reserve
      obtain ⟨place', at_, reserve⟩ := Library.bind_ok_inv reserve
      cases place' with
      | none => cases (Prod.mk.inj (Library.ok_inj reserve)).1
      | some place' =>
        have fits := (udpPlace_placement view at_).fits
        have size := UdpLayerRfc.slice_len_val data
        have most := view.fitsP
        omega
  obtain ⟨taken, tx', out⟩ := push_tx_view _ _ _ _ (UdpLayerRfc.Lawful.of_chain storage.metas)
    (UdpLayerRfc.Lawful.of_chain storage.payload) view loc rem to_.remote.port
    (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) data room
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (push.symm.trans out.call))
  obtain ⟨place, met', pay', queued⟩ := out.queued rfl
  have wrote := udpSplitRowWritten_of_back (udp := udp) laws mutable { row with tx := tx }
  have plain := table.checks slot row read
  obtain ⟨iff_, notRevoked, unspecified_⟩ := udpSplitEnds_unspecified (udp := udp) (table := before) plain ends
  obtain ⟨srcPort, dstPort, _, same_, _⟩ := udpSplitEnds_source (udp := udp) (table := before) ends
  have family_ : same_family loc rem = ok true := by
    cases loc <;> cases rem <;> first | rfl | exact same_.elim
  refine ⟨slot, row, es, met, pay, named, read, view, ?_⟩
  by_cases boot : row.bootstrap = .Acquiring ∧ to_.local = some bootstrapUdpZero
  · obtain rfl := iff_.mpr boot
    obtain ⟨rfl, remote, isRemote, rfl, nonzero⟩ := unspecified_ rfl
    refine .inr ⟨entry, ⟨slot, remote, row.port, to_.remote.port, entry.hop_limit, entry.df_mode, data.val, nonzero,
      srcPort, dstPort⟩, boot.1, boot.2, selected, rfl, isRemote, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact table.push (u' := { before.udp with rows := back (some { row with tx := tx }) }) wrote.count read wrote.wrote wrote.other rfl view queued.view queued.keeps family_
      (.inr ⟨_, _, rfl, rfl, ⟨.inl rfl, rfl, rfl, rfl, queued.reads, rfl⟩,
        table.mode (.inr ⟨slot, row, read, boot.1⟩)⟩)
  · refine .inl ⟨boot, ?_⟩
    have done_ := table.push (added := [])
      (u' := { before.udp with rows := back (some { row with tx := tx }) }) wrote.count read wrote.wrote wrote.other rfl view queued.view queued.keeps family_
      (.inl ⟨rfl, by
        rintro ⟨_, _, _, _, _, is_, two⟩
        obtain ⟨_, rfl, _⟩ := by simpa using is_
        rcases two with two | two
        · exact boot (iff_.mp two)
        · exact notRevoked two⟩)
    rwa [List.append_nil] at done_

/-- A reservation `send_room` made from 0.0.0.0 under the permission. -/
structure UdpBootstrapReserved (pending : sockets.udp.Pending) : Prop where
  source : pending.source = .Unspecified
  localEq : pending.local = bootstrapUdpZero
  remote : ∃ r, pending.remote = .V4 r ∧ core.num.U32.from_be_bytes r ≠ 0#u32
  port : pending.port ≠ 0#u16

theorem udpBootstrapReserved_of_room {udp : sockets.UdpMemory UM UE U P Rows Addr} {table : UdpSocks}
    {row : Socket U P} {to_ : sockets.udp.UdpTo} {len place : Usize} {loc rem : addresses.Address}
    (plain : UdpRowChecksPlain row)
    (found : udpSplitEnds udp table row to_ len = ok (.Ok (loc, rem, .Unspecified))) :
    UdpBootstrapReserved ⟨loc, rem, to_.remote.port, .Unspecified, place, len⟩ := by
  obtain ⟨zero, r, _, is_, nonzero⟩ := (udpSplitEnds_unspecified plain found).2.2 rfl
  exact ⟨rfl, zero, ⟨r, is_, nonzero⟩, (udpSplitEnds_source found).2.1⟩

/-- An accepted `send_written` of such a reservation, on a row still bound: the record
it adds has the octets that lie in the run at this call, and the source port, hop limit
and DF mode of this call. -/
theorem bootstrapUdp_send_written {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : UdpSocks}
    {handle : sockets.UdpHandle} {n slot : Usize} {row : Socket U P} {entry : sockets.UdpEntry}
    {entries : List BootstrapUdpTracked} (table : BootstrapUdpTable (memOf udp) n before.udp entries)
    (selected : UdpSplitEntryAt udp before handle slot entry) (reserved : UdpBootstrapReserved entry.pending)
    (read : (rowsOf udp).row before.udp.rows slot = ok (some row)) (bound : row.port ≠ 0#u16)
    (on : BootstrapMode.acquiring (memOf udp) before.udp.bootstrap = ok true)
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (.Ok (), after)) :
    ∃ occ es met pay, UdpTxView (memOf udp) row.tx es met pay ∧ occ.slot = slot ∧
      entry.pending.remote = .V4 occ.remote ∧ occ.srcPort = row.port ∧ occ.dstPort = entry.pending.port ∧
      occ.hop = entry.hop_limit ∧ occ.df = entry.df_mode ∧
      occ.payload = udpRunAt pay.val entry.pending.place.val entry.pending.len.val ∧
      BootstrapUdpTable (memOf udp) n after.udp (entries ++ [⟨occ, es.length, .Unspecified⟩]) := by
  cases udpSockets_send_written_call storage entriesLaw ran with
  | @queued _ slot' entry' row' tx selected' _ placed _ appended rows _ frame =>
    obtain ⟨rfl, rfl⟩ := selected.unique selected'
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans rows.read))
    obtain ⟨es, met, pay, view⟩ := table.views _ row read
    obtain ⟨met', view'⟩ := appended.view view placed
    obtain ⟨remote, isRemote, nonzero⟩ := reserved.remote
    refine ⟨⟨slot', remote, row.port, entry'.pending.port, entry'.hop_limit, entry'.df_mode,
      udpRunAt pay.val entry'.pending.place.val entry'.pending.len.val, nonzero, bound, reserved.port⟩, es, met, pay,
      view, rfl, isRemote, rfl, rfl, rfl, rfl, rfl, ?_⟩
    refine table.push rows.count read rows.wrote rows.other (by rw [frame]) view view' (fun _ _ => rfl)
      (by show same_family entry'.pending.local entry'.pending.remote = _; rw [reserved.localEq, isRemote]; rfl)
      (.inr ⟨_, _, rfl, rfl, ⟨.inl rfl, reserved.localEq, isRemote, rfl, rfl, ?_⟩, on⟩)
    show Entry.Outbound row.port entry'.pending.source 0#u8 entry'.hop_limit entry'.df_mode = _
    rw [reserved.source]

end StackGlue.Poll
