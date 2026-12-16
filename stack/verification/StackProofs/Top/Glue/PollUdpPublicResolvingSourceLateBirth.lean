import StackProofs.Top.Glue.PollUdpPublicResolvingSourceLateEntry
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeStorage

/-! # `send_written` makes the late entry

The check it queues is the one in the room. Whether the entry is late is read from the
host fields at `send_written`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- A row's own two checks are true of the host `u` keeps: `.Held` only where the native
check answers it now, for the address the row is bound to or for zero. -/
def UdpRowHeldTrue (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) (row : Socket U P) : Prop :=
  ∀ local_, (row.address = some local_ ∨ row.address = none ∧ unspecified local_ = ok true) →
    udpKeptCheck row local_ = .Held → udpCheckNow mem u local_ = ok .Held

/-- Where the room's check comes from: an accepted `send_room` puts `.Held` in the room
only when the native check answers it at that moment. -/
theorem udpSockets_send_room_held {before : UdpSocks} {row : Socket U P} {to_ : sockets.udp.UdpTo} {len : Usize}
    {loc rem : addresses.Address} (true_ : UdpRowHeldTrue (memOf udp) before.udp row)
    (found : udpSplitEnds udp before row to_ len = ok (.Ok (loc, rem, .Held))) :
    udpCheckNow (memOf udp) before.udp loc = ok .Held ∧ same_family loc rem = ok true := by
  obtain ⟨_, _, _, family, _, source⟩ := udpSplitEnds_source found
  refine ⟨?_, by cases loc <;> cases rem <;> first | rfl | exact family.elim⟩
  cases source with
  | bound _ at_ checked => exact true_ loc (.inl at_) checked.symm
  | wildcard _ at_ zero checked =>
    refine true_ loc (.inr ⟨at_, ?_⟩) checked.symm
    rw [zero]; cases to_.remote.address <;> simp [udpZeroLike, unspecified, lift] <;> decide
  | inCall _ checked =>
    have done_ : ∀ bound, (row.address = none → unspecified loc = ok bound) →
        (∀ x, row.address = some x → bound_to (some x) loc = ok bound) →
        (bound = true → udpKeptCheck row loc = .Held) → bound = true →
        udpCheckNow (memOf udp) before.udp loc = ok .Held := by
      intro bound none_ some_ kept yes
      subst yes
      refine true_ loc ?_ (kept rfl)
      cases address : row.address with
      | none => exact .inr ⟨rfl, none_ address⟩
      | some x =>
        have reads := some_ x address
        rw [UdpLayerSim.bound_to_some_eq] at reads
        exact .inl (congrArg some (by simpa using Library.ok_inj reads))
    unfold Socket.source_of at checked
    have last : ∀ {bound : Bool} {r : Result SourceCheck}, (bound = true → r = ok (udpKeptCheck row loc)) →
        (bound = false → r = ok .Unchecked) → r = ok .Held →
        bound = true ∧ udpKeptCheck row loc = .Held := by
      intro bound r yes no is_
      cases bound with
      | false => cases Library.ok_inj ((no rfl).symm.trans is_)
      | true => exact ⟨rfl, Library.ok_inj ((yes rfl).symm.trans is_)⟩
    obtain ⟨b, _, checked⟩ := Library.bind_ok_inv checked
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at checked
      obtain ⟨bound, reads, checked⟩ := Library.bind_ok_inv checked
      obtain ⟨yes, kept⟩ := last (bound := bound) (fun h => by rw [h]; cases loc <;> rfl) (fun h => by rw [h]; rfl) checked
      exact done_ bound (fun h => by rw [h] at reads; exact reads) (fun x h => by rw [h] at reads; exact reads)
        (fun _ => kept) yes
    | true =>
      simp only [↓reduceIte] at checked
      obtain ⟨b1, _, checked⟩ := Library.bind_ok_inv checked
      cases b1 with
      | true => simp only [↓reduceIte] at checked; cases Library.ok_inj checked
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at checked
        obtain ⟨bound, reads, checked⟩ := Library.bind_ok_inv checked
        obtain ⟨yes, kept⟩ := last (bound := bound) (fun h => by rw [h]; cases loc <;> rfl) (fun h => by rw [h]; rfl) checked
        exact done_ bound (fun h => by rw [h] at reads; exact reads) (fun x h => by rw [h] at reads; exact reads)
          (fun _ => kept) yes

private theorem udpSockets_send_written_host (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (answer, after)) :
    after.udp.source4 = before.udp.source4 ∧ after.udp.source6 = before.udp.source6 ∧
      after.udp.addresses = before.udp.addresses := by
  cases udpSockets_send_written_call storage entriesLaw ran with
  | invalidHandle => exact ⟨rfl, rfl, rfl⟩
  | noRoom _ _ _ frame | noRow _ _ _ _ frame | moved _ _ _ _ _ _ _ frame | queued _ _ _ _ _ _ _ frame =>
    rw [frame]; exact ⟨rfl, rfl, rfl⟩

/-- A taken `send_written` whose room holds `.Held`: the new entry, last on its row, is
marked `.Held` whatever the host has now. It is late exactly when the native check does
not answer `.Held` any more. The host fields are not written. -/
theorem UdpRoomLive.written_held (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp before handle slot row pending written) (source : pending.source = .Held)
    (family : same_family pending.local pending.remote = ok true)
    (ran : sockets.udp_calls.UdpSockets.send_written udp before handle = ok (.Ok (), after)) :
    ∃ k m, UdpQueuedAt (memOf udp) after.udp slot k m ∧ UdpHeldEntry m ∧ m.local = pending.local ∧
      m.remote = pending.remote ∧ m.port = pending.port ∧ k = row.tx.len.val ∧
      (UdpLateEntry (memOf udp) after.udp m ↔ udpCheckNow (memOf udp) before.udp pending.local = ok .Unchecked) := by
  obtain ⟨q, es, met, pay, view, found, aged⟩ := live.home
  obtain ⟨_, es', met', now, _, _⟩ := aged.view view
  have placed := aged.place view found
  obtain ⟨after', answer⟩ := live.commit storage entriesLaw
  split at answer
  · obtain ⟨other, _⟩ := answer
    cases (Library.ok_pair_inj (ran.symm.trans other)).1
  rename_i stays
  obtain ⟨same_, entry, tx, octets, _, pend, rows, appended, _, _⟩ := answer
  obtain rfl := (Library.ok_pair_inj (ran.symm.trans same_)).2
  have there : udpTxPlace (memOf udp) row.tx pending.len = ok (some pending.place) := by
    refine placed.trans (congrArg (fun p => ok (some p)) ?_)
    split
    · rename_i zero
      by_contra h
      exact stays ⟨zero, fun p => h p.symm⟩
    · rfl
  have fields := udpSockets_send_written_host storage entriesLaw ran
  obtain ⟨met'', view'⟩ := appended.view (m := udpSplitMeta row entry) now (by
    show udpTxPlace (memOf udp) row.tx entry.pending.len = ok (some entry.pending.place)
    rw [pend]; exact there)
  refine ⟨es'.length, udpSplitMeta row entry, ⟨_, _, _, _, rows.wrote, view', by simp⟩,
    ⟨⟨row.port, 0#u8, entry.hop_limit, entry.df_mode, ?_⟩, ?_⟩, ?_, ?_, ?_, now.len.symm, ?_⟩
  · show Entry.Outbound row.port entry.pending.source 0#u8 entry.hop_limit entry.df_mode = _
    rw [pend, source]
  · show same_family entry.pending.local entry.pending.remote = _
    rw [pend]; exact family
  · show entry.pending.local = _; rw [pend]
  · show entry.pending.remote = _; rw [pend]
  · show entry.pending.port = _; rw [pend]
  · have place_ : (udpSplitMeta row entry).local = pending.local := by
      show entry.pending.local = _; rw [pend]
    have host : udpCheckNow (memOf udp) after.udp = udpCheckNow (memOf udp) before.udp := by
      unfold udpCheckNow; rw [fields.1, fields.2.1, fields.2.2]
    rw [← host, ← place_]
    refine ⟨fun late => late.gone, fun gone => ⟨⟨⟨row.port, 0#u8, entry.hop_limit, entry.df_mode, ?_⟩, ?_⟩, gone⟩⟩
    · show Entry.Outbound row.port entry.pending.source 0#u8 entry.hop_limit entry.df_mode = _
      rw [pend, source]
    · show same_family entry.pending.local entry.pending.remote = _
      rw [pend]; exact family

end StackGlue.Poll
