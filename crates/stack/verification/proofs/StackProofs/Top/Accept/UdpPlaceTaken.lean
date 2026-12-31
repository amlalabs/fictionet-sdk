import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.StandsWith
import StackProofs.Top.Accept.UdpFits
import StackProofs.Top.Accept.UdpWaiting
import StackProofs.Top.Glue.PollPublicUdpAddFull
import StackProofs.Top.Glue.PollReturnsUdpReceive

/-! # The places for UDP sockets, by the records

There are as many as rows (`udpPlacesNow_eq`), and a row that `add_udp` passed over is a place that the text calls
taken. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_layer_udp.memory (QueueSizes)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat} {r : Records}
  {m : PublicModel p}

theorem udpPlacesNow_eq (reached : PublicReached p before m) (records : RecordsOf n m r)
    (holds : StackAcceptJoin.HoldsSettings s m) :
    udpPlacesNow s r = m.udpRows.val := by
  rw [holds.udpRows reached, udpPlacesNow, Records.udpMade, records.udpRun]

theorem StandsWith.udp_place_taken (stands : StandsWith o s n before m g r) {row : U32}
    (taken : UdpSlotTaken p.udp before.sockets.udp (UScalar.cast .Usize row)) : UdpPlaceTaken r g row := by
  obtain ⟨entries, entry, read, found, why⟩ := taken
  have at_ : UdpEntryAt before.sockets row entry := ⟨entries, read, by
    rw [slice_getElem?_eq_val, handleRow_val] at found; exact found⟩
  rcases why with named | ⟨socket, there, waits⟩ | spent
  · obtain ⟨_, read', length, -, facts⟩ := stands.reached.udp.carrier.table.backing
    cases Library.ok_inj (read.symm.trans read')
    have fact := facts _ entry (length ▸ (List.getElem?_eq_some_iff.mp found).1) found
    rw [named] at fact
    exact .inl ⟨⟨entry.tag, row⟩, (stands.program.udps _).mpr ⟨entry, fact.2.2, at_, rfl⟩, rfl⟩
  · obtain ⟨_, _, _, _, tx⟩ := stands.reached.udpQueuesRead _ _ there
    have many := waiting_length stands.reached stands.records stands.unowed there tx
    refine .inr (.inl ⟨_, handleRow_val row, fun none_ => ?_⟩)
    rw [none_] at many
    exact waits (UScalar.eq_of_val_eq many)
  · refine .inr (.inr ?_)
    rw [← stands.program.udpRows row entry at_]
    exact u32_max_val ▸ Nat.le_of_not_lt spent

/-- Each place has queues of some size. -/
theorem udp_row_sizes (reached : PublicReached p before m) {slot : Usize} (inside : slot.val < m.udpRows.val) :
    ∃ sizes, Udp.queue_sizes (udpMemOf p.udp) before.sockets.udp.udp slot = ok (some sizes) ∧
      sizes.payload_bytes.val < Usize.max := by
  obtain ⟨row, read⟩ := udp_row_found reached inside
  obtain ⟨⟨_, places, octets, view, -⟩, -⟩ := reached.udpQueuesRead _ _ read
  refine ⟨_, StackEffect.udpQueueSizes_iff.mpr ⟨row, read, UdpLayerSim.sizes_of_reads view.hmeta view.hpay⟩, ?_⟩
  have := view.fitsP
  rw [UdpLayerRfc.slice_len_val]
  scalar_tac

/-- A place that did not suit a new socket is taken, or its queues are smaller. Places that take their queues at an open
are asked for none. -/
private theorem StandsWith.udp_unsuited (stands : StandsWith o s n before m g r) {swept : p.UdpTable}
    (sweep : sockets.udp.UdpSockets.sweep_leaving p.udp before.sockets.udp = ok swept) {least : QueueSizes}
    (none_ : ∀ at_ sizes, ¬ StackEffect.UdpRowSuits p.udp swept least at_ sizes) (asks : p.udp.AT_OPEN = ok true → least = .NONE)
    {row : U32} (inside : row.val < udpPlacesNow s r) :
    UdpPlaceTaken r g row ∨ ∃ sizes,
      Udp.queue_sizes (udpMemOf p.udp) before.sockets.udp.udp (UScalar.cast .Usize row) = ok (some sizes) ∧
      ¬ (least.entries.val ≤ sizes.entries.val ∧ least.payload_bytes.val ≤ sizes.payload_bytes.val) := by
  have table := stands.reached.udp.carrier.table
  have laws := p.storage.udpLayer
  obtain ⟨_, again, sweep', -⟩ := udpSockets_sweep_leaving_table laws p.storage.udpEntries p.storage.udpMemory table
  cases Library.ok_inj (sweep.symm.trans again)
  have inside : (UScalar.cast .Usize row : Usize).val < m.udpRows.val := by
    rwa [handleRow_val, ← udpPlacesNow_eq stands.reached stands.records stands.holds]
  obtain ⟨sizes, has, short⟩ := udp_row_sizes stands.reached inside
  exact (sweep'.unsuited laws p.storage.udpMemory p.storage.udpEntries table inside (none_ _) asks has short).imp
    stands.udp_place_taken (⟨sizes, has, ·⟩)

/-- Where no place suits a socket that asks for nothing, each is taken. -/
theorem StandsWith.udp_places_taken (stands : StandsWith o s n before m g r) {swept : p.UdpTable}
    (sweep : sockets.udp.UdpSockets.sweep_leaving p.udp before.sockets.udp = ok swept)
    (none_ : ∀ at_ sizes, ¬ StackEffect.UdpRowSuits p.udp swept .NONE at_ sizes) {row : U32}
    (inside : row.val < udpPlacesNow s r) :
    UdpPlaceTaken r g row :=
  (stands.udp_unsuited sweep none_ (fun _ => rfl) inside).resolve_right fun ⟨_, _, small⟩ => small (by simp [QueueSizes.NONE])

/-- A call that takes no datagram and ends none leaves a taken place taken. -/
theorem UdpPlaceTaken.and {more : Records} {row : U32} (taken : UdpPlaceTaken r g row) (accepted : acceptedIn more.udpLog = [])
    (ended : more.ended = []) : UdpPlaceTaken (r.and more) g row := by
  have same_ slot : waiting (r.and more) slot = waiting r slot := by
    have all : acceptedIn (r.and more).udpLog = acceptedIn r.udpLog := by
      simp_all [Records.and, acceptedIn]
    have over : (r.and more).ended = r.ended := by rw [Records.and, ended, List.append_nil]
    rw [waiting, waiting, all, over]
  exact taken.imp_right (.imp_left (.imp fun slot => .imp_right (same_ slot ▸ ·)))

/-- `add_udp` answers no for a reason that the text names, on the record after the call. -/
theorem StandsWith.no_udp_place (stands : StandsWith o s n before m g r) {more : Records} {rows : Usize}
    {buffers : sockets.layout.UdpBuffers} {e : sockets.Full} {added : p.Sockets}
    (ran : sockets.SocketSet.add_udp p.tcp p.udp before.sockets buffers = ok (.Err e, added))
    (counted : (udpRowsOf p.udp).count added.udp.udp.rows = ok rows) (now : udpPlacesNow s (r.and more) = rows.val)
    (accepted : acceptedIn more.udpLog = []) (ended : more.ended = []) :
    NoUdpPlace s (r.and more) g (fun no => ∃ asked, (before.sockets.udp.leaving = 0#usize → asked = before.sockets.udp) ∧
      UdpStorageDenies asked added.udp no) buffers := by
  have table := stands.reached.udp.carrier.table
  have laws := p.storage.udpLayer
  obtain ⟨add, -⟩ := socketSet_add_udp_native_exact laws p.storage.udpEntries p.storage.udpMemory table ran
  generalize added.udp = last at add counted ⊢
  cases add with
  | misfit asked unfit =>
    cases Library.ok_inj asked
    exact .misfit fun fit => unfit (udpBuffersFit_iff.mp fit)
  | @full _ swept _ asked fit sweep _ _ why =>
    cases Library.ok_inj asked
    obtain ⟨_, again, sweep', -, occupied, -⟩ := udpSockets_sweep_leaving_table laws p.storage.udpEntries p.storage.udpMemory table
    cases Library.ok_inj (sweep.symm.trans again)
    have still (none_ : before.sockets.udp.leaving = 0#usize) : swept = before.sockets.udp := by
      simpa [StackEffect.UdpSwept, none_] using sweep'.symm
    have places (same_ : rows.val = m.udpRows.val) : udpPlacesNow s (r.and more) = udpPlacesNow s r :=
      now.trans (same_.trans (udpPlacesNow_eq stands.reached stands.records stands.holds).symm)
    cases why with
    | kept keeps none_ =>
      have keeps' := Library.ok_inj (stands.sizes.atOpen.symm.trans keeps)
      have places := places (congrArg _ (Library.ok_inj (counted.symm.trans occupied.rowCount)))
      refine .taken (fun row inside =>
        (stands.udp_unsuited sweep (none_ · ·) (fun gives => nomatch Library.ok_inj (keeps.symm.trans gives))
        (places ▸ inside)).imp (·.and accepted ended) fun ⟨sizes, has, small⟩ ⟨_, at_⟩ => small ?_)
        fun gives => nomatch keeps'.symm.trans gives
      rw [UdpQueuesAt, keeps'] at at_
      obtain ⟨rfl, entries, octets⟩ := at_
      obtain ⟨_, there, _⟩ := StackEffect.udpQueueSizes_iff.mp has
      have own := (stands.sizes.udpPlaces keeps' _ _ there).read there
      rw [handleRow_val] at own
      cases Library.ok_inj (has.symm.trans own)
      exact ⟨entries, octets⟩
    | full gives none_ grew =>
      obtain ⟨_, _, again, grown⟩ := udpSockets_grow_exact laws.rows p.storage.udpMemory occupied.rowCount
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans grew)
      obtain ⟨_, again, same_⟩ := grown.count occupied.rowCount
      cases Library.ok_inj (counted.symm.trans again)
      have places := places same_
      refine .taken (fun row inside => .inl ((stands.udp_places_taken sweep (none_ · ·) (places ▸ inside)).and accepted ended))
        fun _ => ?_
      rcases udpSockets_grow_refused grew with no | ⟨-, _, again, many⟩
      · exact .inl ⟨swept, still, .place gives no⟩
      · cases Library.ok_inj (again.symm.trans occupied.rowCount)
        exact .inr (places ▸ udpPlacesNow_eq stands.reached stands.records stands.holds ▸ many)
    | memory gives places refused =>
      exact .memory (Library.ok_inj (stands.sizes.atOpen.symm.trans gives)) (udpBuffersFit_iff.mpr fit)
        ⟨swept, still, .queues gives places refused⟩

end StackAccept
