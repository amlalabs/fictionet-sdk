import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPermit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd
import StackProofs.Top.Glue.PollPublicMaintenanceReceipt

/-! # Every public call, as one of four effects on the UDP table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What a call did to the table. `ends` says whose room it ended and `gives` whom it
gave one. A call that is in neither for a standing room left it alone. -/
inductive UdpCallEffect (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) (capacity : Usize)
    (ends : sockets.UdpHandle → sockets.udp.Pending → Prop) (gives : sockets.UdpHandle → Prop) : Prop
  /-- No room was taken. Where `ends` holds there was none. -/
  | steady (kept : UdpTableSteady udp before after)
      (nothing : ∀ handle pending, ends handle pending → ∀ slot row written,
        ¬ UdpRoomLive udp before handle slot row pending written)
  /-- The scan of `add`. -/
  | added (kept : UdpTableAdded udp before after) (occupied : UdpSocketOccupiedTable udp after capacity)
      (nothing : ∀ handle pending, ¬ ends handle pending)
  /-- The entry of `h` has no room now. -/
  | ended {h : sockets.UdpHandle} {slot : Usize} {entry next : sockets.UdpEntry}
      (selected : UdpSplitEntryAt udp before h slot entry) (wrote : UdpSlotWritten udp slot entry next before after)
      (occupied : UdpSocketOccupiedTable udp after capacity) (none_ : next.pending.len = core.num.Usize.MAX)
      (mine : ∀ handle pending, ends handle pending → handle = h)
      (own : ends h entry.pending) : UdpCallEffect udp before after capacity ends gives
  /-- The entry of `h` has a new room. -/
  | gave {h : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {pending : sockets.udp.Pending}
      (selected : UdpSplitEntryAt udp before h slot entry)
      (wrote : UdpSlotWritten udp slot entry (udpEntryReserved entry pending) before after)
      (occupied : UdpSocketOccupiedTable udp after capacity) (nothing : ∀ handle pending, ¬ ends handle pending)
      (got : gives h) : UdpCallEffect udp before after capacity ends gives

/-- A handle is its tag and its row. -/
theorem udpHandle_unique {table : UdpSocks} {a b : sockets.UdpHandle} {slot : Usize} {entry entry' : sockets.UdpEntry}
    (x : UdpSplitEntryAt udp table a slot entry) (y : UdpSplitEntryAt udp table b slot entry') :
    a = b ∧ entry = entry' := by
  obtain ⟨_, read, at_⟩ := x.read
  obtain ⟨_, read', at'⟩ := y.read
  obtain rfl := Library.ok_inj (read.symm.trans read')
  obtain rfl := Option.some.inj (at_.symm.trans at')
  have tag : a.tag = b.tag := x.tag.symm.trans y.tag
  have row : a.row = b.row := UScalar.eq_of_val_eq (x.row.symm.trans y.row)
  cases a; cases b
  simp only [sockets.UdpHandle.mk.injEq]
  exact ⟨⟨tag, row⟩, trivial⟩

theorem UdpCallEffect.room {before after : UdpSocks} {capacity : Usize} {ends gives}
    (effect : UdpCallEffect udp before after capacity ends gives) (table : UdpSocketOccupiedTable udp before capacity)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize} {row : Socket U P}
    {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp before handle slot row pending written) :
    (¬ ends handle pending → ¬ gives handle → ∃ next, UdpRowAged (memOf udp) row next ∧
      UdpRoomLive udp after handle slot next pending written) ∧
    (ends handle pending → UdpRoomOver udp after handle) := by
  cases effect with
  | steady kept nothing => exact ⟨fun _ _ => kept.live live, fun h => absurd live (nothing _ _ h _ _ _)⟩
  | added kept _ nothing => exact ⟨fun _ _ => kept.live table minted live, fun h => absurd h (nothing _ _)⟩
  | @ended h at_ entry next selected wrote _ none_ mine own =>
    obtain ⟨entry', chosen, isPending⟩ := live.stands.entry
    by_cases here : slot = at_
    · subst here
      obtain ⟨rfl, rfl⟩ := udpHandle_unique chosen selected
      rw [isPending] at own
      exact ⟨fun h => absurd own h, fun _ => wrote.ended selected none_⟩
    · refine ⟨fun _ _ => ⟨row, (UdpRowPolled.refl _).toUdpRowAged, wrote.live live here⟩, fun h => ?_⟩
      obtain rfl := mine _ _ h
      exact absurd (chosen.unique selected).1.symm here
  | @gave h at_ entry room selected wrote _ nothing got =>
    obtain ⟨entry', chosen, _⟩ := live.stands.entry
    refine ⟨fun _ no => ⟨row, (UdpRowPolled.refl _).toUdpRowAged, wrote.live live ?_⟩, fun h => absurd h (nothing _ _)⟩
    rintro rfl
    obtain ⟨rfl, _⟩ := udpHandle_unique chosen selected
    exact no got

theorem UdpCallEffect.over (entriesLaw : EntriesLaw udp) {before after : UdpSocks} {capacity : Usize} {ends gives}
    (effect : UdpCallEffect udp before after capacity ends gives) {handle : sockets.UdpHandle}
    (over : UdpRoomOver udp before handle) (no : ¬ gives handle) : UdpRoomOver udp after handle := by
  cases effect with
  | steady kept => exact kept.over entriesLaw over
  | added kept => exact kept.over entriesLaw over
  | ended _ wrote _ none_ => exact wrote.over over fun _ _ => .inl none_
  | @gave h at_ entry pending selected wrote _ _ got =>
    refine wrote.over over fun row tag => absurd got ?_
    have same_ : handle = h := by
      have tag' : handle.tag = h.tag := tag.symm.trans selected.tag
      have row' : handle.row = h.row := UScalar.eq_of_val_eq (row.symm.trans selected.row)
      cases handle; cases h
      simp only at tag' row'
      rw [tag', row']
    rw [← same_]; exact no

theorem UdpCallEffect.occupied (rows : RowsLawful (rowsOf udp)) {before after : UdpSocks} {capacity : Usize}
    {ends gives} (effect : UdpCallEffect udp before after capacity ends gives)
    (table : UdpSocketOccupiedTable udp before capacity) : UdpSocketOccupiedTable udp after capacity := by
  cases effect with
  | steady kept => exact kept.occupied table rows
  | added _ occupied => exact occupied
  | ended _ _ occupied => exact occupied
  | gave _ _ occupied => exact occupied

theorem UdpCallEffect.reservations (entriesLaw : EntriesLaw udp) (rows : RowsLawful (rowsOf udp))
    {before after : UdpSocks} {capacity : Usize} {ends gives}
    (effect : UdpCallEffect udp before after capacity ends gives) (no : ∀ handle, ¬ gives handle) :
    UdpReservationsKept udp before after := by
  cases effect with
  | steady kept => exact kept.reservations entriesLaw rows
  | added kept => exact kept.reservations entriesLaw rows
  | ended _ wrote _ none_ => exact wrote.entries.kept none_ wrote.rows
  | gave _ _ _ _ got => exact absurd got (no _)

/-- A handle the table refuses has no room. -/
theorem UdpRoomLive.not_refused {table : UdpSocks} {handle : sockets.UdpHandle} {slot : Usize} {row : Socket U P}
    {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp table handle slot row pending written) :
    sockets.udp.UdpSockets.row_of udp table handle ≠ ok (.Err ()) := by
  obtain ⟨_, selected, _⟩ := live.stands.entry
  rw [selected.selected]
  intro h
  cases Library.ok_inj h

/-- One row written: what holds of it and of a row that stays holds of every row. -/
theorem UdpSplitRowWritten.each {before after : Rows} {slot : Usize} {row next : Socket U P}
    (wrote : UdpSplitRowWritten udp before after slot row next) {rel : Socket U P → Socket U P → Prop}
    (stays : ∀ r, rel r r) (one : rel row next) (i : Usize) (old : Socket U P)
    (read : (rowsOf udp).row before i = ok (some old)) :
    ∃ new, (rowsOf udp).row after i = ok (some new) ∧ rel old new := by
  by_cases here : i = slot
  · subst here
    obtain rfl := Option.some.inj (Library.ok_inj (wrote.read.symm.trans read))
    exact ⟨next, wrote.wrote, one⟩
  · exact ⟨old, (wrote.other i here).trans read, stays _⟩

theorem UdpSplitRowWritten.empty {before after : Rows} {slot : Usize} {row next : Socket U P}
    (wrote : UdpSplitRowWritten udp before after slot row next) (i : Usize)
    (read : (rowsOf udp).row before i = ok none) : (rowsOf udp).row after i = ok none := by
  have other : i ≠ slot := by
    rintro rfl
    cases Library.ok_inj (wrote.read.symm.trans read)
  exact (wrote.other i other).trans read

/-- One row written, aged and with its permission. -/
theorem UdpSplitRowWritten.aged {before after : Rows} {slot : Usize} {row next : Socket U P}
    (wrote : UdpSplitRowWritten udp before after slot row next) (aged : UdpRowPolled (memOf udp) row next)
    (permit : row.bootstrap = .Acquiring → next.bootstrap = .Acquiring) : UdpRowsAged (memOf udp) before after :=
  ⟨wrote.count, wrote.each UdpRowPolled.refl aged, wrote.empty, fun i old read held =>
    let ⟨new, now, kept⟩ := wrote.each (rel := fun old new => old.bootstrap = .Acquiring → new.bootstrap = .Acquiring)
      (fun _ h => h) permit i old read
    ⟨new, now, kept held⟩⟩

theorem UdpSplitRowsSame.aged {before after : Rows} (same_ : UdpSplitRowsSame udp before after) :
    UdpRowsAged (memOf udp) before after :=
  ⟨same_.count, fun i row h => ⟨row, (same_.rows i).trans h, .refl _⟩, fun i h => (same_.rows i).trans h,
    fun i row h held => ⟨row, (same_.rows i).trans h, held⟩⟩

theorem udpSendRoom_effect {before last : UdpSocks} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {octets : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS} (seen : UdpSendRoomCall udp before st handle len to_ octets answer last) (set : last.set = before.set)
    (count : last.count = before.count) (sizes : UdpSizesKept before last) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64) :
    UdpCallEffect udp before last capacity (fun _ _ => False)
      (fun h => ∃ written, handle = h ∧ octets = written ∧ ∃ first, answer = .Ok first) := by
  cases seen with
  | invalidHandle | noRow => exact .steady (.refl _) fun _ _ h => h.elim
  | ends _ _ _ kept | unheld _ _ _ _ _ kept | full _ _ _ _ kept =>
    exact .steady (.of_rows set count (by rw [kept.frame]) kept.rows.aged sizes) fun _ _ h => h.elim
  | room selected _ _ _ _ _ rows entries =>
    refine .gave selected ⟨entries, rows.other⟩ ?_ (fun _ _ h => h) ⟨octets, rfl, rfl, _, rfl⟩
    exact UdpSlotWritten.occupied ⟨entries, rows.other⟩ table set count rows.count
      (selected.named table minted) rfl rfl rfl

theorem udpSendWritten_effect {before last : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (seen : UdpSendWrittenCall udp before st handle answer last) (set : last.set = before.set)
    (count : last.count = before.count) {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    (minted : handle.tag ≠ 0#u64) :
    UdpCallEffect udp before last capacity (fun h _ => handle = h) (fun _ => ∃ _ : Slice U8, False) := by
  have none_ : ∀ entry, (udpEntryReserved entry sockets.udp.Pending.NONE).pending.len = core.num.Usize.MAX := by
    intro entry; simp only [udpEntryReserved, sockets.udp.Pending.NONE]
  have mine : ∀ h (_ : sockets.udp.Pending), handle = h → h = handle := fun _ _ h => h.symm
  cases seen with
  | invalidHandle refused =>
    refine .steady (.refl _) fun h _ same_ _ _ _ live => ?_
    have same_ : handle = h := same_
    subst same_
    exact live.not_refused refused
  | @noRoom _ slot _ selected _ entries frame | @noRow _ slot _ selected _ _ entries frame =>
    have rows : ∀ j, j ≠ slot → (rowsOf udp).row last.udp.rows j = (rowsOf udp).row before.udp.rows j :=
      fun _ _ => by rw [frame]
    exact .ended selected ⟨entries, rows⟩ (UdpSlotWritten.occupied ⟨entries, rows⟩ table set count
      (by rw [frame]) (selected.named table minted) rfl rfl rfl) (none_ _) mine rfl
  | moved selected _ _ _ _ rows entries | refused selected _ _ _ _ rows entries =>
    exact .ended selected ⟨entries, fun j _ => rows.rows j⟩ (UdpSlotWritten.occupied ⟨entries, fun j _ => rows.rows j⟩
      table set count rows.count (selected.named table minted) rfl rfl rfl) (none_ _) mine rfl
  | queued selected _ _ _ _ rows entries =>
    exact .ended selected ⟨entries, rows.other⟩ (UdpSlotWritten.occupied ⟨entries, rows.other⟩ table set count
      rows.count (selected.named table minted) rfl rfl rfl) (none_ _) mine rfl

theorem udpSplitSend_effect (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : State}
    (call : NativeUdpSplitSend udp before after) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) (minted : (udpSplitSendHandle call).tag ≠ 0#u64) :
    UdpCallEffect udp before.sockets.udp after.sockets.udp capacity (fun handle _ => UdpSplitSendEnds call handle)
      (fun handle => ∃ written, UdpSplitSendGives call handle written) := by
  have keeps := call.keeps storage entriesLaw
  have set : after.sockets.udp.set = before.sockets.udp.set := by rw [keeps.table]
  have count : after.sockets.udp.count = before.sockets.udp.count := by rw [keeps.table]
  have seen := call.observed storage entriesLaw
  cases call with
  | room => exact udpSendRoom_effect seen set count (by rw [keeps.table]; exact ⟨rfl, rfl⟩) table minted
  | written => exact udpSendWritten_effect seen set count table minted

theorem udpTableCall_effect (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : UdpSocks} (call : NativeUdpRoomTableCall udp before after) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : ∀ h, call.handle = some h → h.tag ≠ 0#u64) :
    UdpCallEffect udp before after capacity (fun handle _ => call.Ends handle) (fun _ => False) := by
  cases call with
  | sendSlice handle data to_ answer ran =>
    obtain ⟨set, count, _, rowCount⟩ := udpSockets_send_slice_fields storage entriesLaw ran
    cases udpSockets_send_slice_gives_up storage entriesLaw ran with
    | invalidHandle refused same_ =>
      refine .steady (.of_eq same_) fun h _ same_ _ _ _ live => ?_
      have same_ : handle = h := same_
      subst same_
      exact live.not_refused refused
    | named selected entries rows =>
      exact .ended selected ⟨entries, rows⟩ (UdpSlotWritten.occupied ⟨entries, rows⟩ table set count rowCount
        (selected.named table (minted _ rfl)) rfl rfl rfl) rfl (fun _ _ h => Eq.symm h) rfl
  | bind handle endpoint answer ran => exact .steady (udpSockets_bind_steady storage ran) fun _ _ h => h.elim
  | close handle answer ran =>
    obtain ⟨wrote, occupied⟩ := udpSockets_close_written storage entriesLaw table (minted _ rfl) ran
    cases wrote with
    | refused lookup same_ =>
      refine .steady (.of_eq same_) fun h _ same_ _ _ _ room => ?_
      have same_ : handle = h := same_
      subst same_
      exact room.not_refused lookup
    | closed selected wrote _ none_ => exact .ended selected wrote occupied none_ (fun _ _ h => Eq.symm h) rfl
  | add answer ran =>
    obtain ⟨added, occupied⟩ := udpSockets_add_added storage entriesLaw table ran
    exact .added added occupied fun _ _ h => h
  | setOptions handle options answer ran =>
    exact .steady (udpSockets_set_options_steady entriesLaw table (minted _ rfl) ran) fun _ _ h => h.elim
  | takeIcmpError handle answer ran =>
    exact .steady (udpSockets_take_error_steady entriesLaw table (minted _ rfl) ran) fun _ _ h => h.elim
  | recv handle answer ran => exact .steady (udpSockets_recv_steady storage ran) fun _ _ h => h.elim
  | recvSlice handle out written answer ran => exact .steady (udpSockets_recv_slice_steady storage ran) fun _ _ h => h.elim

/-- A new permission revokes queued datagrams, and takes no reservation, not even one
from 0.0.0.0. -/
theorem udpPermit_aged (storage : UdpStorageLaws (memOf udp)) {before after : Socks}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.BootstrapError}
    (call : UdpPermitCall udp before handle answer after) : UdpTableAged udp before.udp after.udp := by
  cases call with
  | invalidHandle | refused => exact .refl _
  | again _ _ _ rows _ frame =>
    exact .of_rows (by rw [frame]) (by rw [frame]) (by rw [frame])
      (.of_rows rows.aged (by rw [frame]) (by rw [frame])) (by rw [frame]; exact ⟨rfl, rfl⟩)
  | @fresh _ slot n row revoked tx _ _ _ count revoke rows _ frame =>
    refine .of_rows (by rw [frame]) (by rw [frame]) (by rw [frame])
      (.of_rows (UdpRowsAged.trans ?_ (rows.aged ⟨⟨rfl, rfl, rfl, .refl _⟩, .refl _⟩ fun _ => rfl))
        (by rw [frame]) (by rw [frame]))
        (by rw [frame]; exact ⟨rfl, rfl⟩)
    have each : ∀ i row, (rowsOf udp).row before.udp.udp.rows i = ok (some row) →
        ∃ next, (rowsOf udp).row revoked i = ok (some next) ∧ UdpRowPolled (memOf udp) row next ∧
          next.bootstrap = row.bootstrap := by
      intro i row h
      by_cases inside : i.val < n.val
      · cases revoke.revoked i (by simp) inside with
        | empty was => cases Library.ok_inj (was.symm.trans h)
        | socket was ran now =>
          obtain rfl := Option.some.inj (Library.ok_inj (was.symm.trans h))
          exact ⟨_, now, ⟨⟨rfl, rfl, rfl, udpRevoke_aged storage ran⟩, .refl _⟩, rfl⟩
      · exact ⟨row, (revoke.outside i (.inr (by omega))).trans h, .refl _, rfl⟩
    refine ⟨revoke.count, fun i row h => (each i row h).imp fun _ h => ⟨h.1, h.2.1⟩, fun i h => ?_,
      fun i row h held => (each i row h).imp fun _ h => ⟨h.1, h.2.2.trans held⟩⟩
    by_cases inside : i.val < n.val
    · cases revoke.revoked i (by simp) inside with
      | empty _ now => exact now
      | socket was => cases Library.ok_inj (was.symm.trans h)
    · exact (revoke.outside i (.inr (by omega))).trans h

theorem UdpPermitCall.entries {before after : Socks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} (call : UdpPermitCall udp before handle answer after) :
    after.udp.entries = before.udp.entries := by
  cases call with
  | invalidHandle | refused => rfl
  | again _ _ _ _ _ frame | fresh _ _ _ _ _ _ _ frame => rw [frame]

theorem udpEnd_effect {before after : Socks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} (call : UdpEndCall udp before handle answer after)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before.udp capacity) (minted : handle.tag ≠ 0#u64) :
    UdpCallEffect udp before.udp after.udp capacity
      (fun h pending => handle = h ∧ pending.bootstrap = true) (fun _ => False) := by
  have write : ∀ {slot : Usize} {entry : sockets.UdpEntry}, UdpSplitEntryAt udp before.udp handle slot entry →
      UdpSplitEntryWritten udp before.udp.entries after.udp.entries slot entry (udpEntryEnded entry) →
      after.udp.set = before.udp.set → after.udp.count = before.udp.count → UdpSizesKept before.udp after.udp →
      (rowsOf udp).count after.udp.udp.rows = (rowsOf udp).count before.udp.udp.rows →
      (∀ i row, (rowsOf udp).row before.udp.udp.rows i = ok (some row) →
        ∃ next, (rowsOf udp).row after.udp.udp.rows i = ok (some next) ∧ UdpRowSteady (memOf udp) row next) →
      (∀ i, (rowsOf udp).row before.udp.udp.rows i = ok none → (rowsOf udp).row after.udp.udp.rows i = ok none) →
      (∀ j, j ≠ slot → (rowsOf udp).row after.udp.udp.rows j = (rowsOf udp).row before.udp.udp.rows j) →
      UdpCallEffect udp before.udp after.udp capacity
        (fun h pending => handle = h ∧ pending.bootstrap = true) (fun _ => False) := by
    intro slot entry selected entries set count sizes rowCount some_ none_ others
    by_cases source : entry.pending.bootstrap = true
    · have ended : udpEntryEnded entry =
          { entry with pending := { entry.pending with len := core.num.Usize.MAX, bootstrap := false } } := by
        unfold udpEntryEnded; rw [ite_eq_left source]
      rw [ended] at entries
      exact .ended selected ⟨entries, others⟩ (UdpSlotWritten.occupied ⟨entries, others⟩ table set count rowCount
        (selected.named table minted) rfl rfl rfl) rfl (fun _ _ h => h.1.symm) ⟨rfl, source⟩
    · have ended : udpEntryEnded entry = entry := by
        unfold udpEntryEnded; rw [ite_eq_right source]
      rw [ended] at entries
      have facade : UdpTableSteady udp before.udp { after.udp with udp := before.udp.udp } :=
        UdpSplitEntryWritten.steady (after := { after.udp with udp := before.udp.udp }) entries (.inl rfl) set count
          (.refl _) sizes
      have kept : UdpTableSteady udp before.udp after.udp := by
        refine ⟨set, count, sizes, facade.entries, rowCount, some_, none_,
          fun _ i _ row next read here _ mark was _ held now => ?_⟩
        by_cases here' : i = slot
        · obtain ⟨_, read', at_⟩ := selected.read
          obtain rfl := Library.ok_inj (read.symm.trans read')
          rw [here', at_] at here
          obtain rfl := Option.some.inj here
          exact absurd mark source
        · obtain rfl := Option.some.inj (Library.ok_inj (((others i here').trans was).symm.trans now))
          exact held
      refine .steady kept fun h pending ends slot' row written live => ?_
      obtain ⟨rfl, isSource⟩ := ends
      obtain ⟨entry', chosen, rfl⟩ := live.stands.entry
      obtain ⟨_, rfl⟩ := selected.unique chosen
      exact source isSource
  cases call with
  | invalidHandle refused =>
    refine .steady (.refl _) fun h _ ends _ _ _ live => ?_
    obtain ⟨rfl, _⟩ := ends
    exact live.not_refused refused
  | noRow selected _ entries frame =>
    exact write selected entries (by rw [frame]) (by rw [frame]) (by rw [frame]; exact ⟨rfl, rfl⟩) (by rw [frame])
      (fun _ row h => ⟨row, by rw [frame]; exact h, .refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩) (fun _ h => by rw [frame]; exact h)
      fun _ _ => by rw [frame]
  | ended selected rows entries frame =>
    exact write selected entries (by rw [frame]) (by rw [frame]) (by rw [frame]; exact ⟨rfl, rfl⟩) rows.count
      (rows.each (rel := UdpRowSteady (memOf udp)) (fun _ => ⟨.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩)
        ⟨.refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩) rows.empty rows.other

/-- Every public call. -/
theorem NativeUdpRoomCall.effect (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (minted : call.Minted)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) :
    UdpCallEffect udp before.sockets.udp after.sockets.udp capacity call.Ends (fun h => ∃ w, call.Gives h w) := by
  have quiet : ∀ {x y : UdpSocks}, UdpTableSteady udp x y → UdpCallEffect udp x y capacity (fun _ _ => False)
      (fun _ => ∃ _ : Slice U8, False) := fun kept => .steady kept fun _ _ h => h.elim
  have never : (fun _ : sockets.UdpHandle => ∃ _ : Slice U8, False) = fun _ => False := by funext; simp
  cases call with
  | splitSend call => exact udpSplitSend_effect storage entriesLaw call table (minted _ rfl)
  | table call rest =>
    have effect := udpTableCall_effect storage entriesLaw call table minted
    rw [← never] at effect
    exact effect
  | read call same_ =>
    have same_ : after.sockets.udp = before.sockets.udp := by rw [same_]
    rw [same_]; exact quiet (.refl _)
  | permit handle answer ran rest =>
    exact quiet (udpPermit_aged storage (socketSet_permit_ipv4_bootstrap_call storage.rows ran)).steady
  | endPermit handle answer ran rest =>
    have effect := udpEnd_effect (socketSet_end_ipv4_bootstrap_call storage.rows entriesLaw ran) table (minted _ rfl)
    rw [← never] at effect
    exact effect
  | poll timestamp answer ran => exact quiet (public_poll_udp_aged storage entriesLaw ran).steady
  | pollEgress timestamp answer ran => exact quiet (public_poll_egress_udp_aged storage entriesLaw ran).steady
  | pollIngress timestamp answer ran => exact quiet (public_poll_ingress_single_udp_aged storage entriesLaw ran).steady
  | sync ran rest => exact quiet (public_sync_udp_aged storage ran).steady
  | maintenance timestamp ran rest =>
    obtain ⟨_, _, _, _, _, _, set⟩ := public_maintenance_iff.1 ran
    have same_ : after.sockets.udp = before.sockets.udp := by rw [set]
    rw [same_]; exact quiet (.refl _)
  | beside same_ => rw [same_]; exact quiet (.refl _)

end StackGlue.Poll
