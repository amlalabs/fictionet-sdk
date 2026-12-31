import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTable
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimePolls
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPermit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd

/-! # Every public call, as one of four effects on the UDP table -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open Machines.Storage StackEffect.StorageSliceVec
open UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {driver : device.Device D} {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- What a call did to the table. `ends` says whose room it ended and `gives` whom it
gave one. A call that is in neither for a standing room left it alone. Only one that `adds` a socket may leave
another number of rows. -/
inductive UdpCallEffect (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpSocks) (capacity : Usize)
    (adds : Prop) (ends : sockets.UdpHandle → Prop) (gives : sockets.UdpHandle → Prop) : Prop
  /-- No room was taken. Where `ends` holds there was none. -/
  | steady (kept : UdpTableSteady udp before after)
      (nothing : ∀ handle, ends handle → ∀ slot row pending written,
        ¬ UdpRoomLive udp before handle slot row pending written)
  /-- `add`, whatever it answers, or a poll: rows that closed sockets have left are free at its end. -/
  | added {mid larger} (kept : UdpTableSteady udp before mid) (added : UdpTableAdded udp mid after)
      (occupied : UdpSocketOccupiedTable udp after larger) (size : ¬ adds → larger = capacity) (nothing : ∀ handle, ¬ ends handle)
      (bare : UdpFreeBare udp mid → UdpFreeBare udp after)
  /-- The entry of `h` has no room now. -/
  | ended {h : sockets.UdpHandle} {slot : Usize} {entry next : sockets.UdpEntry}
      (selected : UdpSplitEntryAt udp before h slot entry) (wrote : UdpSlotWritten udp slot entry next before after)
      (occupied : UdpSocketOccupiedTable udp after capacity) (none_ : next.pending.len = core.num.Usize.MAX)
      (mine : ∀ handle, ends handle → handle = h) (bare : UdpFreeBare udp before → UdpFreeBare udp after)
      (own : ends h) : UdpCallEffect udp before after capacity adds ends gives
  /-- The entry of `h` has a new room. -/
  | gave {h : sockets.UdpHandle} {slot : Usize} {entry : sockets.UdpEntry} {pending : sockets.udp.Pending}
      (selected : UdpSplitEntryAt udp before h slot entry)
      (wrote : UdpSlotWritten udp slot entry (udpEntryReserved entry pending) before after)
      (occupied : UdpSocketOccupiedTable udp after capacity) (nothing : ∀ handle, ¬ ends handle)
      (bare : UdpFreeBare udp before → UdpFreeBare udp after) (got : gives h) : UdpCallEffect udp before after capacity adds ends gives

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

/-- A call that adds no socket leaves as many rows. -/
theorem UdpCallEffect.occupied (rows : RowsLawful (rowsOf udp)) {before after : UdpSocks} {capacity : Usize}
    {adds ends gives} (none_ : ¬ adds) (effect : UdpCallEffect udp before after capacity adds ends gives)
    (table : UdpSocketOccupiedTable udp before capacity) : UdpSocketOccupiedTable udp after capacity := by
  cases effect with
  | steady kept => exact kept.occupied table rows
  | added _ _ occupied size => exact size none_ ▸ occupied
  | ended _ _ occupied => exact occupied
  | gave _ _ occupied => exact occupied

theorem UdpCallEffect.room (storage : UdpStorageLaws (memOf udp)) {before after : UdpSocks} {capacity : Usize}
    {adds ends gives} (effect : UdpCallEffect udp before after capacity adds ends gives) (table : UdpSocketOccupiedTable udp before capacity)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize} {row : Socket U P}
    {pending : sockets.udp.Pending} {written : Slice U8}
    (live : UdpRoomLive udp before handle slot row pending written) :
    (¬ ends handle → ¬ gives handle → ∃ next, UdpRowAged (memOf udp) row next ∧
      UdpRoomLive udp after handle slot next pending written) ∧
    (ends handle → UdpRoomOver udp after handle) := by
  cases effect with
  | steady kept nothing => exact ⟨fun _ _ => kept.live storage live, fun h => absurd live (nothing _ h _ _ _ _)⟩
  | added kept added _ _ nothing =>
    refine ⟨fun _ _ => ?_, fun h => absurd h (nothing _)⟩
    obtain ⟨mid, aged, live⟩ := kept.live storage live
    obtain ⟨next, again, live⟩ := added.live (kept.occupied table storage.rows) minted live
    exact ⟨next, ⟨again.port.trans aged.port, again.address.trans aged.address, again.remote.trans aged.remote,
      aged.tx.trans again.tx⟩, live⟩
  | @ended h at_ entry next selected wrote _ none_ mine _ own =>
    obtain ⟨entry', chosen, _⟩ := live.stands.entry
    by_cases here : slot = at_
    · subst here
      obtain ⟨rfl, rfl⟩ := udpHandle_unique chosen selected
      exact ⟨fun h => absurd own h, fun _ => wrote.ended selected none_⟩
    · refine ⟨fun _ _ => ⟨row, (UdpRowPolled.refl _).toUdpRowAged, wrote.live live here⟩, fun h => ?_⟩
      obtain rfl := mine _ h
      exact absurd (chosen.unique selected).1.symm here
  | @gave h at_ entry room selected wrote _ nothing _ got =>
    obtain ⟨entry', chosen, _⟩ := live.stands.entry
    refine ⟨fun _ no => ⟨row, (UdpRowPolled.refl _).toUdpRowAged, wrote.live live ?_⟩, fun h => absurd h (nothing _)⟩
    rintro rfl
    obtain ⟨rfl, _⟩ := udpHandle_unique chosen selected
    exact no got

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

/-- One row written, aged. -/
theorem UdpSplitRowWritten.aged {before after : Rows} {slot : Usize} {row next : Socket U P}
    (wrote : UdpSplitRowWritten udp before after slot row next) (aged : UdpRowPolled (memOf udp) row next) :
    UdpRowsAged (memOf udp) before after :=
  ⟨wrote.count, wrote.empty, wrote.each UdpRowPolled.refl aged⟩

theorem udpSendRoom_effect {before last : UdpSocks} {handle : sockets.UdpHandle} {len : Usize}
    {to_ : sockets.udp.UdpTo} {octets : Slice U8} {answer : core.result.Result (Slice U8) sockets.udp.UdpSendError}
    {st : stackOn! lm im} (seen : UdpSendRoomCall udp before st handle len to_ octets answer last) (set : last.set = before.set)
    (count : last.count = before.count) (leaving : last.leaving = before.leaving) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : handle.tag ≠ 0#u64) :
    UdpCallEffect udp before last capacity False (fun _ => False)
      (fun h => ∃ written, handle = h ∧ octets = written ∧ ∃ first, answer = .Ok first) := by
  cases seen with
  | invalidHandle | noRow => exact .steady (.refl _) fun _ h => h.elim
  | ends _ _ _ kept | source _ _ _ _ kept | full _ _ _ _ kept =>
    exact .steady (.of_rows set count (by rw [kept.frame]) kept.rows.aged leaving) fun _ h => h.elim
  | room selected _ _ _ _ _ rows entries =>
    have named := selected.named table minted
    refine .gave selected ⟨entries, rows.other⟩ ?_ (fun _ h => h) (UdpSlotWritten.bare ⟨entries, rows.other⟩ named) ⟨octets, rfl, rfl, _, rfl⟩
    exact UdpSlotWritten.occupied ⟨entries, rows.other⟩ table set count leaving rows.count
      named rfl rfl rfl

theorem udpSendWritten_effect {before last : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.UdpSendError}
    {st : stackOn! lm im}
    (seen : UdpSendWrittenCall udp before st handle answer last) (set : last.set = before.set)
    (count : last.count = before.count) (leaving : last.leaving = before.leaving) {capacity : Usize} (table : UdpSocketOccupiedTable udp before capacity)
    (minted : handle.tag ≠ 0#u64) :
    UdpCallEffect udp before last capacity False (fun h => handle = h) (fun _ => ∃ _ : Slice U8, False) := by
  have none_ : ∀ entry, (udpEntryReserved entry sockets.udp.Pending.NONE).pending.len = core.num.Usize.MAX := by
    intro entry; simp only [udpEntryReserved, sockets.udp.Pending.NONE]
  have mine : ∀ h, handle = h → h = handle := fun _ h => h.symm
  cases seen with
  | invalidHandle refused =>
    refine .steady (.refl _) fun h same_ _ _ _ _ live => ?_
    have same_ : handle = h := same_
    subst same_
    exact live.not_refused refused
  | @noRoom _ slot _ selected _ entries frame | @noRow _ slot _ selected _ _ entries frame =>
    have rows : ∀ j, j ≠ slot → (rowsOf udp).row last.udp.rows j = (rowsOf udp).row before.udp.rows j :=
      fun _ _ => by rw [frame]
    have named := selected.named table minted
    exact .ended selected ⟨entries, rows⟩ (UdpSlotWritten.occupied ⟨entries, rows⟩ table set count leaving
      (by rw [frame]) named rfl rfl rfl) (none_ _) mine (UdpSlotWritten.bare ⟨entries, rows⟩ named) rfl
  | moved selected _ _ _ _ rows entries | refused selected _ _ _ _ rows entries =>
    have named := selected.named table minted
    have wrote : UdpSlotWritten udp _ _ _ before last := ⟨entries, fun j _ => rows.rows j⟩
    exact .ended selected wrote (wrote.occupied table set count leaving rows.count named rfl rfl rfl) (none_ _) mine
      (wrote.bare named) rfl
  | queued selected _ _ _ _ rows entries =>
    have named := selected.named table minted
    have wrote : UdpSlotWritten udp _ _ _ before last := ⟨entries, rows.other⟩
    exact .ended selected wrote (wrote.occupied table set count leaving rows.count named rfl rfl rfl) (none_ _) mine
      (wrote.bare named) rfl

theorem udpSplitSend_effect (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {before after : State}
    (call : NativeUdpSplitSend udp before after) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) (minted : (udpSplitSendHandle call).tag ≠ 0#u64) :
    UdpCallEffect udp before.sockets.udp after.sockets.udp capacity False (fun handle => UdpSplitSendEnds call handle)
      (fun handle => ∃ written, UdpSplitSendGives call handle written) := by
  have keeps := call.keeps storage entriesLaw
  have set : after.sockets.udp.set = before.sockets.udp.set := by rw [keeps.table]
  have count : after.sockets.udp.count = before.sockets.udp.count := by rw [keeps.table]
  have leaving : after.sockets.udp.leaving = before.sockets.udp.leaving := by rw [keeps.table]
  have seen := call.observed storage entriesLaw
  cases call with
  | room => exact udpSendRoom_effect seen set count leaving table minted
  | written => exact udpSendWritten_effect seen set count leaving table minted

theorem udpTableCall_effect (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    (memory : UdpMemoryLaws udp)
    {before after : UdpSocks} (call : NativeUdpRoomTableCall (lm := lm) (im := im) udp before after) {capacity : Usize}
    (table : UdpSocketOccupiedTable udp before capacity) (minted : ∀ h, call.handle = some h → h.tag ≠ 0#u64) :
    UdpCallEffect udp before after capacity call.Adds (fun handle => call.Ends handle) (fun _ => False) := by
  cases call with
  | sendSlice handle data to_ answer ran =>
    obtain ⟨set, count, leaving, rowCount⟩ := udpSockets_send_slice_fields storage entriesLaw ran
    cases udpSockets_send_slice_gives_up storage entriesLaw ran with
    | invalidHandle refused same_ =>
      refine .steady (.of_eq same_) fun h same_ _ _ _ _ live => ?_
      have same_ : handle = h := same_
      subst same_
      exact live.not_refused refused
    | named selected entries rows =>
      have named := selected.named table (minted _ rfl)
      exact .ended selected ⟨entries, rows⟩ (UdpSlotWritten.occupied ⟨entries, rows⟩ table set count leaving rowCount
        named rfl rfl rfl) rfl (fun _ h => Eq.symm h) (UdpSlotWritten.bare ⟨entries, rows⟩ named) rfl
  | bind handle endpoint answer ran => exact .steady (udpSockets_bind_steady storage (minted _ rfl) ran) fun _ h => h.elim
  | close handle answer ran =>
    obtain ⟨wrote, occupied⟩ := udpSockets_close_written storage entriesLaw memory table (minted _ rfl) ran
    cases wrote with
    | refused lookup same_ =>
      refine .steady (.of_eq same_) fun h same_ _ _ _ _ room => ?_
      have same_ : handle = h := same_
      subst same_
      exact room.not_refused lookup
    | closed selected wrote _ none_ bare => exact .ended selected wrote occupied none_ (fun _ h => Eq.symm h) bare rfl
  | add buffers answer ran =>
    obtain ⟨add, _, occupied⟩ := udpSockets_add_exact storage entriesLaw memory table ran
    exact .added (.refl _) add.added occupied (fun none_ => absurd trivial none_) (fun _ h => h)
      (add.bare storage memory entriesLaw table)
  | setOptions handle options answer ran =>
    exact .steady (udpSockets_set_options_steady entriesLaw table (minted _ rfl) ran) fun _ h => h.elim
  | takeIcmpError handle answer ran =>
    exact .steady (udpSockets_take_error_steady entriesLaw table (minted _ rfl) ran) fun _ h => h.elim
  | recv handle answer ran => exact .steady (udpSockets_recv_steady storage ran) fun _ h => h.elim
  | recvSlice handle out written answer ran => exact .steady (udpSockets_recv_slice_steady storage ran) fun _ h => h.elim

/-- A new permission revokes queued datagrams, and takes no reservation, not even one
from 0.0.0.0. -/
theorem udpPermit_aged {before after : Socks}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.udp.BootstrapError}
    (call : UdpPermitCall udp before handle answer after) : UdpTableAged udp before.udp after.udp := by
  cases call with
  | invalidHandle | refused => exact .refl _
  | again _ _ _ rows _ frame =>
    exact .of_rows (by rw [frame]) (by rw [frame]) (by rw [frame])
      (.of_rows rows.aged (by rw [frame]) (by rw [frame])) (by rw [frame])
  | @fresh _ slot n row revoked tx _ _ _ count revoke rows _ frame =>
    refine .of_rows (by rw [frame]) (by rw [frame]) (by rw [frame])
      (.of_rows (UdpRowsAged.trans ?_ (rows.aged ⟨⟨rfl, rfl, rfl, .refl _⟩, fun _ => rfl, .refl _, fun _ _ => .refl _⟩))
        (by rw [frame]) (by rw [frame]))
        (by rw [frame])
    refine ⟨revoke.count, fun i h => ?_, fun i row h => ?_⟩ <;> by_cases inside : i.val < n.val
    · cases revoke.revoked i (by simp) inside with
      | empty _ now => exact now
      | socket was => cases Library.ok_inj (was.symm.trans h)
    · exact (revoke.outside i (.inr (by omega))).trans h
    · cases revoke.revoked i (by simp) inside with
      | empty was => cases Library.ok_inj (was.symm.trans h)
      | socket was ran now =>
        obtain rfl := Option.some.inj (Library.ok_inj (was.symm.trans h))
        exact ⟨_, now, ⟨⟨rfl, rfl, rfl, .revoked ran⟩, id, .refl _, fun _ _ => .refl _⟩⟩
    · exact ⟨row, (revoke.outside i (.inr (by omega))).trans h, .refl _⟩

theorem UdpPermitCall.entries {before after : Socks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} (call : UdpPermitCall udp before handle answer after) :
    after.udp.entries = before.udp.entries := by
  cases call with
  | invalidHandle | refused => rfl
  | again _ _ _ _ _ frame | fresh _ _ _ _ _ _ _ frame => rw [frame]

/-- The end of a permission writes no entry and no queue: every place stays. -/
theorem UdpEndCall.steady {before after : Socks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} (call : UdpEndCall udp before handle answer after) :
    UdpTableSteady udp before.udp after.udp := by
  cases call with
  | invalidHandle | noRow => exact .refl _
  | ended _ rows frame =>
    have same : after.udp = { before.udp with udp := after.udp.udp } := by rw [frame]
    rw [same]
    exact rows.steady ⟨.refl _, fun _ _ => .refl _, fun _ => ⟨rfl, rfl, rfl⟩⟩ fun free bound => absurd free bound

theorem UdpEndCall.entries {before after : Socks} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.InvalidHandle} (call : UdpEndCall udp before handle answer after) :
    after.udp.entries = before.udp.entries := by
  cases call with
  | invalidHandle | noRow => rfl
  | ended _ _ frame => rw [frame]

/-- Every public call. -/
theorem NativeUdpRoomCall.effect (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    (memory : UdpMemoryLaws udp)
    {before after : State} (call : NativeUdpRoomCall driver tcp udp before after) (minted : call.Minted)
    {capacity : Usize} (table : UdpSocketOccupiedTable udp before.sockets.udp capacity) :
    UdpCallEffect udp before.sockets.udp after.sockets.udp capacity call.Adds call.Ends (fun h => ∃ w, call.Gives h w) := by
  have quiet : ∀ {x y : UdpSocks}, UdpTableSteady udp x y → UdpCallEffect udp x y capacity False (fun _ => False)
      (fun _ => ∃ _ : Slice U8, False) := fun kept => .steady kept fun _ h => h.elim
  have polled : ∀ {x y : UdpSocks}, UdpSocketOccupiedTable udp x capacity →
      (∃ mid, UdpTableAged udp x mid ∧ StackEffect.UdpSwept udp mid y) → UdpCallEffect udp x y capacity False (fun _ => False)
        (fun _ => ∃ _ : Slice U8, False) := fun table ⟨_, aged, swept⟩ =>
    have table := aged.steady.occupied table storage.rows
    let ⟨_, reused, occupied, _⟩ := swept.table storage entriesLaw memory table
    .added aged.steady reused.added occupied (fun _ => rfl) (fun _ h => h) (swept.bare storage memory entriesLaw table)
  have never : (fun _ : sockets.UdpHandle => ∃ _ : Slice U8, False) = fun _ => False := by funext; simp
  cases call with
  | splitSend call => exact udpSplitSend_effect storage entriesLaw call table (minted _ rfl)
  | table call rest =>
    have effect := udpTableCall_effect storage entriesLaw memory call table minted
    rw [← never] at effect
    exact effect
  | read call same_ =>
    have same_ : after.sockets.udp = before.sockets.udp := by rw [same_]
    rw [same_]; exact quiet (.refl _)
  | permit handle answer ran rest =>
    exact quiet (udpPermit_aged (socketSet_permit_ipv4_bootstrap_call storage.rows ran)).steady
  | endPermit handle answer ran rest =>
    exact quiet (socketSet_end_ipv4_bootstrap_call storage.rows entriesLaw ran).steady
  | poll timestamp answer ran => exact polled table (public_poll_udp_aged storage entriesLaw ran)
  | pollEgress timestamp answer ran => exact polled table (public_poll_egress_udp_aged storage entriesLaw ran)
  | pollIngress timestamp answer ran => exact polled table (public_poll_ingress_single_udp_aged storage entriesLaw ran)
  | beside same_ => rw [same_]; exact quiet (.refl _)

end StackGlue.Poll
