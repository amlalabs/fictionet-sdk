import StackProofs.Top.Glue.PollUdpSendLimits
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationFrame
import StackProofs.Top.Glue.UdpStackHolds

/-! # Public UDP calls that change no row: what the native code read and wrote

Each result is read off the literal return of one translated call, with no
assumption on the socket table. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- The entry table went from `before` to `after` by one write: place `slot`, which
held `entry`, now holds `entry'`. -/
def UdpEntryWritten (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UE) (slot : Usize)
    (entry entry' : sockets.UdpEntry) : Prop :=
  ∃ old new : Slice sockets.UdpEntry,
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before = ok old ∧
    udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after = ok new ∧
    old.val[slot.val]? = some entry ∧ new.val = old.val.set slot.val entry'

/-- The entry with the place an earlier `send_room` gave taken back. -/
def udpRoomGivenUp (entry : sockets.UdpEntry) : sockets.UdpEntry :=
  { entry with pending := { entry.pending with len := core.num.Usize.MAX } }

/-- What a refused `send_slice` read, and what it wrote. -/
inductive UdpSendRefused (udp : sockets.UdpMemory UM UE U P Rows Addr) (us us' : UdpSocks)
    {RS MS : Std.Usize} (st : fictionet_stack.Stack RS MS)
    (handle : sockets.UdpHandle) (data : Slice U8) (to_ : sockets.udp.UdpTo) :
    sockets.udp.UdpSendError → Prop where
  /-- The handle names no live socket. Nothing is written. -/
  | stale (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Err ())) (same_ : us' = us) :
      UdpSendRefused udp us us' st handle data to_ .InvalidHandle
  /-- The entry is live but the place holds no row. Only the entry is written. -/
  | missing (slot : Usize) (entry : sockets.UdpEntry)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (noRow : (udpRowsOf udp).row us.udp.rows slot = ok none)
      (entries : UdpEntryWritten udp us.entries us'.entries slot entry (udpRoomGivenUp entry)) :
      UdpSendRefused udp us us' st handle data to_ .InvalidHandle
  /-- `ends_of` refused the endpoints or the size. Only the entry is written. -/
  | ends (slot : Usize) (entry : sockets.UdpEntry) (row : Socket U P) (why : sockets.udp.UdpSendError)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (rowAt : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (refused : udpSendEnds udp us st entry.df_mode row to_ (Slice.len data) = ok (.Err why))
      (entries : UdpEntryWritten udp us.entries us'.entries slot entry (udpRoomGivenUp entry)) :
      UdpSendRefused udp us us' st handle data to_ why
  /-- The source is named and the stack does not hold it now. Only the entry is written. -/
  | unheld (slot : Usize) (entry : sockets.UdpEntry) (row : Socket U P) (loc rem : addresses.Address)
      (check : SourceCheck)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (rowAt : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (found : udpSendEnds udp us st entry.df_mode row to_ (Slice.len data) = ok (.Ok (loc, rem, check)))
      (named : check ≠ .Unspecified) (nonzero : (toAddress loc).zero = false)
      (notHeld : Stack.holds_source st loc = ok false)
      (entries : UdpEntryWritten udp us.entries us'.entries slot entry (udpRoomGivenUp entry)) :
      UdpSendRefused udp us us' st handle data to_ .Unaddressable
  /-- The row's queue had no room. Only the entry is written. -/
  | full (slot : Usize) (entry : sockets.UdpEntry) (row : Socket U P) (loc rem : addresses.Address)
      (check : SourceCheck)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (rowAt : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (refused : Queue.push
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
        row.tx loc rem to_.remote.port
        (.Outbound row.port check 0#u8 entry.hop_limit entry.df_mode) data = ok (false, row.tx))
      (entries : UdpEntryWritten udp us.entries us'.entries slot entry (udpRoomGivenUp entry)) :
      UdpSendRefused udp us us' st handle data to_ .WouldBlock

/-- A handle that names a socket has its entry in the table. -/
theorem udp_row_of_entry {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks}
    {handle : sockets.UdpHandle} {slot : Usize} {es : Slice sockets.UdpEntry}
    (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
    (entries : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es) :
    ∃ entry, es.val[slot.val]? = some entry := by
  unfold sockets.udp.UdpSockets.row_of at rowOf
  simp only [lift, Std.bind_ok, entries, core.slice.Slice.get] at rowOf
  cases read : es[UScalar.cast UScalarTy.Usize handle.row]? with
  | none => rw [read] at rowOf; cases Library.ok_inj rowOf
  | some entry =>
    rw [read] at rowOf
    dsimp only at rowOf
    split at rowOf
    · obtain rfl := core.result.Result.Ok.inj (Library.ok_inj rowOf)
      exact ⟨entry, by rw [← slice_getElem?_eq_val]; exact read⟩
    · cases Library.ok_inj rowOf

/-- One native write of the entry table. -/
theorem udp_entry_written {udp : sockets.UdpMemory UM UE U P Rows Addr} {before : UE}
    {es : Slice sockets.UdpEntry} {back : Slice sockets.UdpEntry → UE}
    (entries : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before = ok es)
    (view : ∀ s' : Slice sockets.UdpEntry, s'.length = es.length →
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref (back s') = ok s')
    {slot : Usize} {entry : sockets.UdpEntry} (entryAt : es.val[slot.val]? = some entry)
    (entry' : sockets.UdpEntry) :
    UdpEntryWritten udp before (back (es.set_opt slot (some entry'))) slot entry entry' :=
  ⟨es, _, entries, view _ (by simp [Slice.length, Slice.set_opt_val_eq]), entryAt, by
    rw [Slice.set_opt_val_eq, list_set_opt_some]⟩

/-- A push that found no room gave the queue back. -/
theorem queue_push_refused {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {q q' : Queue M P} {loc rem : addresses.Address} {port : U16}
    {entry : Entry} {data : Slice U8}
    (push : Queue.push refM mutM refP mutP q loc rem port entry data = ok (false, q')) : q' = q := by
  unfold Queue.push at push
  obtain ⟨⟨place, q1⟩, reserve, push⟩ := Library.bind_ok_inv push
  cases place with
  | none =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj push)
    unfold Queue.reserve at reserve
    obtain ⟨found, _, reserve⟩ := Library.bind_ok_inv reserve
    cases found with
    | none => exact (Prod.mk.inj (Library.ok_inj reserve)).2.symm
    | some _ =>
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨⟨_, _⟩, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      obtain ⟨_, _, reserve⟩ := Library.bind_ok_inv reserve
      cases (Prod.mk.inj (Library.ok_inj reserve)).1
  | some _ =>
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨⟨_, _⟩, _, push⟩ := Library.bind_ok_inv push
    obtain ⟨_, _, push⟩ := Library.bind_ok_inv push
    cases (Prod.mk.inj (Library.ok_inj push)).1

/-- Every refused `send_slice`. The UDP state reads the same on every row, and
only its rows' storage and the entry table are written. -/
theorem udp_send_slice_refused_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {data : Slice U8} {to_ : sockets.udp.UdpTo}
    {why : sockets.udp.UdpSendError}
    {RS MS : Std.Usize} {st : fictionet_stack.Stack RS MS}
    (ran : sockets.udp_calls.UdpSockets.send_slice udp us st handle data to_ = ok (.Err why, us')) :
    UdpSendRefused udp us us' st handle data to_ why ∧ UdpRowsExtEq (udpMemOf udp) us.udp us'.udp ∧
      us' = { us with udp := us'.udp, entries := us'.entries } := by
  unfold sockets.udp_calls.UdpSockets.send_slice at ran
  obtain ⟨found, rowOf, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    obtain ⟨answer, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    obtain rfl := core.result.Result.Err.inj answer
    exact ⟨.stale rowOf rfl, .refl _ _, rfl⟩
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, back, entries, access, view⟩ := entriesLaw us.entries
    obtain ⟨entry, entryAt⟩ := udp_row_of_entry rowOf entries
    rw [access, Std.bind_ok] at ran
    simp only [core.slice.Slice.get_mut, Std.bind_ok, uncurry_apply_pair, slice_getElem?_eq_val, entryAt] at ran
    have wrote := udp_entry_written entries view entryAt (udpRoomGivenUp entry)
    obtain ⟨place, rowBack, read, rowAccess⟩ := storage.rows.1 us.udp.rows slot
    obtain ⟨limits, limitsAt, ran⟩ := Library.bind_ok_inv ran
    rw [rowAccess, Std.bind_ok] at ran
    cases place with
    | none =>
      obtain ⟨answer, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      obtain rfl := core.result.Result.Err.inj answer
      refine ⟨.missing slot entry rowOf read wrote, ?_, rfl⟩
      rw [storage.rows.2.2.2 us.udp.rows slot rowBack rowAccess]
      exact .refl _ _
    | some row =>
      have same_ := UdpRowsExtEq.of_row_write_same storage.rows read rowAccess
      obtain ⟨verdict, ends, ran⟩ := Library.bind_ok_inv ran
      cases verdict with
      | Err refusal =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
        obtain ⟨_, residual, ran⟩ := Library.bind_ok_inv ran
        unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at residual
        obtain ⟨_, from_, residual⟩ := Library.bind_ok_inv residual
        unfold core.convert.FromSame at from_
        obtain rfl := Library.ok_inj from_
        obtain rfl := Library.ok_inj residual
        obtain ⟨answer, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
        obtain rfl := core.result.Result.Err.inj answer
        exact ⟨.ends slot entry row _ rowOf read (udpSendEnds_of limitsAt ends) wrote, same_, rfl⟩
      | Ok found =>
        have taken := udpSendEnds_of (table := us) limitsAt ends
        have ends := udpSendEnds_taken taken
        obtain ⟨loc, rem, check⟩ := found
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
        obtain ⟨c, sourceTest, ran⟩ := Library.bind_ok_inv ran
        split at ran
        rotate_left
        rename_i notPass
        obtain ⟨u, unheldRun, ran⟩ := Library.bind_ok_inv ran
        split at ran
        · rename_i refused
          subst refused
          obtain ⟨nonzero, notHeld⟩ := holds_source_of_unheld unheldRun
          have named : check ≠ .Unspecified := by
            rintro rfl
            exact notPass (Library.ok_inj sourceTest).symm
          obtain ⟨answer, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
          obtain rfl := core.result.Result.Err.inj answer
          exact ⟨.unheld slot entry row loc rem check rowOf read taken named nonzero notHeld wrote, same_, rfl⟩
        all_goals
          obtain ⟨⟨taken, tx'⟩, push, ran⟩ := Library.bind_ok_inv ran
          simp only [uncurry_apply_pair] at ran
          cases taken with
          | true =>
            simp only [↓reduceIte] at ran
            cases (Prod.mk.inj (Library.ok_inj ran)).1
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ran
            obtain rfl := queue_push_refused push
            obtain ⟨answer, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
            obtain rfl := core.result.Result.Err.inj answer
            exact ⟨.full slot entry row loc rem check rowOf read push wrote, same_, rfl⟩

/-- `set_options` writes the two options of the socket's entry, and no UDP state. -/
inductive UdpOptionsSet (udp : sockets.UdpMemory UM UE U P Rows Addr) (us us' : UdpSocks)
    (handle : sockets.UdpHandle) (options : sockets.udp.UdpOptions) :
    core.result.Result Unit sockets.udp.UdpOptionsError → Prop where
  | stale (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Err ())) (same_ : us' = us) :
      UdpOptionsSet udp us us' handle options (.Err .InvalidHandle)
  | zeroHop (slot : Usize) (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (zero : options.hop_limit = some 0#u8) (same_ : us' = us) :
      UdpOptionsSet udp us us' handle options (.Err .InvalidOption)
  | set (slot : Usize) (entry : sockets.UdpEntry)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (nonzero : options.hop_limit ≠ some 0#u8) (fields : us' = { us with entries := us'.entries })
      (entries : UdpEntryWritten udp us.entries us'.entries slot entry
        { entry with hop_limit := options.hop_limit, df_mode := options.df_mode }) :
      UdpOptionsSet udp us us' handle options (.Ok ())

theorem udp_set_options_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle} {options : sockets.udp.UdpOptions}
    {answer : core.result.Result Unit sockets.udp.UdpOptionsError}
    (ran : sockets.udp_calls.UdpSockets.set_options udp us handle options = ok (answer, us')) :
    UdpOptionsSet udp us us' handle options answer ∧ us' = { us with entries := us'.entries } := by
  unfold sockets.udp_calls.UdpSockets.set_options at ran
  obtain ⟨found, rowOf, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨.stale rowOf rfl, rfl⟩
  | Ok slot =>
    dsimp only at ran
    obtain ⟨es, back, entries, access, view⟩ := entriesLaw us.entries
    obtain ⟨entry, entryAt⟩ := udp_row_of_entry rowOf entries
    obtain ⟨⟨hop, zero⟩, check, ran⟩ := Library.bind_ok_inv ran
    -- The flag says whether the caller asked for a hop limit of zero.
    have checked : hop = options.hop_limit ∧ (zero = true ↔ options.hop_limit = some 0#u8) := by
      cases asked : options.hop_limit with
      | none =>
        rw [asked] at check
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj check)
        simp
      | some value =>
        rw [asked] at check
        obtain ⟨flag, test, check⟩ := Library.bind_ok_inv check
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj check)
        refine ⟨rfl, ?_⟩
        split at test
        · obtain rfl := Library.ok_inj test; exact ⟨fun _ => rfl, fun _ => rfl⟩
        · rename_i other
          obtain rfl := Library.ok_inj test
          simpa using other
    obtain ⟨rfl, zero_iff⟩ := checked
    simp only [uncurry_apply_pair] at ran
    cases zero with
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact ⟨.zeroHop slot rowOf (zero_iff.mp rfl) rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, access, Std.bind_ok, core.slice.Slice.get_mut, uncurry_apply_pair,
        slice_getElem?_eq_val, entryAt] at ran
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
      exact ⟨.set slot entry rowOf (fun asked => by cases zero_iff.mpr asked) rfl
        (udp_entry_written entries view entryAt _), rfl⟩

/-- `take_error` hands over the entry's last error and empties its
place. -/
inductive UdpErrorTaken (udp : sockets.UdpMemory UM UE U P Rows Addr) (us us' : UdpSocks)
    (handle : sockets.UdpHandle) :
    core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle → Prop where
  | stale (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Err ())) (same_ : us' = us) :
      UdpErrorTaken udp us us' handle (.Err ())
  | taken (slot : Usize) (entry : sockets.UdpEntry)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (fields : us' = { us with entries := us'.entries })
      (entries : UdpEntryWritten udp us.entries us'.entries slot entry { entry with error := none }) :
      UdpErrorTaken udp us us' handle (.Ok entry.error)

theorem udp_take_error_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {us us' : UdpSocks} {handle : sockets.UdpHandle}
    {answer : core.result.Result (Option sockets.udp.UdpError) sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.take_error udp us handle = ok (answer, us')) :
    UdpErrorTaken udp us us' handle answer ∧ us' = { us with entries := us'.entries } := by
  unfold sockets.udp_calls.UdpSockets.take_error at ran
  obtain ⟨found, rowOf, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨_, residual, ran⟩ := Library.bind_ok_inv ran
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at residual
    obtain ⟨_, _, residual⟩ := Library.bind_ok_inv residual
    obtain rfl := Library.ok_inj residual
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨.stale rowOf rfl, rfl⟩
  | Ok slot =>
    obtain ⟨es, back, entries, access, view⟩ := entriesLaw us.entries
    obtain ⟨entry, entryAt⟩ := udp_row_of_entry rowOf entries
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, access, core.slice.Slice.get_mut,
      uncurry_apply_pair, slice_getElem?_eq_val, entryAt, core.option.Option.take] at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ran)
    exact ⟨.taken slot entry rowOf rfl (udp_entry_written entries view entryAt _), rfl⟩

/-- `options` answers the two options of the socket's entry. -/
inductive UdpOptionsRead (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks)
    (handle : sockets.UdpHandle) :
    core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle → Prop where
  | stale (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Err ())) :
      UdpOptionsRead udp us handle (.Err ())
  | read (slot : Usize) (es : Slice sockets.UdpEntry) (entry : sockets.UdpEntry)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (entries : udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries = ok es)
      (entryAt : es.val[slot.val]? = some entry) :
      UdpOptionsRead udp us handle (.Ok ⟨entry.hop_limit, entry.df_mode⟩)

theorem udp_options_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks}
    {handle : sockets.UdpHandle} {answer : core.result.Result sockets.udp.UdpOptions sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.options udp us handle = ok answer) :
    UdpOptionsRead udp us handle answer := by
  unfold sockets.udp_calls.UdpSockets.options at ran
  obtain ⟨found, rowOf, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj ran
    exact .stale rowOf
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨es, entries, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨entry, entryAt⟩ := udp_row_of_entry rowOf entries
    simp only [core.slice.Slice.get, slice_getElem?_eq_val, entryAt, Std.bind_ok] at ran
    obtain rfl := Library.ok_inj ran
    exact .read slot es entry rowOf entries entryAt

/-- `status` answers from the socket's row: `can_send` from the native length of
its send queue, `can_recv` from that of its receive queue. -/
inductive UdpStatusRead (udp : sockets.UdpMemory UM UE U P Rows Addr) (us : UdpSocks)
    (handle : sockets.UdpHandle) :
    core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle → Prop where
  | stale (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Err ())) :
      UdpStatusRead udp us handle (.Err ())
  | missing (slot : Usize) (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (noRow : (udpRowsOf udp).row us.udp.rows slot = ok none) (status : sockets.udp.UdpStatus)
      (closed : status.is_open = false ∧ status.can_send = false ∧ status.can_recv = false ∧
        status.send_queue = 0#usize ∧ status.recv_queue = 0#usize) :
      UdpStatusRead udp us handle (.Ok status)
  | read (slot : Usize) (row : Socket U P) (sent held : Usize)
      (rowOf : sockets.udp.UdpSockets.row_of udp us handle = ok (.Ok slot))
      (rowAt : (udpRowsOf udp).row us.udp.rows slot = ok (some row))
      (sendQueue : Queue.octets
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
        row.tx = ok sent)
      (receiveQueue : Queue.octets
        (udpMemOf udp).coreconvertAsRefSelf_MetaSliceMetaInst (udpMemOf udp).coreconvertAsMutSelf_MetaSliceMetaInst
        (udpMemOf udp).coreconvertAsRefSelf_PayloadSliceU8Inst (udpMemOf udp).coreconvertAsMutSelf_PayloadSliceU8Inst
        row.rx = ok held) :
      UdpStatusRead udp us handle (.Ok
        { endpoint := ⟨row.address, row.port⟩, is_open := row.port != 0#u16
          can_send := row.tx.len < us.queue_entries, can_recv := row.rx.len > 0#usize
          packet_recv_capacity := us.queue_entries, packet_send_capacity := us.queue_entries
          payload_recv_capacity := us.queue_bytes, payload_send_capacity := us.queue_bytes
          send_queue := sent, recv_queue := held })

theorem udp_status_of_run {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks}
    {handle : sockets.UdpHandle} {answer : core.result.Result sockets.udp.UdpStatus sockets.InvalidHandle}
    (ran : sockets.udp_calls.UdpSockets.status udp us handle = ok answer) :
    UdpStatusRead udp us handle answer := by
  unfold sockets.udp_calls.UdpSockets.status at ran
  obtain ⟨found, rowOf, ran⟩ := Library.bind_ok_inv ran
  cases found with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at ran
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj ran
    exact .stale rowOf
  | Ok slot =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
    obtain ⟨status, read, ran⟩ := Library.bind_ok_inv ran
    obtain rfl := Library.ok_inj ran
    unfold sockets.udp_calls.UdpSockets.status_at at read
    obtain ⟨place, rowAt, read⟩ := Library.bind_ok_inv read
    cases place with
    | none =>
      obtain ⟨_, _, read⟩ := Library.bind_ok_inv read
      obtain rfl := Library.ok_inj read
      exact .missing slot rowOf rowAt _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    | some row =>
      obtain ⟨sent, sendQueue, read⟩ := Library.bind_ok_inv read
      obtain ⟨held, receiveQueue, read⟩ := Library.bind_ok_inv read
      obtain rfl := Library.ok_inj read
      exact .read slot row sent held rowOf rowAt sendQueue receiveQueue

#print axioms udp_send_slice_refused_of_run
#print axioms udp_set_options_of_run
#print axioms udp_take_error_of_run
#print axioms udp_options_of_run
#print axioms udp_status_of_run

end StackGlue.Poll
