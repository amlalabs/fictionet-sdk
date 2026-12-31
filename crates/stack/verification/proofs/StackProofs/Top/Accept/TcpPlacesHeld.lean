import StackProofs.Lemmas.TcpPlacesOf
import StackProofs.Top.Accept.MadeAsAsked
import StackProofs.Top.Accept.MemoryOnRecord
import StackProofs.Top.Accept.StandsAt
import StackProofs.Top.Accept.TcpPlacesNow
import StackProofs.Top.Accept.TcpHandleRow
import StackProofs.Top.Accept.TcpRowsFilled
import StackProofs.Top.Accept.TellsMemory
import StackProofs.Top.Accept.TellsTcpRows
import StackProofs.Top.Glue.PollTcpPlacesGrow

/-! # The places of the TCP table are those on record, and each socket has the memory it was told of

`TcpPlacesHeld` holds between two calls: the table has an entry for each place that the records tell of, the program was
given no row but one of those, and in the place of each of its sockets is the memory that it knows of,
and no socket is without (`TcpPlacesHeld.step`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {m next : PublicModel p}
  {g told : Program} {r more : Records}

structure TcpPlacesHeld (s : Settings) (state : p.State) (g : Program) (r : Records) : Prop where
  atOpen : p.tcp.AT_OPEN = ok s.tcpAtOpen
  given : ∀ row ∈ g.tcpGiven, row.val < tcpPlacesNow s r
  /-- A place that grew and got no memory is not on record. -/
  reaches : ∀ es, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref state.sockets.tcp.entries = ok es →
    tcpPlacesNow s r ≤ es.length ∧ (s.tcpAtOpen = false → es.length = tcpPlacesNow s r)
  filled : TcpRowsFilled p state.sockets.tcp
  memory : ∀ h ∈ g.tcps, placeMemory s r h.row = g.tcpMemory h
  has : ∀ h ∈ g.tcps, (g.tcpMemory h).HasMemory

/-- The memory of a socket is that of its place: TCP gives a place no memory while a connection is on it. -/
theorem ProgramOf.memory_placed (program : ProgramOf o s before g r) (table : PublicTcpTableKept p before.sockets.tcp)
    {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {mtu : U32} {events}
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp key cookieKey mtu
      (tcpAtMtu before.sockets.tcp.host mtu) r.tcpLog events) {h : sockets.TcpHandle} :
    g.memory s r h = placeMemory s r h.row := by
  cases named : g.nm h with
  | none => simp [Program.memory, named]
  | some nm =>
    obtain ⟨numbered, row, read, same, -⟩ := program.row_owns table named
    have on := (TcpTop.row_places_of_rel rel read).symm.trans (TcpTop.row_places_unnumbered rel read)
    rw [TcpLayerTopInv.slotRecordId, same] at on
    have place : tcpNameId ⟨nm.row, 0#u64⟩ = h.row.val * 2 ^ 64 := by
      rw [(program.tcpTable.name_row named).2]; simp [tcpNameId]
    rw [Program.memory, named]
    exact on.trans (congrArg _ place)

/-- Where a place keeps the memory it came with, a socket has some. -/
private theorem TcpRowsFilled.placed {set : p.Sockets} (filled : TcpRowsFilled p set.tcp) (keeps : p.tcp.AT_OPEN = ok false)
    (seated : TcpSeated p.tcp set.tcp) {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {mtu : U32} {events}
    (rel : TcpTop.TcpRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer s.tcp key cookieKey mtu
      (tcpAtMtu set.tcp.host mtu) r.tcpLog events) {h : sockets.TcpHandle} {e : sockets.TcpEntry} (named : TcpNamed set h e) :
    (placeMemory s r h.row).HasMemory := by
  obtain ⟨-, ⟨es, read, here⟩, -⟩ := named
  rw [← handleRow_val h.row] at here
  obtain ⟨row, slot⟩ := seated.row es read _ e here
  have same := TcpTop.row_places_unnumbered rel slot.choose_spec.2.2
  have has := filled keeps _ row slot
  rw [show rowPlaces _ set.tcp.host.rows _ = _ from same] at has
  simpa [placeMemory, Settings.after, tcpNameId, handleRow_val] using has

/-- Memory that is taken at an open has a place for reported text, whatever buffers were asked for. -/
private theorem asked_memory {buffers : sockets.layout.TcpBuffers} {places : sockets.layout.TcpPlaces}
    (asked : sockets.layout.TcpPlaces.at_open buffers = ok places) :
    (StackEffect.StorageSliceVec.memoryPlaces places).HasMemory := by
  obtain ⟨_, _, is, some_, -⟩ := StackEffect.tcpPlaces_at_open buffers
  cases Library.ok_inj (is.symm.trans asked)
  exact .inr (.inr (by scalar_tac))

/-- Between two calls the program knows of the memory that each of its sockets has. -/
theorem TcpPlacesHeld.known (held : TcpPlacesHeld s before g r) (program : ProgramOf o s before g r)
    (table : PublicTcpTableKept p before.sockets.tcp) (reached : PublicReached p before m) (records : RecordsOf n m r)
    (holds : HoldsSettings s m) : ∀ h ∈ g.tcps, g.memory s r h = g.tcpMemory h := fun h has =>
  (program.memory_placed table (tcpRel_of_reached reached records holds)).trans (held.memory h has)

theorem TcpPlacesHeld.step {call : PublicCall p before after} {seen : List (PublicObservation p)} {step : Step}
    {items : List UdpItem} {tcpNow : Nat} (held : TcpPlacesHeld s before g r) (reached : PublicReached p before m)
    (kept : PublicTcpTableKept p before.sockets.tcp) (table : TcpTableOf o s before.sockets g r)
    (saw : call.Saw m next seen) (follows : m.Follows seen next) (there : PublicReached p after next)
    (records : RecordsOf n next (r.and (recordsSeen seen items))) (holds : HoldsSettings s next)
    (table' : TcpTableOf o s after.sockets (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)))
    (said : step.call = shownBy call) (tells : TellsOne o s r (recordsSeen seen items) g told step) :
    TcpPlacesHeld s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have seated := (reached.tcpTableKept kept call).seated
  have memory := tells.memory_told said held.atOpen table saw reached follows there kept.seated.sized seated
  obtain ⟨es, _, read, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
  have rows := tells.tcpRows
  refine
    { atOpen := held.atOpen
      given := fun row has => ?_
      reaches := fun now readNow => ?_
      filled := held.filled.step saw reached follows there kept seated
      memory := fun h has => ?_
      has := fun h has => ?_ }
  · have has : row ∈ told.tcpGiven := by
      simp only [Program.tcpGiven, List.mem_append, List.mem_map] at has ⊢
      refine has.imp_left (Or.imp_right fun ⟨x, left, is⟩ => ⟨x, ?_, is⟩)
      simp only [Program.after] at left
      split at left <;> split at left <;> first | exact (List.mem_filter.mp left).1 | exact left
    exact (rows.rows row has).elim (fun old => (held.given row old).trans_le tcpPlacesNow_mono) id
  · obtain ⟨least, same⟩ := call.tcp_entries_from kept read readNow
    obtain ⟨reaches, all⟩ := held.reaches es read
    have most : tcpPlacesNow s (r.and (recordsSeen seen items)) ≤ now.length := by
      refine tcpPlacesNow_le.mpr ⟨((tcpPlacesNow_le.mp le_rfl).1.trans reaches).trans least, fun e member slot memory fitted => ?_⟩
      rcases List.mem_append.mp member with old | new
      · exact ((fitted_inside old fitted).trans_le reaches).trans_le least
      · obtain ⟨at_, rfl, ⟨_, _, counted, inside, -⟩, -⟩ := saw.fitted reached follows there seated new fitted
        obtain ⟨_, _, again, readAgain, length, -⟩ := seated.sized
        cases Library.ok_inj (counted.symm.trans again)
        cases Library.ok_inj (readNow.symm.trans readAgain)
        exact inside.trans_eq length.symm
    exact ⟨most, fun keeps => (((same (keeps ▸ held.atOpen)).trans (all keeps)).trans_le tcpPlacesNow_mono).antisymm most⟩
  · change placeMemory s _ h.row = told.tcpMemory h
    rcases rows.memory h has with ⟨had, same⟩ | ⟨fresh, _, wanted, brings⟩
    · rw [same, ← held.memory h had]
      refine placeMemory_quiet fun e member => Option.eq_none_iff_forall_ne_some.mpr fun _ fitted => ?_
      rcases (memory e member _ _ fitted).2 with ⟨-, off, -⟩ | ⟨⟨k, made, row⟩, -⟩
      · exact off h has rfl
      · obtain ⟨mine, new⟩ := tells.new_tcp.mp made
        exact table'.rows_apart mine has (fun is => new (is ▸ had)) (UScalar.eq_of_val_eq row.symm)
    · unfold TcpMemoryAt at brings
      cases atOpen : s.tcpAtOpen with
      | false => rw [atOpen] at brings; exact brings.1.symm
      | true =>
        rw [atOpen] at brings
        obtain ⟨places, asked, is⟩ := brings
        have asked_ (e) (member : e ∈ (recordsSeen seen items).tcpLog) (other) (fitted : e.fitted h.row.val = some other) :
            other = told.tcpMemory h := by
          rcases (memory e member _ _ fitted).2 with ⟨-, off, -⟩ | ⟨-, _, _, wanted', again, rfl⟩
          · exact (off h has rfl).elim
          · cases wanted.symm.trans wanted'
            cases Library.ok_inj (asked.symm.trans again); exact is.symm
        obtain ⟨e, member, other, fitted⟩ := saw.memory_brought kept.seated.sized (atOpen ▸ held.atOpen)
          (said ▸ tells.new_tcp.mpr ⟨has, fresh⟩)
        exact placeMemory_given (tcpRel_of_reached there records holds) ⟨e, member, asked_ e member other fitted ▸ fitted⟩ asked_
  · change (told.tcpMemory h).HasMemory
    rcases rows.memory h has with ⟨had, same⟩ | ⟨-, _, -, brings⟩
    · exact same ▸ held.has h had
    · unfold TcpMemoryAt at brings
      split at brings
      next =>
        obtain ⟨_, asked, is⟩ := brings
        exact is ▸ asked_memory asked
      next atOpen =>
        obtain ⟨_, named⟩ := (table'.tcps h).mp has
        exact brings.1 ▸ (held.filled.step saw reached follows there kept seated).placed
          (Bool.eq_false_of_not_eq_true atOpen ▸ held.atOpen) seated (tcpRel_of_reached there records holds) named

end StackAccept
