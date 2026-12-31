import TcpLayer.Inv.OrphansShut
import TcpLayer.Inv.TopInv.ListenerDiffserv
import TcpLayer.Lemmas.Data.AgreedIndep
import TcpLayer.Lemmas.Dispatch.PersistentSlot

/-! # The row a cookie answers for is the busy listener of the rule

`persistent_listener_slot` answers a row bound to the segment's address before one bound to none, and
of two alike the first. The records of the host's rows are in the order of the rows, so its answer is
the record that `firstKeeper` picks, and the row's setting `listener_tos` is the Diffserv field of that
record's listener (`listenerDiffservAt`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerDispatch

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookies : Option Cookie.Tag}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}

/-- A record that keeps a port is that of a row past LISTEN that nobody released. -/
theorem row_of_keptAt
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (shut : OrphansShut mem s)
    {nm : Nat} {k : Awaits AddressesRoutes.Address} (member : nm ∈ names (toHostLog l))
    (keeps : k ∈ keptAt cs (toHostLog l) nm) :
    ∃ i row port, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.state ≠ .Closed ∧
      row.listener_port = some port ∧ row.orphaned = false ∧
      k = ⟨boundToAddr row.bound, UInt16.ofNat port.val, none⟩ := by
  obtain ⟨inc, last⟩ : ∃ inc, (cs nm).getLast? = some inc := by
    cases last : (cs nm).getLast? with
    | some inc => exact ⟨inc, rfl⟩
    | none => simp [keptAt, List.getLast?_eq_none_iff.mp last, current] at keeps
  unfold keptAt at keeps
  rw [TcpLayerTopRecoverable.current_of_recReads_last (reads.1 nm member) last] at keeps
  cases awaits : awaitsAt nm (toHostLog l) with
  | none => simp [awaits] at keeps
  | some w =>
    simp only [awaits, List.mem_ite_nil_right, List.mem_singleton, Bool.and_eq_true, Bool.not_eq_true',
      bne_iff_ne] at keeps
    obtain ⟨⟨⟨⟨open_, started⟩, passive⟩, unreleased⟩, rfl⟩ := keeps
    obtain ⟨i, row, slot, live, rfl, matched⟩ : ActiveRowOwns deviceMtu mem laws s l nm inc := by
      by_contra none
      have over := (rows.closed_inc_ended nm member inc (List.mem_of_getLast? last) none).1
      exact Bool.false_ne_true (open_.symm.trans over)
    obtain ⟨port, held, awaits'⟩ := matched.passive_binding_sync.1 passive
    refine ⟨i, row, port, slot, rfl, live, held, Bool.eq_false_iff.mpr fun orphaned => ?_,
      Option.some.inj (awaits.symm.trans awaits')⟩
    obtain ⟨past, fin⟩ := (shut i row slot orphaned).resolve_left live
    obtain ⟨j, t, entry, -⟩ := matched.orphan_release
      (by cases state : row.state <;> trivial)
      fin orphaned
    exact Bool.false_ne_true (unreleased.symm.trans
      (List.any_eq_true.mpr ⟨_, List.mem_of_getElem? entry, rfl⟩))

/-- **The row `persistent_listener_slot` finds is the first keeper's.** No record in LISTEN takes the
pair. -/
theorem firstKeeper_of_slot
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (shut : OrphansShut mem s)
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {ends : conn.Ends}
    (hends : ends_of net sp dp = ok ends)
    (busy : ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes (endsToPair ends))
    {i : Usize} (slot : Tcp.persistent_listener_slot mem s net dp = ok (some i)) :
    ∃ row, SlotSome mem s i row ∧ row.state ≠ .Closed ∧
      firstKeeper cs (toHostLog l) (endsToPair ends) = some (slotRecordId i row) := by
  obtain ⟨n, row, count, below, hit, first⟩ := TcpEffect.persistent_listener_slot_first mem net dp slot
  -- What the record of a row that holds the port keeps.
  have keeps {j : Usize} {other : conn.Conn Bf Rn} (inside : j.val < n.val)
      (held : TcpEffect.SlotHit (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows)
        net dp j other) :
      keptAt cs (toHostLog l) (slotRecordId j other) =
        [⟨boundToAddr other.bound, UInt16.ofNat dp.val, none⟩] := by
    have present : SlotSome mem s j other := ⟨n, count, inside, held.read⟩
    refine keptAt_of_port reads rows present held.state (fun listen => ?_) held.listener held.kept
    exact busy _ (listening_of_port reads rows present listen held.listener)
      ((awaits_takes_iff other.bound dp net sp dp ends hends).mpr ⟨rfl, held.bound⟩)
  have bound (b : conn.Bound) : (boundToAddr b).isSome = true ↔ b ≠ .Any := by cases b <;> simp [boundToAddr]
  have mine := keeps below hit
  refine ⟨row, ⟨n, count, below, hit.read⟩, hit.state, pickMin_filter_or_eq_some ?_ ?_⟩
  · obtain ⟨_, matched, -⟩ := record_of_port reads rows ⟨n, count, below, hit.read⟩ hit.state hit.listener
    refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr matched.in_names, ?_⟩
    rw [mine]
    simpa using (awaits_takes_iff row.bound dp net sp dp ends hends).mpr ⟨rfl, hit.bound⟩
  · intro nm member other'
    obtain ⟨inNames, takes⟩ := List.mem_filter.mp member
    obtain ⟨k, kept, takes⟩ := List.any_eq_true.mp takes
    obtain ⟨j, other, port, ⟨n', count', inside, read⟩, rfl, live, held, owned, rfl⟩ :=
      row_of_keptAt reads rows shut (List.mem_eraseDups.mp inNames) kept
    cases Result.ok_injective (count.symm.trans count')
    obtain ⟨rfl, covers⟩ := (awaits_takes_iff other.bound port net sp dp ends hends).mp (of_decide_eq_true takes)
    have hit' : TcpEffect.SlotHit _ net port j other := ⟨read, held, owned, live, covers⟩
    have apart : j ≠ i := by
      rintro rfl
      cases Result.ok_injective (hit.read.symm.trans read)
      exact other' rfl
    rw [mine, keeps inside hit']
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rcases first j other inside apart hit' with ⟨address, any⟩ | ⟨alike, lower⟩
    · exact .inl ⟨(bound _).mpr address, by rw [any]; rfl⟩
    · exact .inr ⟨Bool.eq_iff_iff.mpr (by rw [bound, bound]; exact not_congr alike),
        Nat.le_of_lt (tcpNameId_lt_of_row_lt lower)⟩

/-- The Diffserv field of a record's listener, read from the log of its last connection. -/
theorem listenerDiffservAt_eq {nm : Nat} {inc : Inc Msg}
    (now : current (cs nm) (subLog nm (toHostLog l)).length = some (inc, inc.log)) :
    listenerDiffservAt tcpEndpointConfig.diffserv cs (toHostLog l) nm = listenerDiffserv (entries inc.log) := by
  unfold listenerDiffservAt listenerDiffserv
  rw [now]
  dsimp only
  congr 3
  funext ⟨before, e⟩
  cases e with
  | user _ asked =>
    cases asked <;> simp only [listenerSet, TcpLayerTopDataAgreedIndep.phase_agreed_indep inc.agreed anyAgreed]
  | _ => rfl

/-- The type of service that a cookie takes from the row found is the field of the rule. -/
theorem firstKeeper_diffserv
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      cookies)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (shut : OrphansShut mem s)
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {ends : conn.Ends}
    (hends : ends_of net sp dp = ok ends)
    (busy : ∀ w ∈ (held cs (toHostLog l)).listening, ¬ w.takes (endsToPair ends))
    {i : Usize} {row : conn.Conn Bf Rn} (slot : Tcp.persistent_listener_slot mem s net dp = ok (some i))
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row)) :
    ∃ diffserv, row.settings.listener_tos.val = 4 * diffserv ∧
      (firstKeeper cs (toHostLog l) (endsToPair ends)).map
        (listenerDiffservAt tcpEndpointConfig.diffserv cs (toHostLog l)) = some diffserv := by
  obtain ⟨_, present, live, picked⟩ := firstKeeper_of_slot reads rows shut hends busy slot
  obtain ⟨_, -, -, read'⟩ := id present
  cases Result.ok_injective (read.symm.trans read')
  obtain ⟨inc, ⟨-, -, last, matched⟩, -⟩ := active_of_open rows present live
  refine ⟨_, matched.settings_reads.2.2.2.2, ?_⟩
  rw [picked, Option.map_some, listenerDiffservAt_eq
    (TcpLayerTopRecoverable.current_of_recReads_last (reads.1 _ matched.in_names) last)]

end TcpLayerDispatch
