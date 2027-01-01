import TcpLayer.Lemmas.Data.General.Proc.Host.ActiveRowIncOld
import TcpLayer.Lemmas.Handshake.Cookie.Shape
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Changed
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Slots

/-!
# `NotBeforeInv` and `DueInv` after a seated cookie confirmation

One `takeGeneral` seats a cookie connection on the LISTEN row `row` in slot
`at_` and takes its confirming <ACK> (RFC 4987 §3.6). The slot holds the
final row `c'` (ESTABLISHED, nothing outstanding, its ACK owed), the record
`nm` of the slot keeps its name and its last log becomes the cookie open's
`openInc` (the listener's log, the rebuilt <SYN> and <SYN,ACK>, the <ACK> and
its reactions); every other slot and record is as it was.

By the frame (`notBefore_after_slots`, `due_after_slots`): an active row of
the new host is `c'` with `openInc`, whose clauses are its `ProcRowOk`'s, or
an active row of the old host (`activeRowInc_old`); the host clock does not
go back.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcRow TcpLayerTopFrameHostDue
open TcpLayerTopDataGeneralProcHost (activeRowInc_old)
open TcpLayerCookieShape

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
  {at_ : Usize} {row c' : conn.Conn Bf Rn} {nm : Nat} {init : List (Inc Msg)} {inc' : Inc Msg}

/-- An active row of the new host is `c'` with the record's new last log, or
an active row of the old host. -/
theorem active_back (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnm : slotRecordId at_ row = nm)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    (hgen : c'.generation = row.generation) :
    ∀ i r0 inc0, ActiveRowInc deviceMtu mem laws s' (Function.update cs nm (init ++ [inc'])) l' i r0 inc0 →
      (i = at_ ∧ r0 = c' ∧ inc0 = inc') ∨ (i ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc0) := by
  intro i r0 inc0 ⟨hs0, hne0, hgl, _⟩
  rcases slot_back hs'_cnt hs'_other hs'_at i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
  · subst i; subst r0
    rw [(recordId_eq hgen).trans hnm, Function.update_self] at hgl
    have heq : inc0 = inc' := by simpa using hgl.symm
    exact Or.inl ⟨rfl, rfl, heq⟩
  · have hid : slotRecordId i r0 ≠ nm := hnm ▸ other_id_ne (row := row) i r0 hne_i
    rw [Function.update_of_ne hid] at hgl
    exact Or.inr ⟨hne_i, hs, hne0, hgl, activeRowInc_old hRows hs hne0 hgl⟩

end

/-- **`NotBeforeInv` after a seated cookie confirmation.** The host `s` with
log `l` and record logs `cs` holds the listener `row` in slot `at_` (record
`nm`); the host `s'` holds the final row `c'` there, keeps every other slot,
and has a clock no earlier; the call log grows by the cookie open's events and
the <ACK>'s reactions; record `nm`'s last log is the cookie open's `openInc`;
`c'` meets its slot's clauses (`ProcRowOk`). -/
theorem seated_notBefore
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {nm : Nat} {init : List (Inc Msg)}
    {inc : Inc Msg} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {sx : Tx}
    {sm : SendMore} {y : Rx} {ym : RecvMore} {es : List (Entry Msg)} {rest : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hnm : slotRecordId at_ row = nm)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    (hgen : c'.generation = row.generation)
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s' (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) at_ c'
      (openInc inc p a r rm sx sm y ym es))
    (wake : PersistWake s'.clock c') :
    NotBeforeInv deviceMtu mem laws s'
      (Function.update cs nm (init ++ [openInc inc p a r rm sx sm y ym es]))
      (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) := by
  refine notBefore_after_slots hclk hNB ?_ ?_
  · intro i r0 inc0 hact
    rcases active_back hRows hnm hs'_cnt hs'_other hs'_at hgen i r0 inc0 hact with
      ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, old⟩
    · subst i; subst r0; subst inc0
      exact Or.inl (changedNotBefore_of_procRowOk hok wake)
    · exact Or.inr old
  · intro i r0 hs0
    rcases slot_back hs'_cnt hs'_other hs'_at i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
    · subst i; subst r0
      exact Or.inl ⟨_, changedNotBefore_of_procRowOk hok wake⟩
    · exact Or.inr hs

/-- **`DueInv` after a seated cookie confirmation**, under the hypotheses of
`seated_notBefore`. -/
theorem seated_due
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row c' : conn.Conn Bf Rn} {nm : Nat} {init : List (Inc Msg)}
    {inc : Inc Msg} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {sx : Tx}
    {sm : SendMore} {y : Rx} {ym : RecvMore} {es : List (Entry Msg)} {rest : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hnm : slotRecordId at_ row = nm)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some c'))
    (hgen : c'.generation = row.generation)
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s' (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) at_ c'
      (openInc inc p a r rm sx sm y ym es))
    (answered : RetransmittedOnExpiry (openInc inc p a r rm sx sm y ym es).agreed
      (entries (openInc inc p a r rm sx sm y ym es).log))
    (stamps : c'.send_cold.ts_bytes_at = 0#u64)
    (waits : WindowWaits c' (openInc inc p a r rm sx sm y ym es).agreed
      (entries (openInc inc p a r rm sx sm y ym es).log)) :
    DueInv deviceMtu mem laws s'
      (Function.update cs nm (init ++ [openInc inc p a r rm sx sm y ym es]))
      (l ++ (openEvs nm p r rm sx sm y ym ++ rest)) := by
  refine due_after_slots hclk (fun _ h => List.mem_append_left _ h) hDue ?_ ?_
  · intro i r0 inc0 hact
    rcases active_back hRows hnm hs'_cnt hs'_other hs'_at hgen i r0 inc0 hact with
      ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, old⟩
    · subst i; subst r0; subst inc0
      exact Or.inl (changedDue_of_procRowOk hok answered stamps waits)
    · exact Or.inr old
  · intro i r0 hs0
    rcases slot_back hs'_cnt hs'_other hs'_at i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
    · subst i; subst r0
      exact Or.inl ⟨_, changedDue_of_procRowOk hok answered stamps waits⟩
    · exact Or.inr hs

end TcpLayerCookieInv
