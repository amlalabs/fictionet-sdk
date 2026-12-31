import StackProofs.Top.Glue.PollPublicUdpSplitSendTable
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import StackProofs.Top.Glue.PollInitialSockets
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_udp_UdpSockets_handle_at
import FictionetStack.Groups.sockets_UdpHandle
import StackProofs.Effect.Stack.SocketSetNew
import FictionetStack
import UdpLayer.Top.RowsOk

/-! # The invariant of the UDP socket table, of a new table

`UdpSocketOccupiedTable` holds of what `Udp.new` and `SocketSet.new` make (`udpSocketTable_of_new`). With no socket named
every send queue is empty (`UdpSocketOccupiedTable.toUdpNoNamedEmpty`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section TagAndTableInvariant

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem UdpSocketOccupiedTable.toUdpNoNamedEmpty
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {us : UdpSocks} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp us capacity) : UdpNoNamedEmpty udp us := by
  intro count rows zero i sock inside row
  have same : capacity = count := Library.ok_inj (table.rowCount.symm.trans rows)
  subst count
  exact table.physically_empty_of_zero_count zero i sock inside row

end TagAndTableInvariant

section ConstructorBase

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

private theorem entries_match_loop_spec (rows : Usize) (s s' : Slice sockets.UdpEntry) (at_ : Usize)
    (hLen : s.length = rows.val)
    (hPrev : ∀ (j : Usize), j.val < at_.val → s[j]? = some sockets.UdpEntry.EMPTY)
    (hRun : sockets.udp.UdpSockets.entries_match_loop rows s at_ = ok s') :
    s'.length = rows.val ∧
    ∀ (j : Usize), j.val < rows.val → s'[j]? = some sockets.UdpEntry.EMPTY := by
  have hInd : ∀ (k : Nat) (s s' : Slice sockets.UdpEntry) (at_ : Usize),
      rows.val - at_.val = k →
      s.length = rows.val →
      (∀ (j : Usize), j.val < at_.val → s[j]? = some sockets.UdpEntry.EMPTY) →
      sockets.udp.UdpSockets.entries_match_loop rows s at_ = ok s' →
      s'.length = rows.val ∧
      ∀ (j : Usize), j.val < rows.val → s'[j]? = some sockets.UdpEntry.EMPTY := by
    intro k
    induction k with
    | zero =>
      intro s s' at_ hk hL hP hR
      unfold sockets.udp.UdpSockets.entries_match_loop at hR
      have hNotLt : ¬ (at_ < rows) := by scalar_tac
      simp only [hNotLt, ↓reduceIte] at hR
      obtain rfl := Library.ok_inj hR
      exact ⟨hL, fun j hj => hP j (by omega)⟩
    | succ k ih =>
      intro s s' at_ hk hL hP hR
      unfold sockets.udp.UdpSockets.entries_match_loop at hR
      have hLt : at_ < rows := by scalar_tac
      simp only [hLt, ↓reduceIte] at hR
      obtain ⟨s1, hUpd, hTail⟩ := Library.bind_ok_inv hR
      obtain ⟨at1, hAdd, hRec⟩ := Library.bind_ok_inv hTail
      have hAt1 : at1.val = at_.val + 1 := by
        obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hx] at hAdd; obtain rfl := Library.ok_inj hAdd; exact hxv
      have hS1Len : s1.length = rows.val := by
        have hltS : at_.val < s.length := by omega
        obtain ⟨x, hx, hgetX⟩ := Library.ok_of_spec (Slice.update_spec s at_ sockets.UdpEntry.EMPTY hltS)
        rw [hx] at hUpd; obtain rfl := Library.ok_inj hUpd
        simp [Slice.length, hgetX, hL]
      have hS1Prev : ∀ (j : Usize), j.val < at1.val → s1[j]? = some sockets.UdpEntry.EMPTY := by
        intro j hj
        have hltS : at_.val < s.length := by omega
        obtain ⟨x, hx, hgetX⟩ := Library.ok_of_spec (Slice.update_spec s at_ sockets.UdpEntry.EMPTY hltS)
        rw [hx] at hUpd; obtain rfl := Library.ok_inj hUpd
        by_cases hEq : j.val = at_.val
        · have hjEq : j = at_ := UScalar.eq_of_val_eq hEq
          subst hjEq
          rw [slice_getElem?_eq_val, hgetX, Slice.set_val_eq,
            List.getElem?_set_self (by simpa [Slice.length] using hltS)]
        · have hjLt : j.val < at_.val := by omega
          rw [slice_getElem?_eq_val, hgetX, Slice.set_val_eq, List.getElem?_set_ne (Ne.symm hEq),
            ← slice_getElem?_eq_val]
          exact hP j hjLt
      exact ih s1 s' at1 (by omega) hS1Len hS1Prev hRec
  exact hInd (rows.val - at_.val) s s' at_ rfl hLen hPrev hRun

/-- `Udp.new` and `SocketSet.new` make a table with every entry free and every row unbound with nothing queued. -/
theorem udpSocketTable_of_new
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {id : U32} {tcpHost : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {udpCfg : fictionet_layer_udp.memory.Config}
    {udpHost : fictionet_layer_udp.memory.HostConfig}
    {udpArenas : fictionet_layer_udp.memory.Arenas UM U P Rows Addr}
    {udpState : Udp UM U P Rows Addr} {udpEntries : UE}
    {ss : Socks}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (startUdp : Udp.new (udpMemOf udp) udpCfg udpHost udpArenas = ok (some udpState))
    (sockNew : sockets.SocketSet.new tcp udp id (tcpHost, tcpEntries) (udpState, udpEntries) =
      ok (.Ok ss)) :
    ∃ capacity, UdpSocketOccupiedTable udp ss.udp capacity ∧
      ∀ es, udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref ss.udp.entries = ok es →
        ∀ e ∈ es.val, e = sockets.UdpEntry.EMPTY := by
  have fields := socket_set_new_fields sockNew
  obtain ⟨_, _, _, _, resetCount, rowCount, reset⟩ := udp_new_initial_rows (udp := udp) udpRows startUdp
  rw [← fields.udpLayerEq] at rowCount reset
  obtain ⟨_, _, _, udp2, _, _, capacity, top, _, madeU, _, fits, _, _, counted, width, _, _, _, _, rfl⟩ :=
    StackEffect.socketSet_new_ok_iff.mp sockNew
  obtain rfl := Library.ok_inj madeU
  obtain rfl := Library.ok_inj (rowCount.symm.trans counted)
  unfold sockets.udp.UdpSockets.entries_match sockets.udp.UdpSockets.rows at fits
  obtain ⟨rows, hn, fits⟩ := Library.bind_ok_inv fits
  obtain ⟨es0, back, _, write, view⟩ := entriesLaw udpEntries
  rw [write, Std.bind_ok] at fits
  change (if (es0.len != rows) = true then _ else _) = ok (true, udp2) at fits
  split at fits
  · cases (Prod.mk.inj (Library.ok_inj fits)).1
  rename_i same
  have length : es0.length = rows.val := by
    simp only [bne_iff_ne, not_not] at same
    simpa [Slice.len, Slice.length] using congrArg UScalar.val same
  obtain ⟨es, ran, fits⟩ := Library.bind_ok_inv fits
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj fits)
  obtain ⟨length', reset'⟩ := entries_match_loop_spec rows es0 es 0#usize length (fun _ no => by simp at no) ran
  obtain rfl := Library.ok_inj (hn.symm.trans rowCount)
  have read := view es (length'.trans length.symm)
  have empty : ∀ e ∈ es.val, e = sockets.UdpEntry.EMPTY := by
    intro e member
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
    let j : Usize := UScalar.ofNatCore i (by have := es.property; have := Nat.two_pow_pos UScalarTy.Usize.numBits; scalar_tac)
    have at_ : es[j]? = some es.val[i] := List.getElem?_eq_getElem inside
    exact Option.some.inj (at_.symm.trans (reset' j (by rw [← length']; exact inside)))
  have none_ : ∀ test : sockets.UdpEntry → Bool, test .EMPTY = false → es.val.countP test = 0 := fun test no =>
    List.countP_eq_zero.mpr fun e member => by rw [empty e member, no]; exact Bool.false_ne_true
  refine ⟨_, ⟨rowCount, ⟨es, read, length', ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact (none_ _ (by simp [udpEntryOccupied, sockets.UdpEntry.EMPTY])).symm
  · intro i e inside at_
    obtain rfl := empty e (List.mem_of_getElem? at_)
    simp only [sockets.UdpEntry.EMPTY, true_and]
    intro sock row
    obtain ⟨_, _, rfl⟩ := reset i sock inside row
    exact UdpQueue.cleared_len _
  · rw [row_u32_cast_back width, U32.cast_Usize_val_eq]
    exact Nat.le_of_lt top.hBounds
  · intro _ again
    obtain rfl := Library.ok_inj (read.symm.trans again)
    exact (none_ _ (by simp [udpEntryLeaving, sockets.UdpEntry.EMPTY])).symm
  · intro _ _ i _ _ _ sock row
    obtain ⟨_, _, rfl⟩ := reset i sock ((UdpLayerTop.rows_ok udpRows).inside rowCount row) row
    rfl
  · intro _ again
    obtain rfl := Library.ok_inj (read.symm.trans again)
    exact empty

end ConstructorBase

end StackGlue.Poll
