import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- Public allocation leaves native UDP state alone except when it clears a
deferral of a settled row. This also holds if allocation ultimately says Full. -/
structure UdpAddLayerFrame (udp : sockets.UdpMemory UM UE U P Rows Addr) (before after : UdpState) : Prop where
  fields : after = { before with rows := after.rows }
  count : (udpRowsOf udp).count after.rows = (udpRowsOf udp).count before.rows
  row : ∀ i, (udpRowsOf udp).row after.rows i = (udpRowsOf udp).row before.rows i ∨
    ∃ old, (udpRowsOf udp).row before.rows i = ok (some old) ∧ old.tx.len = 0#usize ∧
      (udpRowsOf udp).row after.rows i = ok (some { old with deferred := false })

theorem UdpAddLayerFrame.refl (udp : sockets.UdpMemory UM UE U P Rows Addr) (s : UdpState) :
    UdpAddLayerFrame udp s s :=
  ⟨rfl, rfl, fun _ => .inl rfl⟩

theorem UdpAddLayerFrame.trans {udp : sockets.UdpMemory UM UE U P Rows Addr} {a b c : UdpState}
    (first : UdpAddLayerFrame udp a b) (second : UdpAddLayerFrame udp b c) :
    UdpAddLayerFrame udp a c := by
  have fields := second.fields
  rw [first.fields] at fields
  refine ⟨fields, second.count.trans first.count, fun i => ?_⟩
  rcases first.row i with unchanged | ⟨old, start, empty, cleared⟩
  · rcases second.row i with sameAgain | ⟨mid, later, stillEmpty, final⟩
    · exact .inl (sameAgain.trans unchanged)
    · exact .inr ⟨mid, unchanged.symm.trans later, stillEmpty, final⟩
  · rcases second.row i with sameAgain | ⟨mid, later, _, final⟩
    · exact .inr ⟨old, start, empty, sameAgain.trans cleared⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (cleared.symm.trans later))
      exact .inr ⟨old, start, empty, final⟩

/-- Every original physical socket still has precisely its original TX buffer,
wait marker and all other fields, except for a possible empty-row deferral clear. -/
theorem UdpAddLayerFrame.row_read {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) {i : Usize} {sock : Socket U P}
    (read : (udpRowsOf udp).row before.rows i = ok (some sock)) :
    (udpRowsOf udp).row after.rows i = ok (some sock) ∨
      sock.tx.len = 0#usize ∧ (udpRowsOf udp).row after.rows i = ok (some { sock with deferred := false }) := by
  rcases frame.row i with same | ⟨old, original, empty, cleared⟩
  · exact .inl (same.trans read)
  · obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans original))
    exact .inr ⟨empty, cleared⟩

/-- The exact native public add frame preserves every existing occupied
socket's TX buffer and wait marker, including the branch that clears deferred. -/
theorem UdpAddLayerFrame.transmit_after
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : Udp UM U P Rows Addr}
    (frame : UdpAddLayerFrame udp before after) {slot : Usize} {old : Socket U P}
    (read : (udpRowsOf udp).row before.rows slot = ok (some old)) :
    ∃ next, (udpRowsOf udp).row after.rows slot = ok (some next) ∧ next.tx = old.tx ∧
      next.wait_v6 = old.wait_v6 := by
  rcases frame.row_read read with unchanged | ⟨_, clear⟩
  · exact ⟨old, unchanged, rfl, rfl⟩
  · exact ⟨{ old with deferred := false }, clear, rfl, rfl⟩

theorem UdpAddLayerFrame.empty_row {udp : sockets.UdpMemory UM UE U P Rows Addr} {before after : UdpState}
    (frame : UdpAddLayerFrame udp before after) {i : Usize}
    (read : (udpRowsOf udp).row before.rows i = ok none) :
    (udpRowsOf udp).row after.rows i = ok none := by
  rcases frame.row i with same | ⟨old, original, _, _⟩
  · exact same.trans read
  · cases Library.ok_inj (read.symm.trans original)

/-- Recover the physical frame of one literal allocation reclaim primitive. -/
theorem udpSockets_reclaim_layer_frame
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {slot : Usize}
    (run : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) :
    UdpAddLayerFrame udp before.udp after.udp := by
  obtain ⟨entries, _, read, _, _⟩ := entriesLaw before.entries
  cases picked : entries[slot]? with
  | none =>
    have nothing : sockets.udp.UdpSockets.leaving udp before slot = ok false := by
      unfold sockets.udp.UdpSockets.leaving
      rw [slice_getElem?_eq_val] at picked
      simp [read, core.slice.Slice.get, picked]
    unfold sockets.udp.UdpSockets.free_if_settled at run
    simp only [nothing, Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
    obtain rfl := Library.ok_inj run
    exact .refl udp _
  | some entry =>
    obtain ⟨oldRow, oldRead, exactStep⟩ := udpSockets_reclaim_exact rows entriesLaw read picked run
    cases exactStep with
    | kept _ same =>
      rw [same]
      exact .refl udp _
    | freed _ empty fields _ count reads =>
      refine ⟨congrArg sockets.udp.UdpSockets.udp fields, count, fun i => ?_⟩
      by_cases here : i = slot
      · subst i
        rw [reads, ite_eq_left rfl]
        cases oldRow with
        | none => exact .inl oldRead.symm
        | some old => exact .inr ⟨old, oldRead, empty, rfl⟩
      · exact .inl (by rw [reads, ite_eq_right here])

/-- Fold the exact native scan. Entry minting does not write the UDP layer;
the accumulated effects are the literal empty-row deferral clears. -/
theorem UdpAddScan.layer_frame
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {capacity start : Usize} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (scan : UdpAddScan udp capacity before start answer after) :
    UdpAddLayerFrame udp before.udp after.udp := by
  induction scan with
  | end_ => exact .refl udp _
  | passed _ _ reclaim _ fields _ ih =>
    have head := udpSockets_reclaim_layer_frame rows entriesLaw reclaim
    rw [fields] at ih
    exact head.trans ih
  | unrepresentable _ _ reclaim _ mint _ ih =>
    have head := udpSockets_reclaim_layer_frame rows entriesLaw reclaim
    rw [mint.fields] at ih
    exact head.trans ih
  | returned _ reclaim _ mint =>
    have head := udpSockets_reclaim_layer_frame rows entriesLaw reclaim
    rw [mint.fields]
    exact head

variable {TM TE B G C O : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The literal public add, its native ordered scan, its exact resulting
occupied table, and its precise physical UDP layer transition. -/
theorem socketSet_add_udp_layer_frame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (rows : RowsLawful (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity : Usize} {before after : Sockets} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before.udp capacity)
    (run : sockets.SocketSet.add_udp tcp udp before = ok (answer, after)) :
    UdpAddScan udp capacity before.udp 0#usize answer after.udp ∧
      UdpSocketOccupiedTable udp after.udp capacity ∧ after.tcp = before.tcp ∧
      UdpAddLayerFrame udp before.udp.udp after.udp.udp := by
  obtain ⟨scan, next, fields⟩ := socketSet_add_udp_native_exact rows entriesLaw table run
  have tcpEq := congrArg sockets.SocketSet.tcp fields
  exact ⟨scan, next, tcpEq, scan.layer_frame rows entriesLaw⟩

#print axioms UdpAddLayerFrame.row_read
#print axioms UdpAddLayerFrame.transmit_after
#print axioms UdpAddLayerFrame.empty_row
#print axioms udpSockets_reclaim_layer_frame
#print axioms UdpAddScan.layer_frame
#print axioms socketSet_add_udp_layer_frame

end StackGlue.Poll
