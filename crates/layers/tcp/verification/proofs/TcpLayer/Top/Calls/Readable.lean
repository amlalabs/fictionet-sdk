import StorageLaws
import TcpLayer.Effect.Ring.Front
import TcpLayer.Effect.Stream.Named
import TcpLayer.Effect.Stream.Readable
import TcpLayer.Effect.Stream.ReadyOf
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

/-! # What `Tcp::readable` reads of a live row

A nonempty pair of readable slices comes from a live row owning the name, and its combined
length is the receive ring's unread length. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopInv (RingWf)
open TcpLayerTopDataRing

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}

/-- A `readable` call that returned at least one octet came from a live row owning the name. -/
theorem readable_nonempty_live
    {nm : TcpName} {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (nonempty : 0 < first.length + second.length) :
    ∃ conn,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some conn) ∧
      conn.generation = nm.generation ∧ conn.orphaned = false := by
  cases (TcpEffect.readable_effect mem s nm (first, second)).mp runs with
  | missing => simp at nonempty
  | live hNamed _ =>
    cases (TcpEffect.named_effect mem s nm _).mp hNamed with
    | live rowRead owner => exact ⟨_, rowRead, owner.1, owner.2⟩

/-- The unread octets of `buffer`, as the two runs they lie in. The first ends at the
end of the storage when the octets pass it. -/
structure UnreadRuns {B : Type} {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful refB mutB) (buffer : ring.Ring B) (first second : Slice U8) : Prop where
  octets : first.val ++ second.val = ringBytes law buffer
  total : first.length + second.length = buffer.len.val
  firstRun : first.length = min buffer.len.val ((law.view buffer.storage).length - buffer.start.val)

/-- The unread octets as the two runs `Ring::front` gives. -/
private theorem unread_runs_of_front {B : Type} {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful refB mutB) (buffer : ring.Ring B) (wf : RingWf law buffer) :
    ∃ first second, ring.Ring.front refB mutB buffer buffer.len = ok (first, second) ∧
      UnreadRuns law buffer first second := by
  obtain ⟨first, second, run, octets⟩ := ring_front_spec law buffer wf
  obtain ⟨⟨_, held, start, zero⟩, stored⟩ := wf
  rw [← stored] at held start zero
  have total : first.length + second.length = buffer.len.val := by
    have := congrArg List.length octets
    rw [List.length_append] at this
    refine this.trans ?_
    by_cases none_ : (law.view buffer.storage).length = 0
    · rw [(zero none_).2]
      have : (law.view buffer.storage).val.length = 0 := none_
      simp [ringBytes, ringSlice, this]
    · exact ringSlice_length _ _ _ (Nat.pos_of_ne_zero none_)
  refine ⟨first, second, run, octets, total, ?_⟩
  have size : ∀ s : Slice U8, (Slice.len s).val = s.length := fun s => Slice.len_val s
  cases (TcpEffect.front_effect refB mutB buffer buffer.len _).mp run with
  | empty view none_ =>
    have : buffer.len.val = 0 := by rw [none_]; rfl
    change 0 = _
    omega
  | @whole s stop _ view some_ stopAt fits part =>
    obtain rfl := Library.ok_inj (view.symm.trans (law.as_ref buffer.storage))
    have last : stop.val = buffer.start.val + buffer.len.val := by
      have := UScalar.add_equiv buffer.start buffer.len
      rw [stopAt] at this
      exact this.2.1
    have inside : stop.val ≤ (law.view buffer.storage).length := by rw [← size]; exact fits
    have : (TcpEffect.emptyRun).length = 0 := rfl
    omega
  | @split s stop over _ _ view some_ stopAt past toEnd wrapped fromStart =>
    obtain rfl := Library.ok_inj (view.symm.trans (law.as_ref buffer.storage))
    have last : stop.val = buffer.start.val + buffer.len.val := by
      have := UScalar.add_equiv buffer.start buffer.len
      rw [stopAt] at this
      exact this.2.1
    have outside : ¬ stop.val ≤ (law.view buffer.storage).length := by rw [← size]; exact past
    have inside : buffer.start.val ≤ (law.view buffer.storage).length := by
      by_cases none_ : (law.view buffer.storage).length = 0
      · have := zero none_; omega
      · exact Nat.le_of_lt (start (Nat.pos_of_ne_zero none_))
    obtain ⟨_, cut, _, length⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ({ start := buffer.start } :
        core.ops.range.RangeFrom Usize) (law.view buffer.storage) inside)
    obtain rfl := Library.ok_inj ((show _ = ok first from toEnd).symm.trans cut)
    have : first.length = (law.view buffer.storage).length - buffer.start.val := length
    omega

/-- No octet is unread exactly when the first run has none. -/
theorem UnreadRuns.none_iff {B : Type} {refB : core.convert.AsRef B (Slice U8)} {mutB : core.convert.AsMut B (Slice U8)}
    {law : PoolProofs.Lawful refB mutB} {buffer : ring.Ring B} {first second : Slice U8}
    (runs : UnreadRuns law buffer first second) (wf : RingWf law buffer) :
    buffer.len = 0#usize ↔ first.length = 0 := by
  obtain ⟨⟨_, held, start, zero⟩, stored⟩ := wf
  rw [← stored] at held start zero
  have firstRun := runs.firstRun
  constructor
  · intro h
    have : buffer.len.val = 0 := by rw [h]; rfl
    omega
  · intro h
    apply UScalar.eq_of_val_eq
    change buffer.len.val = 0
    by_cases cap : (law.view buffer.storage).length = 0
    · exact (zero cap).2
    · have := start (Nat.pos_of_ne_zero cap)
      omega

/-- `readable` of a live row gives its unread octets, in the two runs they lie in. -/
theorem readable_row
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {nm : TcpName} {conn : conn.Conn Bf Rn}
    (rowRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some conn))
    (owner : conn.generation = nm.generation ∧ conn.orphaned = false) (ring : RingWf lw conn.recv_buffer) :
    ∃ first second, stream.Tcp.readable mem s nm = ok (first, second) ∧ UnreadRuns lw conn.recv_buffer first second := by
  obtain ⟨first, second, run, runs⟩ := unread_runs_of_front lw conn.recv_buffer ring
  refine ⟨first, second, (TcpEffect.readable_effect _ _ _ _).mpr (.live (row := conn) ?_ ?_), runs⟩
  · exact (TcpEffect.named_effect _ _ _ _).mpr (.live rowRead owner)
  · rw [TcpEffect.ready_of_eq]
    exact run

/-- For a live row with a well-formed receive ring, the two slices `readable` returns hold
every unread octet of the ring. -/
theorem readable_total_len
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {nm : TcpName} {conn : conn.Conn Bf Rn} {first second : Slice U8}
    (rowRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some conn))
    (owner : conn.generation = nm.generation ∧ conn.orphaned = false)
    (ring : RingWf lw conn.recv_buffer)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    first.length + second.length = conn.recv_buffer.len.val := by
  obtain ⟨_, _, run, held⟩ := readable_row lw rowRead owner ring
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (runs.symm.trans run)
  exact held.total

end TcpTop
