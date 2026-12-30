module

public import ReceiveBufferProofs

/-! The ring has a fixed number of slots. At the end of the stream only
the slots with a representable exclusive end can hold a byte. -/

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open ByteStream (ReceiveBuffer OffsetData)

namespace ReceiveBufferProofs

/-- Restrict the specification's window to stream positions whose
exclusive end fits in a 64-bit offset. -/
def clip (b : ReceiveBuffer UInt8) : ReceiveBuffer UInt8 :=
  { b with slots := b.slots.take (2 ^ 64 - 1 - b.base) }

/-- The usual obligations and the behavior at every representable
position, even after the window reaches the end of the offset range.
The reachable states include refused insertions and arbitrary takes. -/
structure AllPositions (i : ReceiveBuffer.Implementation UInt8) : Prop extends
    ReceiveBuffer.Obligations i where
  segments : ∀ s : OffsetData UInt8, s.offset < 2 ^ 64 →
    s.data.length ≤ ReceiveBuffer.segmentMaximum → ∃ x, i.segment x = s
  createAt : ∀ base, base < 2 ^ 64 →
    ∃ s, i.create base = some s ∧ i.view s = ReceiveBuffer.empty i.capacity base
  insertAt : ∀ c s x, i.Reachable s →
    ∃ r s', i.insert c s x = some (r, s') ∧
      match (clip (i.view s)).insert (i.choice c) (i.segment x) with
      | .ok b => r = none ∧ clip (i.view s') = b
      | .error e => r.map i.refusal = some e ∧ s' = s
  takeAt : ∀ s n, i.Reachable s → n < 2 ^ 64 →
    ∃ out s', i.take s n = some (out, s') ∧
      i.bytes out = ((clip (i.view s)).take n).1 ∧
      clip (i.view s') = clip ((clip (i.view s)).take n).2
  frontierAt : ∀ s, i.Reachable s → i.frontier s = some (clip (i.view s)).frontier
  rightEdgeAt : ∀ s, i.Reachable s → i.rightEdge s = some (clip (i.view s)).rightEdge
  windowAt : ∀ s, i.Reachable s → i.window s = some (clip (i.view s)).window
  getAt : ∀ s p, i.Reachable s → p < 2 ^ 64 →
    ∃ o, i.get s p = some o ∧ o.map i.byte = (clip (i.view s)).get p

variable {N W : Usize}

private theorem clip_view (s : byte_stream.ReceiveBuffer N W) : clip (view s) = usable s := by
  refine rb_ext rfl ?_
  have length : (view s).slots.length = N.val := view_capacity s
  change (view s).slots.take (2 ^ 64 - 1 - s.base.val) = (view s).slots.take (span s)
  rw [span, U64.max_eq, Nat.min_comm, ← length, ← List.take_take, List.take_length]
  rfl

private theorem leading_take (l : List (Option UInt8)) (k : Nat)
    (h : (ReceiveBuffer.leadingRun l).length ≤ k) :
    ReceiveBuffer.leadingRun (l.take k) = ReceiveBuffer.leadingRun l := by
  induction l generalizing k with
  | nil => simp
  | cons o l ih =>
    cases o with
    | none => cases k <;> rfl
    | some x =>
      simp only [ReceiveBuffer.leadingRun, List.length_cons] at h
      cases k with
      | zero => omega
      | succ k =>
        rw [List.take_succ_cons, ReceiveBuffer.leadingRun, ReceiveBuffer.leadingRun, ih k (by omega)]

private theorem readable_clip (s : byte_stream.ReceiveBuffer N W) (hv : Valid s) :
    (clip (view s)).readable = (view s).readable := by
  rw [clip_view]
  apply leading_take
  rw [← ReceiveBufferFacts.readableLength_eq, ← hv.ready]
  exact ready_le_span s hv

private theorem frontier_clip (s : byte_stream.ReceiveBuffer N W) (hv : Valid s) :
    (clip (view s)).frontier = (view s).frontier := by
  simp only [ReceiveBuffer.frontier, ReceiveBuffer.readableLength, readable_clip s hv]
  rfl

/-- A take recycles slots at the far end. Clipping discards precisely
the recycled slots whose positions are no longer representable. -/
private theorem take_clip (s : byte_stream.ReceiveBuffer N W) (hv : Valid s) (n : Nat) :
    ((clip (view s)).take n).1 = ((view s).take n).1 ∧
    clip ((clip (view s)).take n).2 = clip ((view s).take n).2 := by
  simp only [ReceiveBuffer.take, ReceiveBuffer.readableLength, readable_clip s hv]
  refine ⟨trivial, rb_ext rfl ?_⟩
  dsimp only [clip]
  rw [List.take_append, List.take_append, List.drop_take, List.take_take, List.length_take,
    List.length_drop]
  congr 2 <;> omega

/-- All positions from zero through the largest word, after any history of
the translated operations. An insertion may run past the last offset. -/
theorem all_positions (N W : Usize) (hw : N.val = 64 * W.val) :
    AllPositions (implementation N W) where
  toObligations := obligations N W hw
  segments s hoff hlen := by
    obtain ⟨⟨_, data⟩, he⟩ := (obligations N W hw).segments_cover ⟨0, s.data⟩ (by
      change 0 + s.data.length ≤ 2 ^ 62
      unfold ReceiveBuffer.segmentMaximum at hlen
      omega) hlen
    obtain ⟨offset, _, hval⟩ := CreditProofs.word_of_lt hoff
    refine ⟨(offset, data), ?_⟩
    have hd : data.val.map conv = s.data := congrArg ByteStream.OffsetData.data he
    change segment offset data = s
    rw [segment, hd, hval]
  createAt base h := by
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt h
    obtain ⟨b, hb⟩ := (new_spec N W x).1.mpr hw
    refine ⟨b, by simp [hx, hb], ?_⟩
    show view b = _
    rw [((new_spec N W x).2 b hb).2, hxv]
  insertAt c s x hr := by
    obtain ⟨r, b, hi, result⟩ := insert_spec s (reachable_valid N W s hr) c x.1 x.2
    refine ⟨outcome r, b, by simp [hi], ?_⟩
    simp only [clip_view]
    exact result.agrees
  takeAt s n hr hn := by
    have hv := reachable_valid N W s hr
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt hn
    obtain ⟨o1, o2, hrd, hbytes⟩ := readable_spec s hv x
    obtain ⟨b, hsk, _, hview⟩ := skip_spec s hv x
    obtain ⟨hout, hnext⟩ := take_clip s hv n
    refine ⟨(o1, o2), b, by simp [hx, hrd, hsk], ?_⟩
    show (o1.val ++ o2.val).map conv = ((clip (view s)).take n).1 ∧
      clip (view b) = clip ((clip (view s)).take n).2
    rw [hout, hbytes, hview, hnext, hxv]
    exact ⟨rfl, rfl⟩
  frontierAt s hr := by
    have hv := reachable_valid N W s hr
    obtain ⟨f, hf, hfv⟩ := frontier_spec s hv
    simp [hf, hfv, frontier_clip s hv]
  rightEdgeAt s hr := by
    obtain ⟨he, hev⟩ := right_edge_spec s (reachable_valid N W s hr)
    simp [he, hev, clip_view]
  windowAt s hr := by
    have hv := reachable_valid N W s hr
    obtain ⟨w, hw, hwv⟩ := window_spec s hv
    simp [hw, hwv, ReceiveBuffer.window, frontier_clip s hv, ← clip_view]
  getAt s p hr hp := by
    obtain ⟨x, hx, hxv⟩ := CreditProofs.word_of_lt hp
    obtain ⟨o, ho, hov⟩ := get_spec s (reachable_valid N W s hr) x
    refine ⟨o, by simp [hx, ho], ?_⟩
    show o.map conv = (clip (view s)).get p
    rw [clip_view, hov, hxv]

end ReceiveBufferProofs
