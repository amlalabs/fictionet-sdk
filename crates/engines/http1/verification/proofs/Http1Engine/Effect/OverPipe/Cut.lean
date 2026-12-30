import Http1Engine.Effect.OverPipe.Provider

open Aeneas Aeneas.Std Result fictionet_engine_http1 fictionet_interface_streams
open Http1EngineReturns Streams.Pipe
set_option autoImplicit false

namespace Http1EngineOverPipe

variable {B H K C M : Type} {HEAD LINES PENDING USER WIRE N : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (cB : core.clone.Clone B)
  {p : pipe.Pipe N} (o : over.Over pipe.End B) (t : fictionet_core.Time)
local notation "endpoint" => pipe.Status.Insts.Fictionet_interface_streamsOverEnding

def Makes (mk : over.Make M B) := ∀ m a b, Returns (mk.make m a b)

private theorem prefix_returns (s : Slice U8) (n : Usize) (bound : n ≤ s.len) :
    Returns (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := n }) := by
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · exact ⟨_, rfl⟩
  · scalar_tac

theorem cut_returns {mk : over.Make M B} (make : Makes mk) (past : Connected p) (m : M) :
    Returns (over.Over.cut aR cB (inPlace N) mk o p m) := by
  obtain ⟨_, valid⟩ := past.inv
  obtain ⟨a,b, read, sumCall⟩ := pipe_read valid o.slot
  obtain ⟨total, add⟩ := sumCall
  have sum := Streams.Over.add_ok add
  obtain ⟨n, count, limit⟩ :
      ∃ n, (if total < o.segment then ok total else ok o.segment) = ok n ∧ n.val ≤ total.val := by
    split <;> exact ⟨_, rfl, by scalar_tac⟩
  unfold over.Over.cut
  rw [read, bind_ok, uncurry_apply_pair]
  simp only [add, bind_ok, count]
  split
  · exact ⟨_, rfl⟩
  split
  · rename_i le
    obtain ⟨u, left⟩ := prefix_returns a n le
    obtain ⟨v, right⟩ := prefix_returns b 0#usize (by scalar_tac)
    obtain ⟨⟨r,_⟩, made⟩ := make m u v
    rw [left, bind_ok, right, bind_ok, made, bind_ok, uncurry_apply_pair, bind_ok, uncurry_apply_pair]
    cases r <;> exact ⟨_, rfl⟩
  · obtain ⟨k, minus, size⟩ := sub_ok n a.len (by scalar_tac)
    obtain ⟨v, right⟩ := prefix_returns b k (by scalar_tac)
    obtain ⟨⟨r,_⟩, made⟩ := make m a v
    rw [minus, bind_ok, right, bind_ok, made, bind_ok, uncurry_apply_pair, bind_ok, uncurry_apply_pair]
    cases r <;> exact ⟨_, rfl⟩

theorem chain {α β : Type} {x : Result α} {f : α → Result β} {y : α} (run : x = ok y)
    (rest : Returns (f y)) : Returns (Std.bind x f) := by rw [run, bind_ok]; exact rest

theorem piece_returns {mk : over.Make M B} (make : Makes mk) (read : ∀ b, Returns (aR.as_ref b))
    (past : Connected p) (m : M) :
    Returns (over.Over.piece aR cB (inPlace N) (calls N) mk o p m t) := by
  obtain ⟨⟨piece, _⟩, cut⟩ := cut_returns aR cB o make past m
  rw [over.Over.piece, cut, bind_ok, uncurry_apply_pair]
  rcases piece with _ | ⟨buf,n⟩
  · exact ⟨_, rfl⟩
  obtain ⟨_, valid⟩ := past.inv
  obtain ⟨⟨answer,_⟩, received⟩ := pipe_call valid t o.slot (.Receive (UScalar.cast .U64 n))
  obtain ⟨_, bytes⟩ := read buf
  simp only [lift, bind_ok]
  apply chain received
  rw [uncurry_apply_pair]
  cases answer <;> simp only [bind_ok, Bool.false_eq_true,
    ↓reduceIte, fictionet_core.byte_stream.octets.Octets.new, fictionet_core.piece.Piece.new, bytes] <;>
    exact ⟨_, rfl⟩

end Http1EngineOverPipe
