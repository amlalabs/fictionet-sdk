import FictionetCore.Groups.byte_stream_octets_Octets_new
import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Ready
import Http1Engine.Effect.Http1.TimeoutClient
import Http1Engine.Effect.Http1.TimeoutDeadline

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EngineRules

/-- With no timer or outstanding exchange the server reads the first
nonempty segment directly, for any segment length. -/
theorem first_read {held : Held B} {length : Usize}
    (live : s.connection.live = true) (peer : s.connection.peer_ended = false)
    (openStream : s.below = .Open) (side : s.server = true)
    (read : s.read = .Head) (write : s.write = .Ready)
    (empty : s.rules.pending = 0#usize) (user : s.user.len = 0#usize)
    (wire : s.wire.len = 0#usize) (parked : s.parked = 0#usize)
    (off : s.config.idle_timeout = none) (started : s.reading.started = false)
    (segment : s.segment = some held) (zero : held.at = 0#usize)
    (size : fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok length)
    (positive : 0#usize < length) (p : 1#usize ≤ PENDING)
    (u : 6#usize ≤ USER) (w : 6#usize ≤ WIRE) :
    Working aR aM cB hH kK cC s ∧ rules.Http1.own_work aR aM cB hH kK cC s = ok none := by
  have timer : rules.Http1.timed_out aR aM cB hH kK cC s = ok false := by
    simp only [rules.Http1.timed_out, Http1Timeout.no_idle aR aM cB hH kK cC off, bind_ok]
  have own : rules.Http1.own_work aR aM cB hH kK cC s = ok none := by
    refine (own_work_iff ..).mpr (.timeoutChecked ((Http1Timeout.regular_room ..).mpr ?_)
      (by rw [write]; rfl) (fun _ _ => .inr ⟨(owed_iff ..).mpr (.idleEmpty empty rfl), ?_⟩)
      false timer rfl)
    · constructor <;> scalar_tac
    · rw [read, peer]; rfl
  have room : rules.Http1.read_room aR aM cB hH kK cC s = ok true := by
    obtain ⟨ends, sum, value⟩ := Http1Bridge.usize_add_ok s.rules.pending 2#usize (by scalar_tac)
    refine (read_room_iff ..).mpr (.checked parked ends sum ?_)
    obtain ⟨cap, sub, width⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := USER) (y := s.user.len) (by scalar_tac))
    obtain ⟨free, less, len⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := WIRE) (y := s.wire.len) (by scalar_tac))
    refine (room_iff ..).mpr (.checked (by scalar_tac) (by scalar_tac) cap sub ?_ free less ?_)
    · unfold readRoomEvents rules.HEAD_EVENTS
      split <;> scalar_tac
    · unfold rules.READ_WRITES
      exact (decide_eq_true (by scalar_tac)).symm
  have ready : rules.Http1.readable aR aM cB hH kK cC s = ok true := by
    refine (readable_iff ..).mpr (.head room read ((message_ready_iff ..).mpr
      (.unstartedServer _ _ false segment size (by simp [zero, positive]) started side ?_ ?_)))
    · rw [rules_full_eq, decide_eq_false (by scalar_tac)]
    · simp [messageReadyReadOk, read]
  refine ⟨⟨live, by simp [openStream], ?_⟩, own⟩
  simp only [rules.Http1.enabled, live, openStream, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
    ↓reduceIte]
  rw [← openStream, own, bind_ok, ready, bind_ok]
  rfl

open fictionet_core.byte_stream.octets

theorem entire_bytes (view : core.convert.AsRef (Slice U8) (Slice U8))
    (buf : Slice U8) (self : view.as_ref buf = ok buf) :
    ∃ span, Octets.new view buf = ok span ∧
    Octets.len view span = ok buf.len ∧
    Octets.backing_len view span = ok buf.len ∧
    Octets.bytes view span = ok buf := by
  simp only [Octets.new, fictionet_core.piece.Piece.new, self, bind_ok]
  apply Exists.intro _
  refine And.intro rfl ?_
  constructor
  · rw [OctetsProofs.len_spec]
    apply congrArg
    apply UScalar.eq_of_val_eq
    simp [OctetsProofs.length, Http1EngineLengthBody.usize_saturating_sub_val]
  constructor
  · simp only [Octets.backing_len, OctetsProofs.piece_buffer_spec, self, bind_ok]
  simp only [Octets.bytes, fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref,
    self, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  split
  · simp only [bind_ok]
    apply congrArg
    apply Slice.ext
    simp [List.slice, Slice.len]
  · rename_i outside
    exfalso
    exact outside (by simp [Slice.len, Slice.length])

end Http1EngineReturns
