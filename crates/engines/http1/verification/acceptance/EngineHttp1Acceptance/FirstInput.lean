import EngineHttp1Acceptance.Fixture
import Http1Engine.Effect.Returns.Loop
import Http1Engine.Effect.Returns.FirstRead
import Http1Engine.Effect.Returns.New
import Http1Engine.Effect.Fields.Tail
import Http1Engine.Effect.Http1.TimeoutDeadline

/-! The first call can supply a decoder input of maximum length. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineAcceptance Http1EngineReturns Http1EngineRuns Http1EngineRules
open fictionet_core.byte_stream.octets

set_option autoImplicit false

namespace Http1InputExample

private abbrev E := Http1 (Slice U8) Unit Unit NoClock 1024#usize 270#usize 1#usize 6#usize 6#usize

private def settings (n : Usize) : Config :=
  { cfg with stream_segment := n, stream_backing := n }

private structure Fresh (n : Usize) (s : E) : Prop where
  made : Http1.new 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone hHU kKU
    fixtureClock ⟨0#u64⟩ (settings n) true () () = ok (some s)
  live : s.connection.live = true
  peer : s.connection.peer_ended = false
  below : s.below = .Open
  side : s.server = true
  read : s.read = .Head
  write : s.write = .Ready
  config : s.config = settings n
  pending : s.rules.pending = 0#usize
  user : s.user.len = 0#usize
  wire : s.wire.len = 0#usize
  parked : s.parked = 0#usize
  handed : s.handed = false
  started : s.reading.started = false
  segment : s.segment = none
  last : s.now = s.last_activity

private theorem fresh (n : Usize) (positive : 0#usize < n) : ∃ s, Fresh n s := by
  have fit : Http1.fits 1024#usize 270#usize 1#usize 6#usize 6#usize sliceRef sliceMut sliceClone
      hHU kKU fixtureClock (settings n) true = ok true := by
    have enough : ¬ n < 1#usize := by scalar_tac
    have yes := fits_with_buffers sliceRef sliceMut sliceClone hHU true
    rw [http1_fits_iff] at yes ⊢
    cases yes with
    | checked hp hu _ hi hw _ hs bound eq =>
      refine .checked hp hu _ hi hw _ hs bound ?_
      have original : ¬ cfg.stream_segment < 1#usize := by simp [cfg]
      rw [configFits, decide_eq_false original] at eq
      rw [configFits, show (settings n).stream_segment = n from rfl, decide_eq_false enough]
      exact eq
    | pendingZero _ eq | userSmall _ _ eq | wireSmall _ _ _ _ _ eq
    | userPendingSmall _ _ _ _ _ _ _ _ eq => cases eq
  obtain ⟨_, new⟩ := new_returns sliceRef sliceMut sliceClone hHU kKU fixtureClock
    1024#usize 270#usize 1#usize 6#usize 6#usize ⟨0#u64⟩ (settings n) true () ()
  cases (http1_new_iff sliceRef sliceMut sliceClone hHU kKU fixtureClock _ _ _ _ _ _).mp new with
  | unfit bad _ => cases Result.ok_injective (fit.symm.trans bad)
  | noDecoder _ bad _ =>
    obtain ⟨_, d⟩ := server_ok
    cases Result.ok_injective (d.symm.trans bad)
  | created _ _ _ _ _ _ rules _ _ _ wire _ user s same fields =>
    obtain ⟨_, hw⟩ := queue_new_ok (Wire (Slice U8)) 6#usize
    obtain ⟨_, hu⟩ := queue_new_ok (Event (Slice U8)) 6#usize
    rw [same] at new
    exact ⟨s, {
      made := new, live := fields.live_eq, peer := fields.peer_ended_eq, below := fields.below_eq
      side := fields.server_eq, read := fields.read_eq, write := fields.write_eq, config := fields.config_eq
      pending := by rw [fields.rules_eq, ← Result.ok_injective rules]
      user := by rw [fields.user_eq, Result.ok_injective (user.symm.trans hu)]
      wire := by rw [fields.wire_eq, Result.ok_injective (wire.symm.trans hw)]
      parked := fields.parked_eq, handed := fields.handed_eq, started := fields.started_eq
      segment := fields.segment_eq, last := fields.now_eq.trans fields.last_activity_eq.symm }⟩

open Http1EngineLengthBody (tail_eq tail_len)

/-- The reader can receive the entire slice on the very first call. -/
structure AtReader (s : E) (held : Held (Slice U8)) (buf rest : Slice U8) : Prop where
  path : Underway sliceRef sliceMut sliceClone hHU kKU fixtureClock s false
  work : Working sliceRef sliceMut sliceClone hHU kKU fixtureClock s
  own : rules.Http1.own_work sliceRef sliceMut sliceClone hHU kKU fixtureClock s = ok none
  server : s.server = true
  head : s.read = .Head
  first : s.reading.started = false
  segment : s.segment = some held
  zero : held.at = 0#usize
  bytes : Octets.bytes sliceRef held.bytes = ok buf
  len : Octets.len sliceRef held.bytes = ok buf.len
  tail : fields.tail buf held.at = ok rest
  size : rest.val.length = buf.val.length

theorem first_input (buf : Slice U8) (positive : 0#usize < buf.len) :
    ∃ s held rest, AtReader s held buf rest := by
  obtain ⟨s, h⟩ := fresh buf.len positive
  refine (entire_bytes sliceRef buf rfl).elim fun span facts => ?_
  obtain ⟨_, size, backing, bytes⟩ := facts
  have room : rules.Http1.room_below sliceRef sliceMut sliceClone hHU kKU fixtureClock s = ok true := by
    rw [room_below_eq, h.segment, h.handed]
    rfl
  have tick : rules.Http1.time sliceRef sliceMut sliceClone hHU kKU fixtureClock s ⟨s.now⟩ = ok s := by
    rw [http1_time_eq, ite_eq_right (by scalar_tac)]
  have off : s.config.idle_timeout = none := by rw [h.config]; rfl
  obtain ⟨held, input, same, zero⟩ := take_below_data sliceRef sliceMut sliceClone hHU kKU
    fixtureClock s span buf.len buf.len size backing h.last off
    (by simp [h.segment, core.option.Option.is_some, h.config, settings])
  let next := { s with segment := some held }
  rw [← same] at bytes size
  obtain ⟨work, own⟩ := first_read sliceRef sliceMut sliceClone hHU kKU fixtureClock next
    h.live h.peer h.below h.side h.read h.write h.pending h.user h.wire h.parked off h.started
    rfl zero size positive (by simp) (by simp) (by simp)
  have rest := tail_eq buf held.at
  have len := tail_len buf held.at _ rest
  refine ⟨next, held, _, {
    path := .take (.start (server := true) (knowledge := ()) (clock := ()) (opened := ⟨0#u64⟩)
      (cfg := settings buf.len) h.made) room tick input
    work, own, server := h.side, head := h.read, first := h.started, segment := rfl
    zero, bytes, len := size, tail := rest, size := ?_ }⟩
  simpa only [zero, Slice.length, UScalar.ofNatCore_val_eq, Nat.sub_zero] using len

structure Maximum where
  s : E
  held : Held (Slice U8)
  buf : Slice U8
  rest : Slice U8
  reader : AtReader s held buf rest
  full : rest.val.length = Usize.max

/-- The strict segment bound of the existing decoder lemmas cannot be
deduced from a public run and total callbacks. -/
theorem largest_input :
    Supplied sliceRef sliceMut sliceClone hHU kKU fixtureClock ∧
    Nonempty Maximum := by
  constructor
  · constructor
    all_goals
      repeat' first | intro x | exact ⟨_, rfl⟩ | constructor
  · let buf := Slice.from (List.replicate Usize.max 0#u8) (by simp)
    have full : buf.val.length = Usize.max := by simp [buf]
    have positive : 0#usize < buf.len := by
      simp only [UScalar.lt_equiv, Slice.len, UScalar.ofNatCore_val_eq, full]
      scalar_tac
    obtain ⟨s, held, rest, reader⟩ := first_input buf positive
    exact ⟨{ s, held, buf, rest, reader, full := reader.size.trans full }⟩

open fictionet_proto_http1.http1.decoder (Decoder)

/-- Totality at this public call would imply success of the decoder
step on the very same slice, even at the maximum length. -/
theorem decoder_required {s : E} {held buf rest}
    (all : PublicReturns sliceRef sliceMut sliceClone hHU kKU fixtureClock
      1024#usize 270#usize 1#usize 6#usize 6#usize)
    (reader : AtReader s held buf rest) (positive : 0#usize < buf.len) :
    ∃ d, Decoder.impl.request s.decoder = ok d ∧ Returns (Decoder.step d rest) := by
  have needs := (obligations_of_public sliceRef sliceMut sliceClone hHU kKU fixtureClock all
    largest_input.1 s false reader.path reader.work) reader.own
  rw [ReadTasks, reader.head] at needs
  obtain ⟨_, run⟩ := needs
  cases (read_message_iff sliceRef sliceMut sliceClone hHU kKU fixtureClock _ _).mp run with
  | eos missing _ => rw [reader.segment] at missing; cases missing
  | release _ _ seg size past _ _ =>
    cases Option.some.inj (seg.symm.trans reader.segment)
    cases Result.ok_injective (size.symm.trans reader.len)
    rw [reader.zero] at past
    exact (not_le.mpr positive past).elim
  | extra _ _ _ _ _ _ _ client _ _ | startedClient _ _ _ _ _ _ client =>
    rw [reader.server] at client
    cases client
  | stepped _ _ _ _ _ started =>
    rw [reader.first] at started
    cases started
  | startedServer _ _ seg _ _ _ _ d beginRead _ _ _ _ _ _ _ post _ =>
    cases Option.some.inj (seg.symm.trans reader.segment)
    cases Result.ok_injective (post.bytes0.symm.trans reader.bytes)
    cases Result.ok_injective (post.tail.symm.trans reader.tail)
    exact ⟨d, beginRead, _, post.dec_step⟩

end Http1InputExample
