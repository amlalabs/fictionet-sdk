import DnsEngine.Effect.Lib.Climb
import DnsEngine.Lemmas.Names.Wire
import DnsEngine.Top.Loaded.AnswerReturns

/-! # `serve` returns for every stream

`serve` counts its turns, and takes no more of them than the stream has octets, and one. In each turn it answers one message, and writes the
reply if there is room (`serve_returns`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsResponderStore DnsEffect.Responder.Stream DnsNameWire

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
  {stream out buffer : Slice U8}

/-- The front of the stream from `at_` on has no whole message, or a first one. -/
theorem framed_or_not {at_ : Usize} (inside : at_.val ≤ stream.length) :
    (∃ rest, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) stream { start := at_ } = ok rest ∧
      fictionet_proto_dns.dns_framing.StreamMessage.parse rest = ok none) ∨ ∃ message taken, Framed stream at_ message taken := by
  obtain ⟨rest, index, -⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (α := U8) { start := at_ } stream inside)
  rw [← Slice.index_SliceIndexRangeFromUsizeSliceInst] at index
  obtain ⟨parsed, parse, frame, -⟩ := DnsFraming.parse_deframe rest
  cases parsed with
  | none => exact .inl ⟨rest, index, parse⟩
  | some parsed =>
    obtain ⟨room, -, -⟩ := deframe_take_frame _ _ _ frame.symm 0
    have most := rest.property
    simp only [List.length_map] at room
    obtain ⟨taken, isTaken⟩ := usize_at (parsed.1.message.length + 2) (by simp only [Slice.length]; omega)
    exact .inr ⟨parsed.1, taken, .parse index parse isTaken⟩

theorem serve_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (ask : responder.Ask)
    (isStream : stream.length + 65600 ≤ Usize.max) (isBuffer : buffer.length + 65600 ≤ Usize.max) :
    ∃ served s' out' buffer', responder.stream.serve MI s stream out buffer ask = ok (served, s', out', buffer') := by
  suffices walk : ∀ turn, ∀ st : ServeState M Z R B O S X, StoreGood MI config st.server → st.buffer.length + 65600 ≤ Usize.max →
      st.consumed.val ≤ stream.length → st.written.val ≤ st.out.length →
      ∃ fin stop, DnsEffect.Responder.Stream.Serves MI stream ask st turn fin stop from
    let ⟨fin, stop, walk⟩ := walk 0#usize (start s out buffer) good isBuffer (Nat.zero_le _) (Nat.zero_le _)
    ⟨⟨fin.consumed, fin.written, stop⟩, _, _, _, (serve_effect ..).mpr (.run walk rfl rfl rfl)⟩
  refine DnsEffect.Lib.climb (n := stream.length + 1) (by omega) (fun _ over _ _ _ _ _ => ⟨_, _, .spent over⟩)
    fun at_ next within isNext rest st good isBuffer inStream inOut => ?_
  have within : at_.val ≤ stream.length := by omega
  rcases framed_or_not inStream with ⟨_, slice, parsed⟩ | ⟨message, taken, framed⟩
  · exact ⟨_, _, .incomplete within slice parsed⟩
  obtain ⟨size, inside, -⟩ := framed_deframe framed inStream
  have isQuery : message.message.length + 65600 ≤ Usize.max := by simp only [Slice.length] at isStream inside ⊢; omega
  obtain ⟨outcome, s1, buffer1, answered⟩ := answer_or_fail_returns hlaw good ask isQuery isBuffer
  have came := turn hlaw good (lacks := fun _ => True) (fun _ => trivial) isQuery isBuffer answered
  have writes := DnsResponderWrites.answer_or_fail_writes hlaw (DnsResponderLookup.storeGood_rowsShort MI hlaw good) answered
  have good := writes.frame.good good
  have isBuffer := writes.length ▸ isBuffer
  obtain ⟨consumed, moved⟩ := usize_at (st.consumed.val + taken.val) (by omega)
  cases came with
  | dropped =>
    obtain ⟨_, _, walk⟩ := rest { st with server := s1, buffer := buffer1, consumed } good isBuffer (by simp only; omega) inOut
    exact ⟨_, _, .dropped within framed answered moved isNext walk⟩
  | noRoom => exact ⟨_, _, .crowded within framed answered⟩
  | missing => exact ⟨_, _, .wanting within framed answered⟩
  | @reply length _ inBuffer _ =>
    obtain ⟨octets, sliced, -⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec (α := U8) { «end» := length } buffer1 (writes.length ▸ inBuffer))
    rw [← Slice.index_SliceIndexRangeToUsizeSliceInst] at sliced
    obtain ⟨⟨room, back⟩, view, -⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec (α := U8) { start := st.written } st.out inOut)
    rw [← Slice.index_mut_SliceIndexRangeFromUsizeSliceInst] at view
    obtain ⟨result, after, wrote, -⟩ := DnsFraming.write_tcpFrame ⟨octets⟩ room
    cases result with
    | Err =>
      obtain ⟨needed, isNeeded⟩ := usize_at (length.val + 2) (by omega)
      exact ⟨_, _, .unwritten (reply := ⟨octets⟩) within framed answered sliced view wrote isNeeded⟩
    | Ok n =>
      have frame := frame_written inOut view wrote
      have fits := frame.room
      have most : st.out.length ≤ Usize.max := Slice.length_ineq st.out
      obtain ⟨written, advanced⟩ := usize_at (st.written.val + n.val) (by omega)
      obtain ⟨_, _, walk⟩ := rest { st with server := s1, out := back after, buffer := buffer1, consumed, written } good isBuffer
        (by simp only; omega) (by simp only [frame.same_length]; omega)
      exact ⟨_, _, .replied (reply := ⟨octets⟩) within framed answered sliced view wrote advanced moved isNext walk⟩

end DnsLoaded
