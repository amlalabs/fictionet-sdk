import DnsEngine.Lemmas.Responder.Writes.Finish
import DnsEngine.Lemmas.Responder.Lookup.Frame.Follow
import DnsEngine.Lemmas.Responder.Lookup
import DnsEngine.Effect.Responder.Resolve.ReplyTo
import DnsEngine.Effect.Responder.Resolve.AnswerOrFail
import DnsEngine.Effect.Responder.Resolve.AnswerTruncated
import DnsEngine.Effect.Responder.Resolve.ErrorReply
import DnsEngine.Effect.Responder.Stream.Serve

/-! # What answering a query changes

`answer` and `serve` change no more of the server than an answer may, and keep the lengths of their buffers. That holds for any octets that
come as a query and for any buffers. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderBare DnsResponderLookupFrame DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
  {out out' : Slice U8} {outcome : responder.Outcome} {on : responder.Transport} {truncate : responder.Truncate} {ask : responder.Ask}

/-- A name that is expanded into a buffer keeps the length of the buffer. The name lies in it, and has 255 octets at most. -/
theorem expand_keeps {m : Slice U8} {dst here len hops : Usize} {st : Slice U8} {result : Option Usize × Slice U8}
    (run : DnsEffect.Responder.Read.Expand m dst here len hops st result) :
    result.2.length = st.length ∧ ∀ total, result.1 = some total → dst.val + total.val ≤ st.length ∧ total.val ≤ 255 := by
  have copied {tag : U8} {total size : Usize} {fit : Bool} {st1 : Slice U8} {here len : Usize} {st : Slice U8}
      (copy : DnsEffect.Responder.Read.Copy m dst here len st tag total size fit st1) :
      st1.length = st.length ∧ (fit = true → dst.val + total.val ≤ st.length ∧ total.val ≤ 255) := by
    cases copy with
    | run short sum within sized at_ copy =>
      rw [DnsEffect.Responder.Names.NAME_MAX_val] at within
      cases (DnsEffect.Responder.Names.copy_effect _ _ _ _ _ _ _).mp copy with
      | refused => exact ⟨rfl, nofun⟩
      | copied fitsX fitsOut written =>
        refine ⟨?_, fun _ => ⟨by omega, within⟩⟩
        simp only [Slice.length]
        rw [written]
        exact DnsEffect.Responder.Names.copied_length _ _ _ _ _ fitsX fitsOut
  induction run with
  | spent | forward | wide | long => exact ⟨rfl, nofun⟩
  | back _ _ _ _ _ _ rest => exact rest
  | unfit _ _ copy => exact ⟨(copied copy).1, nofun⟩
  | root _ _ copy =>
    refine ⟨(copied copy).1, fun total isTotal => ?_⟩
    obtain rfl := Option.some.inj isTotal
    exact (copied copy).2 rfl
  | label _ _ copy _ _ _ _ rest =>
    have same := (copied copy).1
    exact ⟨rest.1.trans same, fun total isTotal => same ▸ rest.2 total isTotal⟩

/-- The name of the question goes to the front of the stage. -/
theorem expanded_frame (hlaw : DnsResponderArena.MemoryLawful MI) {st st1 : Slice U8} {back : Slice U8 → S} {query : Slice U8} {start : Usize}
    {len : Option Usize} (view : MI.coreconvertAsMutSelf_StageSliceU8Inst.as_mut s.arenas.stage = ok (st, back))
    (expand : responder.read.expand query start st 0#usize = ok (len, st1)) :
    Frame MI s { s with arenas := { s.arenas with stage := back st1 } } ∧
      StageLen MI { s with arenas := { s.arenas with stage := back st1 } } st.length ∧
      ∀ total, len = some total → total.val ≤ st.length ∧ total.val ≤ 255 := by
  obtain ⟨_, _, lawful⟩ := hlaw.stage s.arenas.stage
  rw [lawful.as_mut, ok.injEq, Prod.mk.injEq] at view
  obtain ⟨rfl, rfl⟩ := view
  obtain ⟨same, fits⟩ := expand_keeps ((DnsEffect.Responder.Read.expand_effect _ _ _ _ _).mp expand).2
  have written := lawful.write_back st1 same
  refine ⟨DnsResponderLookup.frame_staged MI s _ st1 _ lawful.as_ref written same, fun st2 isStage => ?_, by simpa using fits⟩
  rw [written, ok.injEq] at isStage
  exact isStage ▸ same

theorem error_writes (hlaw : DnsResponderArena.MemoryLawful MI) {query : Slice U8} {q : responder.read.Query} {rcode : U16}
    (run : responder.resolve.Server.error MI s q query rcode on truncate out = ok (outcome, s', out')) : Writes MI s out s' out' := by
  cases (error_effect MI s q query rcode on truncate out _).mp run with
  | plain _ _ _ finish | noQuestion _ _ _ _ finish => exact finish_writes hlaw finish
  | unread _ _ _ _ view expand finish | echoed _ _ _ _ view expand finish =>
    exact .after (expanded_frame hlaw view expand).1 (finish_writes hlaw finish)

theorem standard_writes (hlaw : DnsResponderArena.MemoryLawful MI) {q : responder.read.Query} {reply : responder.write.Reply} {length : Nat}
    (stage : StageLen MI s length) (short : RowsShort MI s) (name_ : reply.qname_len.val ≤ length ∧ reply.qname_len.val ≤ 65535)
    (run : responder.resolve.Server.standard MI s q reply on truncate out ask = ok (outcome, s', out')) : Writes MI s out s' out' := by
  have looked {step : core.result.Result responder.resolve.Step responder.resolve.Full} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply} (lookup : responder.resolve.Server.lookup MI s reply ask = ok (step, s1, reply1)) : Frame MI s s1 := by
    obtain ⟨s0, _, kept, -, follow⟩ := lookup_follow hlaw (Nat.zero_le _) stage short name_ lookup
    exact kept.frame.trans
      (follow_moves MI hlaw 0 length s0 _ ask (Nat.zero_le _) (kept.stageLen stage hlaw) (kept.rowsShort short) (by exact name_) follow).1.keeps.frame
  cases (standard_effect MI s q reply on truncate out ask _).mp run with
  | refused _ finish => exact finish_writes hlaw finish
  | ended _ lookup _ _ _ finish | noRoom _ lookup _ _ _ finish | full _ lookup finish =>
    exact .after (looked lookup) (finish_writes hlaw finish)
  | missing _ lookup => exact ⟨looked lookup, rfl⟩

theorem answer_writes (hlaw : DnsResponderArena.MemoryLawful MI) (short : RowsShort MI s) {query : Slice U8}
    (run : responder.resolve.Server.reply_to MI s on truncate query out ask = ok (outcome, s', out')) : Writes MI s out s' out' := by
  cases (reply_to_effect MI s on truncate query out ask _).mp run with
  | dropped | noQuestion => exact .refl MI s out
  | unsupported _ _ _ unsupported =>
    cases (unsupported_effect MI s _ on truncate out _).mp unsupported with
    | mk _ _ finish => exact finish_writes hlaw finish
  | malformed _ _ _ _ error => exact error_writes hlaw error
  | count _ _ _ finish => exact finish_writes hlaw finish
  | unexpanded _ expanded => exact ⟨(expanded_frame hlaw expanded.view expanded.expand).1, rfl⟩
  | badVersion _ _ expanded finish | transfer _ _ expanded _ finish =>
    exact .after (expanded_frame hlaw expanded.view expanded.expand).1 (finish_writes hlaw finish)
  | standard _ _ expanded _ standard =>
    obtain ⟨frame, stage, fits⟩ := expanded_frame hlaw expanded.view expanded.expand
    obtain ⟨inside, most⟩ := fits _ rfl
    exact .after frame (standard_writes hlaw stage (DnsResponderLookup.rowsShort_staged MI s _ short) ⟨inside, by simp only; omega⟩ standard)

theorem truncated_writes (hlaw : DnsResponderArena.MemoryLawful MI) (short : RowsShort MI s) {query : Slice U8}
    (run : responder.resolve.Server.answer_truncated MI s query out ask = ok (outcome, s', out')) : Writes MI s out s' out' := by
  cases (answer_truncated_effect ..).mp run with
  | short reply | withheld reply => exact answer_writes hlaw short reply

theorem answer_or_fail_writes (hlaw : DnsResponderArena.MemoryLawful MI) (short : RowsShort MI s) {query : Slice U8}
    (run : responder.resolve.Server.answer_or_fail MI s query out ask = ok (outcome, s', out')) : Writes MI s out s' out' := by
  cases (answer_or_fail_effect MI s query out ask _).mp run with
  | answered answer => exact answer_writes hlaw short answer
  | failed answer _ error => exact (answer_writes hlaw short answer).trans (error_writes hlaw error)

theorem _root_.DnsResponderBare.Frame.rowsShort (frame : Frame MI s s') (short : RowsShort MI s) : RowsShort MI s' := by
  obtain ⟨_, _, _, by_⟩ := frame
  obtain rfl := by_.eq
  exact short

theorem serve_frame (hlaw : DnsResponderArena.MemoryLawful MI) (short : RowsShort MI s) {stream buffer buffer' : Slice U8}
    {served : responder.stream.Served}
    (run : responder.stream.serve MI s stream out buffer ask = ok (served, s', out', buffer')) : Frame MI s s' := by
  obtain ⟨walk, -, -, -⟩ := (DnsEffect.Responder.Stream.serve_effect MI s stream out buffer ask _).mp run
  have all {st fin : DnsEffect.Responder.Stream.ServeState M Z R B O S X} {turn : Usize} {stop : responder.stream.Stop}
      (walk : DnsEffect.Responder.Stream.Serves MI stream ask st turn fin stop) : RowsShort MI st.server → Frame MI st.server fin.server := by
    induction walk with
    | spent | incomplete => exact fun _ => .refl MI _
    | dropped _ _ answered _ _ _ rest | replied _ _ answered _ _ _ _ _ _ _ rest =>
      intro short
      have frame := (answer_or_fail_writes hlaw short answered).frame
      exact frame.trans (rest (frame.rowsShort short))
    | unwritten _ _ answered | crowded _ _ answered | wanting _ _ answered => exact fun short => (answer_or_fail_writes hlaw short answered).frame
  exact all walk short

end DnsResponderWrites
