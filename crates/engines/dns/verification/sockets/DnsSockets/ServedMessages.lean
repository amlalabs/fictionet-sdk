import DnsEngine.Lemmas.Responder.Lift
import DnsEngine.Top.Loaded.Counts
import DnsSockets.Connections

/-! # What one call to `serve` adds to a connection

The octets that `serve` takes are the messages of `Dns.deframe` in their frames (`framed_deframe`). So with the first messages of the client
answered, and the octets behind them in `stream`, the replies that `serve` writes are the ones to the next messages (`Answered.serve`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift DnsLoaded

set_option autoImplicit false

namespace DnsSockets

theorem framed_append (one two : List Dns.Bytes) : framed (one ++ two) = framed one ++ framed two := by simp [framed]

/-- The messages of a stream in their frames, and what is left of it, are the stream. -/
theorem framed_deframe (stream : Dns.Bytes) : framed (Dns.deframe stream).1 ++ (Dns.deframe stream).2 = stream := by
  induction stream using Dns.deframe.induct with
  | case1 s whole _ _ _ ih =>
    rw [Dns.Liveness.deframe_pos whole]
    have long : (Dns.slice s 2 (Dns.be16 s 0)).length = Dns.be16 s 0 := by simp [Dns.slice]; omega
    have count : Dns.beBytes 2 (Dns.be16 s 0) = s.take 2 := by
      obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, s = a :: b :: rest := by
        match s, whole.1 with
        | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
      simp [Dns.be16, Dns.slice, Dns.beBytes, Dns.beNat]
      have := a.toNat_lt
      have := b.toNat_lt
      exact UInt8.toNat_inj.mp (by simp; omega)
    simp only [framed, List.map_cons, List.flatten_cons, List.append_assoc] at ih ⊢
    rw [ih, Dns.tcpFrame, long, count, Dns.slice, List.append_assoc, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  | case2 s whole => rw [Dns.Liveness.deframe_neg whole]; rfl

/-- The first messages of `asked` have their replies in `wrote`, and are `count` octets long. -/
structure Answered (Says : Dns.Bytes → Option Dns.Bytes → Prop) (asked wrote : List U8) (count : Nat) (messages : List Dns.Bytes)
    (replies : List (Option Dns.Bytes)) : Prop where
  says_ : List.Forall₂ Says messages replies
  first : framed messages <+: wireOf asked
  wrote : wireOf wrote = framed (replies.filterMap id)
  count : count = (framed messages).length

variable {S : Type} {server : Calls S} {limits : responder.Limits} {udp : Nat} {loads : Loads} {s s' : S}

theorem Answered.serve {asked wrote : List U8} {count : Nat} {messages : List Dns.Bytes} {replies : List (Option Dns.Bytes)} {stream out buffer
    out' buffer' : Slice U8} {served : responder.stream.Served}
    (answered : Answered (SaysToMessage server limits udp loads buffer.length) asked wrote count messages replies)
    (says_ : ServesWhatItAnswers server) (keeps : KeepsEveryQuery server) (counts : CountsWhatIsThere server)
    (loaded : Given server limits udp loads s) (isStream : RustSlice stream) (isOut : RustSlice out) (isBuffer : RustSlice buffer)
    (ran : server.serve s stream out buffer .Never = ok (served, s', out', buffer')) (next : stream.val <+: asked.drop count) :
    ∃ messages replies, Answered (SaysToMessage server limits udp loads buffer.length) asked (wrote ++ out'.val.take served.written.val)
      (count + served.consumed.val) messages replies := by
  obtain ⟨new, are, octets⟩ := says_ loaded isStream isOut isBuffer ran
  obtain ⟨inStream, -⟩ := counts loaded isStream isOut isBuffer ran
  have whole : framed (Dns.deframe (wireOf (stream.val.take served.consumed.val))).1 = wireOf (stream.val.take served.consumed.val) := by
    obtain ⟨_, _, _, _, ran', left, -⟩ := keeps loaded (ask := .Never) isStream isOut isBuffer
    cases DnsEffect.Lib.ok_inj (ran.symm.trans ran')
    simpa [left] using framed_deframe (wireOf (stream.val.take served.consumed.val))
  refine ⟨_, _, List.rel_append answered.says_ are, ?_, ?_, ?_⟩
  · obtain ⟨rest, is⟩ := answered.first
    have next : wireOf stream.val <+: wireOf (asked.drop count) := next.map _
    rw [wireOf_drop, ← is, answered.count, List.drop_left] at next
    rw [framed_append, whole, ← is, List.prefix_append_right_inj]
    exact ((List.take_prefix _ _).map _).trans next
  · rw [wireOf_append, answered.wrote, octets, List.filterMap_append, framed_append]; rfl
  · rw [framed_append, whole, List.length_append, ← answered.count, wireOf_length, List.length_take]
    simp only [Slice.length] at inStream
    omega

end DnsSockets
