import DnsEngine.Lemmas.Responder.FrameDef
import DnsEngine.Lemmas.Responder.Lookup.Frame.Stage

/-! # What writing a reply changes

`finish` writes into the buffer, whose length stays, and changes no more of the server than an answer may (`Writes`). That holds for any reply
and any buffer, one that is too short included. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderBare DnsResponderLookupFrame DnsEffect.Responder.Write

set_option autoImplicit false

namespace DnsResponderWrites

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s1 s2 s' : responder.Server M Z R B O S X}
  {out out1 out' : Slice U8} {outcome : responder.Outcome} {query : responder.read.Query} {reply : responder.write.Reply}
  {on : responder.Transport} {truncate : responder.Truncate}

/-- A call on `s` and the buffer `out` left the server `s'` and the buffer `out'`. -/
structure Writes (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (out : Slice U8)
    (s' : responder.Server M Z R B O S X) (out' : Slice U8) : Prop where
  frame : Frame MI s s'
  length : out'.length = out.length

theorem Writes.refl (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (out : Slice U8) : Writes MI s out s out :=
  ⟨.refl MI s, rfl⟩

theorem Writes.trans (first : Writes MI s out s1 out1) (rest : Writes MI s1 out1 s' out') : Writes MI s out s' out' :=
  ⟨first.frame.trans rest.frame, rest.length.trans first.length⟩

/-- A step that writes no buffer, and then one that may. -/
theorem Writes.after (first : Frame MI s s1) (rest : Writes MI s1 out s' out') : Writes MI s out s' out' :=
  ⟨first.trans rest.frame, rest.length⟩

theorem emit_writes {tc : Bool} {count size : Usize}
    (run : responder.write.Server.emit MI s query reply tc count size out = ok (outcome, s', out')) : Writes MI s out s' out' := by
  have frame : Frame MI s s' := by
    obtain ⟨scratch, rfl⟩ := emit_frame MI run
    exact ⟨_, _, scratch, { eq := rfl, stage := fun st h => ⟨st, h, rfl⟩, sections := fun rs h => ⟨rs, h, rfl⟩ }⟩
  refine ⟨frame, ?_⟩
  cases (emit_effect MI s query reply tc count size out _ _ _).mp run with
  | unfit | refused => rfl
  | encoded _ _ _ _ _ _ _ _ _ _ _ write => exact DnsEncEmit.emit_len _ _ _ _ _ _ write

theorem emit_truncated_writes (hlaw : DnsResponderArena.MemoryLawful MI)
    (run : responder.write.Server.emit_truncated MI s query reply out = ok (outcome, s', out')) : Writes MI s out s' out' := by
  cases (emit_truncated_effect MI s query reply out _ _ _).mp run with
  | unplaced _ _ put => exact ⟨(put_keeps MI hlaw s _ _ 0 put).frame, rfl⟩
  | emitted _ _ put _ _ _ emit => exact .after (put_keeps MI hlaw s _ _ 0 put).frame (emit_writes emit)

theorem stage_frame (hlaw : DnsResponderArena.MemoryLawful MI) {octets : Slice U8} {start len : Usize} {placed : Option Usize}
    {reply' : responder.write.Reply} (run : responder.write.Server.stage MI s reply octets start len = ok (placed, s', reply')) :
    Frame MI s s' := by
  obtain ⟨st, _, view⟩ := hlaw.stage s.arenas.stage
  exact (stage_moves MI hlaw s reply octets start len 0 (Nat.zero_le _) st view.as_ref run).1.keeps.frame

theorem stage_opt_frame (hlaw : DnsResponderArena.MemoryLawful MI) {row : Option fictionet_proto_dns.dns_message.Record}
    {reply' : responder.write.Reply} (run : responder.write.Server.stage_opt MI s query reply = ok (row, s', reply')) : Frame MI s s' := by
  cases (stage_opt_effect MI s query reply _ _ _).mp run with
  | noRoot root | plain root => exact stage_frame hlaw root
  | noCode root _ code | coded root _ code => exact (stage_frame hlaw root).trans (stage_frame hlaw code)

theorem sized_writes (hlaw : DnsResponderArena.MemoryLawful MI) {room : Usize}
    (run : Sized MI s query reply room out outcome s' out') : Writes MI s out s' out' := by
  cases run with
  | whole _ _ emit | required _ _ _ _ _ emit => exact emit_writes emit
  | truncated _ _ _ _ _ emit => exact emit_truncated_writes hlaw emit

theorem finish_writes (hlaw : DnsResponderArena.MemoryLawful MI)
    (run : responder.write.Server.finish MI s query reply on truncate out = ok (outcome, s', out')) : Writes MI s out s' out' := by
  obtain ⟨_, _, _, run⟩ := (finish_effect MI s query reply on truncate out _ _ _).mp run
  cases run with
  | plain _ sized => exact sized_writes hlaw sized
  | unstaged _ _ stage => exact ⟨stage_opt_frame hlaw stage, rfl⟩
  | unplaced _ _ stage put => exact ⟨(stage_opt_frame hlaw stage).trans (put_keeps MI hlaw _ _ _ 0 put).frame, rfl⟩
  | placed _ _ stage put sized =>
    exact .after ((stage_opt_frame hlaw stage).trans (put_keeps MI hlaw _ _ _ 0 put).frame) (sized_writes hlaw sized)

end DnsResponderWrites
