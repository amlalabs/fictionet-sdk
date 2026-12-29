import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Resolve.Failed

/-! # `Server::standard`, the one place proofs read it

A standard query with one question and EDNS version 0 or none: REFUSED for
a QCLASS of 0 or of 254 and above; otherwise the answer `follow` builds,
finished (`write::Server::finish`), or SERVFAIL with the question alone
(`failed`) when the lookup ran out of room or left OPT less than
`OPT_ROOM` octets of the stage; a name the caller is asked about is copied
to `out` and handed back as `Outcome::Missing`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A QCLASS `standard` refuses: 0, or 254 and above. -/
def badClassB (reply : responder.write.Reply) : Bool :=
  (reply.qclass = 0#u16) || (reply.qclass >= 254#u16)

/-- The reply carries OPT and the stage `st` left it less than `OPT_ROOM`
octets. -/
def noRoomB (reply : responder.write.Reply) (st : Slice U8) : Bool :=
  reply.opt && (core.num.Usize.saturating_sub (Slice.len st) reply.staged < responder.resolve.OPT_ROOM)

/-- The outcome for a missing name: `Missing` when it was copied out, else
`NoRoom` with its length. -/
def missingOutcome (copied : Bool) (len : Usize) : responder.Outcome :=
  if copied then .Missing len else .NoRoom len

/-- A lookup step that is not `Missing`. -/
def Ends : responder.resolve.Step → Prop
  | .Missing _ _ => False
  | _ => True

variable {M Z R B O S X : Type}

namespace Standard

/-- What a run of `standard` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (q : responder.read.Query) (reply : responder.write.Reply) (on : responder.Transport)
    (out : Slice U8) (ask : responder.Ask) :
    responder.Outcome × responder.Server M Z R B O S X × Slice U8 → Prop
  | refused {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (bad : badClassB reply = true)
      (fin : responder.write.Server.finish MI s q { reply with rcode := responder.write.REFUSED } on
        out = ok res) :
      Run MI s q reply on out ask res
  | ended {step : responder.resolve.Step} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply} {st : Slice U8}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (good : badClassB reply = false)
      (follow : responder.resolve.Server.follow MI s reply ask = ok (.Ok step, s1, reply1))
      (ends : Ends step)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st)
      (room : noRoomB reply1 st = false)
      (fin : responder.write.Server.finish MI s1 q reply1 on out = ok res) :
      Run MI s q reply on out ask res
  | noRoom {step : responder.resolve.Step} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply} {st : Slice U8}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (good : badClassB reply = false)
      (follow : responder.resolve.Server.follow MI s reply ask = ok (.Ok step, s1, reply1))
      (ends : Ends step)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st)
      (noRoom : noRoomB reply1 st = true)
      (fin : responder.write.Server.finish MI s1 q (failedOf reply1) on out = ok res) :
      Run MI s q reply on out ask res
  | missing {a l : Usize} {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      {st : Slice U8} {b : Bool} {out1 : Slice U8}
      (good : badClassB reply = false)
      (follow : responder.resolve.Server.follow MI s reply ask = ok (.Ok (.Missing a l), s1, reply1))
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st)
      (copy : responder.names.copy st a l out 0#usize = ok (b, out1)) :
      Run MI s q reply on out ask (missingOutcome b l, s1, out1)
  | full {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
      (good : badClassB reply = false)
      (follow : responder.resolve.Server.follow MI s reply ask = ok (.Err (), s1, reply1))
      (fin : responder.write.Server.finish MI s1 q (failedOf reply1) on out = ok res) :
      Run MI s q reply on out ask res

variable {MI : responder.Memory M Z R B O S X}

private theorem bad_eq (reply : responder.write.Reply) :
    ((reply.qclass = 0#u16) || (reply.qclass >= 254#u16)) = badClassB reply := rfl

private theorem room_eq (reply : responder.write.Reply) (st : Slice U8) :
    (reply.opt && (core.num.Usize.saturating_sub (Slice.len st) reply.staged <
      responder.resolve.OPT_ROOM)) = noRoomB reply st := rfl

theorem of_run {s : responder.Server M Z R B O S X} {q : responder.read.Query}
    {reply : responder.write.Reply} {on : responder.Transport} {out : Slice U8} {ask : responder.Ask}
    {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
    (run : Run MI s q reply on out ask res) :
    responder.resolve.Server.standard MI s q reply on out ask = ok res := by
  unfold responder.resolve.Server.standard
  rw [bad_eq]
  cases run with
  | refused bad fin => simp only [bad, ↓reduceIte, fin]
  | @ended step s1 reply1 st res good follow ends view room fin =>
    simp only [good, Bool.false_eq_true, ↓reduceIte, follow, bind_ok, uncurry_apply_pair]
    cases step with
    | Missing a l => exact ends.elim
    | Next a l =>
      simp only [view, bind_ok, lift]
      rw [room_eq, room]
      simp only [Bool.false_eq_true, ↓reduceIte, fin]
    | Done =>
      simp only [view, bind_ok, lift]
      rw [room_eq, room]
      simp only [Bool.false_eq_true, ↓reduceIte, fin]
  | @noRoom step s1 reply1 st res good follow ends view noRoom fin =>
    simp only [good, Bool.false_eq_true, ↓reduceIte, follow, bind_ok, uncurry_apply_pair]
    cases step with
    | Missing a l => exact ends.elim
    | Next a l =>
      simp only [view, bind_ok, lift]
      rw [room_eq, noRoom]
      simp only [↓reduceIte, failed_eq, bind_ok, fin]
    | Done =>
      simp only [view, bind_ok, lift]
      rw [room_eq, noRoom]
      simp only [↓reduceIte, failed_eq, bind_ok, fin]
  | missing good follow view copy =>
    simp only [good, Bool.false_eq_true, ↓reduceIte, follow, bind_ok, uncurry_apply_pair, view, copy,
      missingOutcome]
    split <;> rfl
  | full good follow fin =>
    simp only [good, Bool.false_eq_true, ↓reduceIte, follow, bind_ok, uncurry_apply_pair, failed_eq,
      fin]

theorem to_run {s : responder.Server M Z R B O S X} {q : responder.read.Query}
    {reply : responder.write.Reply} {on : responder.Transport} {out : Slice U8} {ask : responder.Ask}
    {res : responder.Outcome × responder.Server M Z R B O S X × Slice U8}
    (h : responder.resolve.Server.standard MI s q reply on out ask = ok res) :
    Run MI s q reply on out ask res := by
  unfold responder.resolve.Server.standard at h
  rw [bad_eq] at h
  cases hb : badClassB reply
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, s1, reply1, hbind⟩ := bind_inv3 h
    have follow := hbind.run; have h := hbind.rest
    simp only [uncurry_apply_pair] at h
    cases r with
    | Err u =>
      cases u
      simp only [failed_eq, bind_ok] at h
      exact .full hb follow h
    | Ok step =>
      cases step with
      | Missing a l =>
        simp only at h
        obtain ⟨st, view, h⟩ := bind_inv h
        obtain ⟨⟨b, out1⟩, copy, h⟩ := bind_inv h
        simp only [uncurry_apply_pair] at h
        have e : (if b = true then ok (responder.Outcome.Missing l, s1, out1)
            else ok (responder.Outcome.NoRoom l, s1, out1) : Result _) =
            ok (missingOutcome b l, s1, out1) := by
          unfold missingOutcome; split <;> rfl
        rw [e] at h
        rw [← DnsEffect.Lib.ok_inj h]
        exact .missing hb follow view copy
      | Next a l =>
        try simp only [lift, bind_ok] at h
        obtain ⟨st, view, h⟩ := bind_inv h
        try simp only [lift, bind_ok] at h
        rw [room_eq] at h
        cases hr : noRoomB reply1 st
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
          exact .ended hb follow trivial view hr h
        · simp only [hr, ↓reduceIte, failed_eq, bind_ok] at h
          exact .noRoom hb follow trivial view hr h
      | Done =>
        try simp only [lift, bind_ok] at h
        obtain ⟨st, view, h⟩ := bind_inv h
        try simp only [lift, bind_ok] at h
        rw [room_eq] at h
        cases hr : noRoomB reply1 st
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
          exact .ended hb follow trivial view hr h
        · simp only [hr, ↓reduceIte, failed_eq, bind_ok] at h
          exact .noRoom hb follow trivial view hr h
  · simp only [hb, ↓reduceIte] at h
    exact .refused hb h

end Standard

/-- The effect lemma of `standard`. -/
theorem standard_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (q : responder.read.Query) (reply : responder.write.Reply) (on : responder.Transport)
    (out : Slice U8) (ask : responder.Ask)
    (res : responder.Outcome × responder.Server M Z R B O S X × Slice U8) :
    responder.resolve.Server.standard MI s q reply on out ask = ok res ↔
      Standard.Run MI s q reply on out ask res :=
  ⟨Standard.to_run, Standard.of_run⟩

namespace Standard

variable {MI : responder.Memory M Z R B O S X}

/-- A QCLASS `standard` refuses: `finish` of the REFUSED reply, an equation
over whole `Result`s, which the effect lemma over `ok` results cannot give. -/
theorem eq_refused {s : responder.Server M Z R B O S X} {q : responder.read.Query}
    {reply : responder.write.Reply} {on : responder.Transport} {out : Slice U8}
    {ask : responder.Ask} (bad : badClassB reply = true) :
    responder.resolve.Server.standard MI s q reply on out ask =
      responder.write.Server.finish MI s q { reply with rcode := responder.write.REFUSED } on out := by
  unfold responder.resolve.Server.standard
  rw [bad_eq]
  simp only [bad, ↓reduceIte]

end Standard

end DnsEffect.Responder.Resolve
