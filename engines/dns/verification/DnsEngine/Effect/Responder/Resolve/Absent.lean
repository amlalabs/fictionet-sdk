import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::absent`, the one place proofs read it

A name that does not exist in zone `z` and is below no DNAME: its ancestors
one label up at a time (`zones::skip`), the first that `name_exists` holds
is the closest encloser (`closest`, RFC 4592 3.3.1); with none, NXDOMAIN
(`nxdomain`). The translation hands the loop the server's fields one by
one; `Walk` reads the server whole. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace Absent

/-- The walk up from `k` labels above the name, the stage read as `st` and
the name's labels counted as `labels`. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len : Usize) (ask : responder.Ask) (st : Slice U8)
    (labels : Usize) :
    Usize → core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | up {k k1 ancestor : Usize} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (le : k.val ≤ labels.val) (skip : zones.skip st at_ k = ok ancestor)
      (notHeld : responder.store.Server.name_exists MI s z st ancestor = ok false)
      (step : k1.val = k.val + 1)
      (rest : Walk MI s reply z at_ len ask st labels k1 res s' reply') :
      Walk MI s reply z at_ len ask st labels k res s' reply'
  | closest {k ancestor : Usize}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (le : k.val ≤ labels.val) (skip : zones.skip st at_ k = ok ancestor)
      (held : responder.store.Server.name_exists MI s z st ancestor = ok true)
      (found : responder.resolve.Server.closest MI s reply z (at_, len) ancestor ask =
        ok (res, s', reply')) :
      Walk MI s reply z at_ len ask st labels k res s' reply'
  | none {k : Usize} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (past : labels.val < k.val)
      (nx : responder.resolve.Server.nxdomain MI s reply z at_ len ask = ok (res, s', reply')) :
      Walk MI s reply z at_ len ask st labels k res s' reply'

/-- What a run of `absent` answered: the stage read, the name's labels
counted, then the walk from one label up. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len : Usize) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | mk {st : Slice U8} {labels : Usize}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (count : zones.labels st at_ = ok labels)
      (walk : Walk MI s reply z at_ len ask st labels 1#usize res s' reply') :
      Run MI s reply z at_ len ask res s' reply'

variable {MI : responder.Memory M Z R B O S X}

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len : Usize}
    {ask : responder.Ask} {st : Slice U8} {labels k : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (walk : Walk MI s reply z at_ len ask st labels k res s' reply') :
    responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
      s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
      s.arenas.sections s.scratch reply z at_ len ask st labels k = ok (res, s', reply') := by
  induction walk with
  | @up k k1 ancestor res s' reply' le skip notHeld step rest ih =>
    unfold responder.resolve.Server.absent_loop
    have : k ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte, skip, bind_ok]
    rw [notHeld, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @closest k ancestor res s' reply' le skip held found =>
    unfold responder.resolve.Server.absent_loop
    have : k ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte, skip, bind_ok]
    rw [held, bind_ok]
    simp only [↓reduceIte]
    exact found
  | @none k res s' reply' past nx =>
    unfold responder.resolve.Server.absent_loop
    have : ¬ k ≤ labels := by scalar_tac
    simp only [this, ↓reduceIte]
    exact nx

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len : Usize}
    {ask : responder.Ask} {st : Slice U8} {labels k : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.absent_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
      s.config s.truncate s.arenas.zones s.arenas.records s.arenas.blocked s.arenas.octets s.arenas.stage
      s.arenas.sections s.scratch reply z at_ len ask st labels k = ok (res, s', reply')) :
    Walk MI s reply z at_ len ask st labels k res s' reply' := by
  unfold responder.resolve.Server.absent_loop at h
  split at h
  · rename_i le
    have le' : k.val ≤ labels.val := by scalar_tac
    obtain ⟨ancestor, skip, h⟩ := bind_inv h
    obtain ⟨b, hb, h⟩ := bind_inv h
    have held : responder.store.Server.name_exists MI s z st ancestor = ok b := hb
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k1, hk1, h⟩ := bind_inv h
      have step : k1.val = k.val + 1 := by have := add_val hk1; simpa using this
      exact .up le' skip held step (to_walk h)
    · simp only [↓reduceIte] at h
      exact .closest le' skip held h
  · rename_i gt
    exact .none (by scalar_tac) h
termination_by Usize.max + 1 - k.val
decreasing_by all_goals (have := add_val hk1; have := k1.hBounds; simp at this; scalar_tac)

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len : Usize}
    {ask : responder.Ask} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply z at_ len ask res s' reply') :
    responder.resolve.Server.absent MI s reply z at_ len ask = ok (res, s', reply') := by
  cases run with
  | mk view count walk =>
    unfold responder.resolve.Server.absent
    simp only [view, count, bind_ok]
    exact of_walk walk

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len : Usize}
    {ask : responder.Ask} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.absent MI s reply z at_ len ask = ok (res, s', reply')) :
    Run MI s reply z at_ len ask res s' reply' := by
  unfold responder.resolve.Server.absent at h
  obtain ⟨st, view, h⟩ := bind_inv h
  obtain ⟨labels, count, h⟩ := bind_inv h
  exact .mk view count (to_walk h)

end Absent

/-- The effect lemma of `absent`. -/
theorem absent_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len : Usize) (ask : responder.Ask)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.absent MI s reply z at_ len ask = ok (res, s', reply') ↔
      Absent.Run MI s reply z at_ len ask res s' reply' :=
  ⟨Absent.to_run, Absent.of_run⟩

end DnsEffect.Responder.Resolve
