import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::closest`, the one place proofs read it

The closest encloser of the name at `at` is at `ancestor` (RFC 4592 2.2.1):
`*.` and the encloser are staged after the reply's stage (`Staged`), and the
wildcard there, if zone `z` holds it, gives the answer (`wildcard`);
otherwise the name does not exist (`nxdomain`, with the stage cut back). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The label `*` in wire form, which `closest` stages before the encloser. -/
def starLabel : Slice U8 := Array.to_slice (Array.make 2#usize [1#u8, 42#u8])

variable {M Z R B O S X : Type}

namespace Closest

/-- Staging `*.` and the encloser at `ancestor`: whether both went in. -/
inductive Staged (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (ancestor : Usize) :
    Bool → responder.Server M Z R B O S X → responder.write.Reply → Prop
  | starFull {st : Slice U8} {e rest : Usize} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (nameEnd : zones.name_end st ancestor = ok e) (rest_ : e.val = rest.val + ancestor.val)
      (stage : responder.write.Server.stage MI s reply starLabel 0#usize 2#usize =
        ok (none, s1, reply1)) :
      Staged MI s reply ancestor false s1 reply1
  | ancestorFull {st : Slice U8} {e rest a : Usize} {s1 s2 : responder.Server M Z R B O S X}
      {reply1 reply2 : responder.write.Reply}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (nameEnd : zones.name_end st ancestor = ok e) (rest_ : e.val = rest.val + ancestor.val)
      (stage : responder.write.Server.stage MI s reply starLabel 0#usize 2#usize =
        ok (some a, s1, reply1))
      (again : responder.write.Server.stage_again MI s1 reply1 ancestor rest = ok (none, s2, reply2)) :
      Staged MI s reply ancestor false s2 reply2
  | staged {st : Slice U8} {e rest a a2 : Usize} {s1 s2 : responder.Server M Z R B O S X}
      {reply1 reply2 : responder.write.Reply}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (nameEnd : zones.name_end st ancestor = ok e) (rest_ : e.val = rest.val + ancestor.val)
      (stage : responder.write.Server.stage MI s reply starLabel 0#usize 2#usize =
        ok (some a, s1, reply1))
      (again : responder.write.Server.stage_again MI s1 reply1 ancestor rest =
        ok (some a2, s2, reply2)) :
      Staged MI s reply ancestor true s2 reply2

/-- What a run of `closest` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len ancestor : Usize) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | full {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (staged : Staged MI s reply ancestor false s1 reply1) :
      Run MI s reply z at_ len ancestor ask (.Err ()) s1 reply1
  | wildcard {s2 s' : responder.Server M Z R B O S X} {reply2 reply' : responder.write.Reply}
      {st2 : Slice U8} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      (staged : Staged MI s reply ancestor true s2 reply2)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st2)
      (held : responder.store.Server.name_exists MI s2 z st2 reply.staged = ok true)
      (wild : responder.resolve.Server.wildcard MI s2 reply2 z at_ len reply.staged =
        ok (res, s', reply')) :
      Run MI s reply z at_ len ancestor ask res s' reply'
  | nxdomain {s2 s' : responder.Server M Z R B O S X} {reply2 reply' : responder.write.Reply}
      {st2 : Slice U8} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      (staged : Staged MI s reply ancestor true s2 reply2)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s2.arenas.stage = ok st2)
      (notHeld : responder.store.Server.name_exists MI s2 z st2 reply.staged = ok false)
      (nx : responder.resolve.Server.nxdomain MI s2 { reply2 with staged := reply.staged } z at_ len
        ask = ok (res, s', reply')) :
      Run MI s reply z at_ len ancestor ask res s' reply'

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {z at_ len ancestor : Usize} {ask : responder.Ask}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply z at_ len ancestor ask res s' reply') :
    responder.resolve.Server.closest MI s reply z (at_, len) ancestor ask = ok (res, s', reply') := by
  unfold responder.resolve.Server.closest
  simp only [uncurry_apply_pair]
  cases run with
  | full staged =>
    cases staged with
    | starFull view nameEnd rest_ stage =>
      simp only [view, nameEnd, bind_ok, lift]
      rw [sub_eq_of_val rest_, bind_ok]
      erw [stage]
      simp only [bind_ok]
      simp only [uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, Option.isNone_some, ↓reduceIte]
    | ancestorFull view nameEnd rest_ stage again =>
      simp only [view, nameEnd, bind_ok, lift]
      rw [sub_eq_of_val rest_, bind_ok]
      erw [stage]
      simp only [bind_ok]
      simp only [uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [again, bind_ok]
      simp only [uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, Option.isNone_some, ↓reduceIte]
  | wildcard staged view2 held wild =>
    cases staged with
    | staged view nameEnd rest_ stage again =>
      simp only [view, nameEnd, bind_ok, lift]
      rw [sub_eq_of_val rest_, bind_ok]
      erw [stage]
      simp only [bind_ok]
      simp only [uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [again, bind_ok]
      simp only [uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        view2, held, bind_ok, wild]
  | nxdomain staged view2 notHeld nx =>
    cases staged with
    | staged view nameEnd rest_ stage again =>
      simp only [view, nameEnd, bind_ok, lift]
      rw [sub_eq_of_val rest_, bind_ok]
      erw [stage]
      simp only [bind_ok]
      simp only [uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [again, bind_ok]
      simp only [uncurry_apply_pair, core.option.Option.is_none, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        view2, notHeld, bind_ok, nx]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {z at_ len ancestor : Usize} {ask : responder.Ask}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.closest MI s reply z (at_, len) ancestor ask = ok (res, s', reply')) :
    Run MI s reply z at_ len ancestor ask res s' reply' := by
  unfold responder.resolve.Server.closest at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨st, view, h⟩ := bind_inv h
  obtain ⟨e, nameEnd, h⟩ := bind_inv h
  obtain ⟨rest, hrest, h⟩ := bind_inv h
  have rest_ := sub_val hrest
  simp only [lift, bind_ok] at h
  obtain ⟨o, s1, reply1, hbind⟩ := bind_inv3 h
  have hstage := hbind.run; have h := hbind.rest
  have stage : responder.write.Server.stage MI s reply starLabel 0#usize 2#usize = ok (o, s1, reply1) :=
    hstage
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    try simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .full (.starFull view nameEnd rest_ stage)
  | some a =>
    try simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o2, s2, reply2, hbind⟩ := bind_inv3 h
    have again := hbind.run; have h := hbind.rest
    simp only [uncurry_apply_pair] at h
    cases o2 with
    | none =>
      try simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .full (.ancestorFull view nameEnd rest_ stage again)
    | some a2 =>
      try simp only [core.option.Option.is_none, Option.isNone_none, Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte] at h
      have staged : Staged MI s reply ancestor true s2 reply2 := .staged view nameEnd rest_ stage again
      obtain ⟨st2, view2, h⟩ := bind_inv h
      obtain ⟨b, held, h⟩ := bind_inv h
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact .nxdomain staged view2 held h
      · simp only [↓reduceIte] at h
        exact .wildcard staged view2 held h

end Closest

/-- The effect lemma of `closest`. -/
theorem closest_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len ancestor : Usize) (ask : responder.Ask)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.closest MI s reply z (at_, len) ancestor ask = ok (res, s', reply') ↔
      Closest.Run MI s reply z at_ len ancestor ask res s' reply' :=
  ⟨Closest.to_run, Closest.of_run⟩

end DnsEffect.Responder.Resolve
