import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::one_name`, the one place proofs read it

One name of the answer (RFC 1034 4.3.2 steps 2 and 3). A name followed
before (`followed`, not the first) is a CNAME loop: SERVFAIL (RFC 1034
3.6.2). A name in no zone held here is `outside` for the question's name and
ends the answer otherwise. In the zone that holds it (`best_zone`, then
`ds_zone`): below a cut, a referral (`referral`), except a DS query at the
cut, answered from the node (`node`); else AA for the question's name and
the node, NODATA (`negative`), a DNAME above it (`dname`) or no such name
(`absent`).

`Look` is the loop test and the zone lookup; `Zoned` adds the zone and its
cut. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Whether the name closes a CNAME loop: not the first, and followed before. -/
def loopB (first followed : Bool) : Bool := (¬ first) && followed

/-- The AA bit `one_name` answers with: set for the question's name, kept
otherwise. -/
def aaOf (first : Bool) (reply : responder.write.Reply) : Bool := if first then true else reply.aa

/-- Whether one TYPE is tried for QTYPE ANY, after the first try had no room. -/
def isTried : responder.write.AnyAnswer → Bool
  | .One (some _) => true
  | _ => false

variable {M Z R B O S X : Type}

namespace OneName

/-- No loop, and the zone lookup for the name at `at_`. -/
inductive Look (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ : Usize) (first : Bool) : Slice U8 → Option Usize → Prop
  | mk {b : Bool} {st : Slice U8} {zone : Option Usize}
      (followed : responder.resolve.Server.followed MI s reply at_ = ok b)
      (noLoop : loopB first b = false)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (best : responder.store.Server.best_zone MI s st at_ reply.qclass = ok zone) :
      Look MI s reply at_ first st zone

/-- The zone `z` the name is answered from, and the cut above it in `z`. -/
inductive Zoned (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ : Usize) (first : Bool) :
    Slice U8 → Usize → Option Usize → Prop
  | mk {st : Slice U8} {best z : Usize} {o : Option Usize}
      (look : Look MI s reply at_ first st (some best))
      (ds : responder.resolve.Server.ds_zone MI s best reply.qtype at_ = ok z)
      (cut : responder.store.Server.cut_of MI s z st at_ = ok o) :
      Zoned MI s reply at_ first st z o

/-- What a run of `one_name` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ len : Usize) (first : Bool) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | loop {b : Bool} (followed : responder.resolve.Server.followed MI s reply at_ = ok b)
      (isLoop : loopB first b = true) :
      Run MI s reply at_ len first ask (.Ok .Done) s { reply with rcode := responder.write.SERVFAIL }
  | outsideFirst {st : Slice U8} {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (look : Look MI s reply at_ first st none) (isFirst : first = true)
      (outside : responder.resolve.Server.outside MI s reply at_ = ok (s1, reply1)) :
      Run MI s reply at_ len first ask (.Ok .Done) s1 reply1
  | outsideLater {st : Slice U8} (look : Look MI s reply at_ first st none) (notFirst : first = false) :
      Run MI s reply at_ len first ask (.Ok .Done) s reply
  | node {st : Slice U8} {z : Usize}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (zoned : Zoned MI s reply at_ first st z none)
      (exists_ : responder.store.Server.exists_at MI s z st at_ = ok true)
      (node : responder.resolve.Server.node MI s { reply with aa := aaOf first reply } z at_ len =
        ok (res, s', reply')) :
      Run MI s reply at_ len first ask res s' reply'
  | nodata {st : Slice U8} {z : Usize} {r : core.result.Result Unit responder.resolve.Full}
      {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (zoned : Zoned MI s reply at_ first st z none)
      (noData : responder.store.Server.exists_at MI s z st at_ = ok false)
      (held : responder.store.Server.name_exists MI s z st at_ = ok true)
      (neg : responder.resolve.Server.negative MI s { reply with aa := aaOf first reply } z
        responder.write.NOERROR = ok (r, s1, reply1)) :
      Run MI s reply at_ len first ask (doneOr r) s1 reply1
  | absent {st : Slice U8} {z : Usize}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (zoned : Zoned MI s reply at_ first st z none)
      (noData : responder.store.Server.exists_at MI s z st at_ = ok false)
      (notHeld : responder.store.Server.name_exists MI s z st at_ = ok false)
      (noDname : responder.store.Server.dname_above MI s z st at_ = ok none)
      (absent : responder.resolve.Server.absent MI s { reply with aa := aaOf first reply } z at_ len
        ask = ok (res, s', reply')) :
      Run MI s reply at_ len first ask res s' reply'
  | dname {st : Slice U8} {z d : Usize}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (zoned : Zoned MI s reply at_ first st z none)
      (noData : responder.store.Server.exists_at MI s z st at_ = ok false)
      (notHeld : responder.store.Server.name_exists MI s z st at_ = ok false)
      (above : responder.store.Server.dname_above MI s z st at_ = ok (some d))
      (dname : responder.resolve.Server.dname MI s { reply with aa := aaOf first reply } d at_ len =
        ok (res, s', reply')) :
      Run MI s reply at_ len first ask res s' reply'
  | dsAtCut {st : Slice U8} {z c : Usize} {b : Bool}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (zoned : Zoned MI s reply at_ first st z (some c))
      (atCut : responder.resolve.Server.at_cut MI s c at_ = ok b)
      (isDs : ((reply.qtype = responder.store.DS) && b) = true)
      (node : responder.resolve.Server.node MI s { reply with aa := aaOf first reply } z at_ len =
        ok (res, s', reply')) :
      Run MI s reply at_ len first ask res s' reply'
  | referral {st : Slice U8} {z c : Usize} {b : Bool}
      {r : core.result.Result Unit responder.resolve.Full}
      {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (zoned : Zoned MI s reply at_ first st z (some c))
      (atCut : responder.resolve.Server.at_cut MI s c at_ = ok b)
      (notDs : ((reply.qtype = responder.store.DS) && b) = false) (notTried : isTried reply.any = false)
      (ref : responder.resolve.Server.referral MI s reply z c = ok (r, s1, reply1)) :
      Run MI s reply at_ len first ask (doneOr r) s1 reply1
  /-- A referral is the same for every TYPE, and has been tried. -/
  | triedCut {st : Slice U8} {z c : Usize} {b : Bool}
      (zoned : Zoned MI s reply at_ first st z (some c))
      (atCut : responder.resolve.Server.at_cut MI s c at_ = ok b)
      (notDs : ((reply.qtype = responder.store.DS) && b) = false) (tried : isTried reply.any = true) :
      Run MI s reply at_ len first ask (.Err ()) s reply

variable {MI : responder.Memory M Z R B O S X}

private theorem loop_eq (first b : Bool) : ((¬ first) && b) = loopB first b := rfl

private theorem aa_ok (first : Bool) (reply : responder.write.Reply) :
    (if first then ok true else ok reply.aa : Result Bool) = ok (aaOf first reply) := by
  unfold aaOf; split <;> rfl

set_option hygiene false in
/-- The prefix of `one_name` up to the zone lookup, read off `Look`. -/
local macro "look_mpr" : tactic => `(tactic| (
    obtain ⟨followed, noLoop, view, best⟩ := look
    rw [followed, bind_ok, loop_eq, noLoop]
    simp only [Bool.false_eq_true, ↓reduceIte, view, best, bind_ok]))

set_option hygiene false in
/-- The prefix of `one_name` up to the cut, read off `Zoned`. -/
local macro "zoned_mpr" : tactic => `(tactic| (
    obtain ⟨look, ds, cut⟩ := zoned
    look_mpr
    simp only [ds, cut, bind_ok]))

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {ask : responder.Ask}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply at_ len first ask res s' reply') :
    responder.resolve.Server.one_name MI s reply at_ len first ask = ok (res, s', reply') := by
  unfold responder.resolve.Server.one_name
  cases run with
  | loop followed isLoop =>
    rw [followed, bind_ok, loop_eq, isLoop]
    simp only [↓reduceIte]
  | outsideFirst look isFirst outside =>
    subst isFirst
    look_mpr
    simp only [↓reduceIte, outside, bind_ok, uncurry_apply_pair]
  | outsideLater look notFirst =>
    subst notFirst
    look_mpr
  | node zoned exists_ node =>
    zoned_mpr
    simp only [aa_ok, bind_ok, exists_, ↓reduceIte, node]
  | @nodata st z r s1 reply1 zoned noData held neg =>
    zoned_mpr
    simp only [aa_ok, bind_ok, noData, Bool.false_eq_true, ↓reduceIte, held, neg, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]
  | absent zoned noData notHeld noDname absent =>
    zoned_mpr
    simp only [aa_ok, bind_ok, noData, Bool.false_eq_true, ↓reduceIte, notHeld, noDname, absent]
  | dname zoned noData notHeld above dname =>
    zoned_mpr
    simp only [aa_ok, bind_ok, noData, Bool.false_eq_true, ↓reduceIte, notHeld, above, dname]
  | dsAtCut zoned atCut isDs node =>
    zoned_mpr
    simp only [atCut, bind_ok, isDs, ↓reduceIte, aa_ok, node]
  | @referral st z c b r s1 reply1 zoned atCut notDs notTried ref =>
    zoned_mpr
    rcases is : reply.any with _ | (_ | _)
    case One.some => rw [is] at notTried; cases notTried
    all_goals
      simp only [atCut, bind_ok, notDs, Bool.false_eq_true, ↓reduceIte, ref, uncurry_apply_pair]
      cases r with
      | Ok u => simp only [branch_ok, bind_ok, doneOr]
      | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]
  | triedCut zoned atCut notDs tried =>
    zoned_mpr
    rcases is : reply.any with _ | (_ | _) <;> rw [is] at tried <;> cases tried
    simp only [atCut, bind_ok, notDs, Bool.false_eq_true, ↓reduceIte]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {at_ len : Usize}
    {first : Bool} {ask : responder.Ask}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.one_name MI s reply at_ len first ask = ok (res, s', reply')) :
    Run MI s reply at_ len first ask res s' reply' := by
  unfold responder.resolve.Server.one_name at h
  obtain ⟨b, followed, h⟩ := bind_inv h
  rw [loop_eq] at h
  cases hl : loopB first b
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨st, view, h⟩ := bind_inv h
    obtain ⟨zone, best, h⟩ := bind_inv h
    have look : Look MI s reply at_ first st zone := .mk followed hl view best
    cases zone with
    | none =>
      simp only at h
      cases first
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .outsideLater look rfl
      · simp only [↓reduceIte] at h
        obtain ⟨⟨s1, reply1⟩, outside, h⟩ := bind_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .outsideFirst look rfl outside
    | some bz =>
      simp only at h
      obtain ⟨z, ds, h⟩ := bind_inv h
      obtain ⟨o, cut, h⟩ := bind_inv h
      have zoned : Zoned MI s reply at_ first st z o := .mk look ds cut
      cases o with
      | none =>
        simp only [aa_ok, bind_ok] at h
        obtain ⟨e, ex, h⟩ := bind_inv h
        cases e
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨n, held, h⟩ := bind_inv h
          cases n
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨o1, above, h⟩ := bind_inv h
            cases o1 with
            | none => exact .absent zoned ex held above h
            | some d => exact .dname zoned ex held above h
          · simp only [↓reduceIte] at h
            obtain ⟨r, s1, reply1, hbind⟩ := bind_inv3 h
            have neg := hbind.run; have h := hbind.rest
            simp only [uncurry_apply_pair] at h
            cases r with
            | Ok u =>
              simp only [branch_ok, bind_ok] at h
              obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
              exact .nodata (r := .Ok u) zoned ex held neg
            | Err u =>
              cases u
              simp only [branch_err, bind_ok, residual_err] at h
              obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
              exact .nodata (r := .Err ()) zoned ex held neg
        · simp only [↓reduceIte] at h
          exact .node zoned ex h
      | some c =>
        simp only at h
        obtain ⟨b1, atCut, h⟩ := bind_inv h
        cases hds : ((reply.qtype = responder.store.DS) && b1)
        · simp only [hds, Bool.false_eq_true, ↓reduceIte] at h
          cases tried : isTried reply.any
          case true =>
            rcases is : reply.any with _ | (_ | _) <;> rw [is] at tried <;> cases tried
            simp only [is, bind_ok, ↓reduceIte] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .triedCut zoned atCut hds (by rw [is]; rfl)
          obtain ⟨b2, same, h⟩ := bind_inv h
          obtain rfl : b2 = false := by
            rcases is : reply.any with _ | (_ | _) <;> rw [is] at tried same <;> cases tried <;> exact (Lib.ok_inj same).symm
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨r, s1, reply1, hbind⟩ := bind_inv3 h
          have ref := hbind.run; have h := hbind.rest
          simp only [uncurry_apply_pair] at h
          cases r with
          | Ok u =>
            simp only [branch_ok, bind_ok] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .referral (r := .Ok u) zoned atCut hds tried ref
          | Err u =>
            cases u
            simp only [branch_err, bind_ok, residual_err] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .referral (r := .Err ()) zoned atCut hds tried ref
        · simp only [hds, ↓reduceIte, aa_ok, bind_ok] at h
          exact .dsAtCut zoned atCut hds h
  · simp only [hl, ↓reduceIte] at h
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .loop followed hl

end OneName

/-- The effect lemma of `one_name`. -/
theorem one_name_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ len : Usize) (first : Bool) (ask : responder.Ask)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.one_name MI s reply at_ len first ask = ok (res, s', reply') ↔
      OneName.Run MI s reply at_ len first ask res s' reply' :=
  ⟨OneName.to_run, OneName.of_run⟩

end DnsEffect.Responder.Resolve
