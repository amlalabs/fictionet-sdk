import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Resolve.Push

/-! # `Server::dname`, the one place proofs read it

A name below the DNAME record `d` (RFC 6672 3.2 step 3c): the DNAME, added
once (`add_once`); then, when the name with the DNAME's owner replaced by
its target fits in 255 octets, a CNAME from the name to that new name,
staged (the name's prefix, `stage_again`, then the DNAME's target,
`stage_octets`) and pushed; then the new name to follow, unless the QTYPE is
CNAME or `*`. A new name longer than 255 octets is YXDOMAIN (RFC 6672 2.2).

`Shape` is how the prefix is read; `Tail` is the CNAME's synthesis. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The step after the synthesized CNAME: `Full`, `Done` for a QTYPE of CNAME
or `*`, else the new name at `name`, `t` octets long. -/
def dnameStep (r : core.result.Result Unit responder.resolve.Full) (qtype : Std.U16) (nm t : Usize) :
    core.result.Result responder.resolve.Step responder.resolve.Full :=
  match r with
  | .Err _ => .Err ()
  | .Ok _ =>
    if (qtype = responder.store.CNAME) || (qtype = responder.resolve.ANY) then .Ok .Done
    else .Ok (.Next nm t)

variable {M Z R B O S X : Type}

namespace Dname

/-- DNAME row `d` is `row`, and the name at `at_` is `prefix` octets of
labels above the DNAME's owner. -/
inductive Shape (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (d at_ : Usize) : responder.RecordRow → Usize → Prop
  | mk {row : responder.RecordRow} {st o : Slice U8} {above labels up skipped pre : Usize}
      (read : responder.store.Server.record MI s d = ok row)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (octets : responder.store.Server.octets MI s = ok o)
      (ownerLabels : zones.labels o row.owner = ok above)
      (nameLabels : zones.labels st at_ = ok labels)
      (up_ : labels.val = up.val + above.val)
      (skip : zones.skip st at_ up = ok skipped)
      (prefix_ : skipped.val = pre.val + at_.val) :
      Shape MI s d at_ row pre

/-- The CNAME to the new name: the prefix staged again, the DNAME's target
staged after it, the record pushed. -/
inductive Tail (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (at_ len : Usize) (row : responder.RecordRow) (pre t : Usize) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | againFull {s2 : responder.Server M Z R B O S X} {reply2 : responder.write.Reply}
      (again : responder.write.Server.stage_again MI s reply at_ pre = ok (none, s2, reply2)) :
      Tail MI s reply at_ len row pre t (.Err ()) s2 reply2
  | dataFull {nm : Usize} {s2 s3 : responder.Server M Z R B O S X}
      {reply2 reply3 : responder.write.Reply}
      (again : responder.write.Server.stage_again MI s reply at_ pre = ok (some nm, s2, reply2))
      (stage : responder.write.Server.stage_octets MI s2 reply2 row.data row.data_len =
        ok (none, s3, reply3)) :
      Tail MI s reply at_ len row pre t (.Err ()) s3 reply3
  | pushed {nm a3 e de : Usize} {s2 s3 s4 : responder.Server M Z R B O S X}
      {reply2 reply3 reply4 : responder.write.Reply} {rec : fictionet_proto_dns.dns_message.Record}
      {r : core.result.Result Unit responder.resolve.Full}
      (again : responder.write.Server.stage_again MI s reply at_ pre = ok (some nm, s2, reply2))
      (stage : responder.write.Server.stage_octets MI s2 reply2 row.data row.data_len =
        ok (some a3, s3, reply3))
      (nameEnd : e.val = at_.val + len.val)
      (dataEnd : de.val = nm.val + pre.val + row.data_len.val)
      (built : Built rec at_ e responder.store.CNAME row.class row.ttl nm de)
      (push : responder.resolve.Server.push MI s3 reply3 .Answer rec = ok (r, s4, reply4)) :
      Tail MI s reply at_ len row pre t (dnameStep r reply4.qtype nm t) s4 reply4

/-- What a run of `dname` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (d at_ len : Usize) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | onceFull {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (once : responder.resolve.Server.add_once MI s reply reply.answers d = ok (.Err (), s1, reply1)) :
      Run MI s reply d at_ len (.Err ()) s1 reply1
  | long {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      {row : responder.RecordRow} {pre t : Usize}
      (once : responder.resolve.Server.add_once MI s reply reply.answers d = ok (.Ok (), s1, reply1))
      (shape : Shape MI s1 d at_ row pre) (newLen : t.val = pre.val + row.data_len.val)
      (tooLong : responder.names.NAME_MAX.val < t.val) :
      Run MI s reply d at_ len (.Ok .Done) s1 { reply1 with rcode := responder.write.YXDOMAIN }
  | short {s1 s' : responder.Server M Z R B O S X} {reply1 reply' : responder.write.Reply}
      {row : responder.RecordRow} {pre t : Usize}
      {res : core.result.Result responder.resolve.Step responder.resolve.Full}
      (once : responder.resolve.Server.add_once MI s reply reply.answers d = ok (.Ok (), s1, reply1))
      (shape : Shape MI s1 d at_ row pre) (newLen : t.val = pre.val + row.data_len.val)
      (fits : t.val ≤ responder.names.NAME_MAX.val)
      (tail : Tail MI s1 reply1 at_ len row pre t res s' reply') :
      Run MI s reply d at_ len res s' reply'

variable {MI : responder.Memory M Z R B O S X}

set_option hygiene false in
/-- The prefix of `dname` past `add_once`, read off the fields of a `Shape`. -/
local macro "shape_mpr" : tactic => `(tactic| (
    simp only [read, view, octets, ownerLabels, nameLabels, bind_ok]
    rw [sub_eq_of_val up_, bind_ok, skip, bind_ok, sub_eq_of_val prefix_, bind_ok,
      add_eq_of_val newLen, bind_ok]))

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {d at_ len : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply d at_ len res s' reply') :
    responder.resolve.Server.dname MI s reply d at_ len = ok (res, s', reply') := by
  unfold responder.resolve.Server.dname
  cases run with
  | onceFull once =>
    simp only [once, bind_ok, uncurry_apply_pair, branch_err, residual_err]
  | @long s1 reply1 row pre t once shape newLen tooLong =>
    simp only [once, bind_ok, uncurry_apply_pair, branch_ok]
    cases shape with
    | mk read view octets ownerLabels nameLabels up_ skip prefix_ =>
    shape_mpr
    have : t > responder.names.NAME_MAX := by scalar_tac
    simp only [this, ↓reduceIte]
  | @short s1 s' reply1 reply' row pre t res once shape newLen fits tail =>
    simp only [once, bind_ok, uncurry_apply_pair, branch_ok]
    cases shape with
    | mk read view octets ownerLabels nameLabels up_ skip prefix_ =>
    shape_mpr
    have : ¬ t > responder.names.NAME_MAX := by scalar_tac
    simp only [this, ↓reduceIte]
    cases tail with
    | againFull again => simp only [again, bind_ok, uncurry_apply_pair]
    | dataFull again stage =>
      simp only [again, bind_ok, uncurry_apply_pair, stage, core.option.Option.is_none,
        Option.isNone_none, ↓reduceIte]
    | @pushed nm a3 e de s2 s3 s4 reply2 reply3 reply4 rec r again stage nameEnd dataEnd built push =>
      simp only [again, bind_ok, uncurry_apply_pair, stage, core.option.Option.is_none,
        Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i5, hi5, hi5v⟩ := add_fits nm pre (by have := de.hBounds; scalar_tac)
      rw [add_eq_of_val nameEnd, bind_ok, hi5, bind_ok, add_eq_of_val (z := de) (by rw [hi5v]; exact dataEnd),
        bind_ok]
      cases rec with
      | mk pn knd cls tl dt =>
      cases pn with
      | mk wire =>
      cases wire with
      | mk ns ne =>
      cases dt with
      | mk ds de' =>
      cases built with
      | mk h1 h2 h3 h4 h5 h6 h7 =>
      dsimp only at h1 h2 h3 h4 h5 h6 h7
      subst h1 h2 h3 h4 h5 h6 h7
      rw [push, bind_ok]
      simp only [uncurry_apply_pair]
      cases r with
      | Ok u =>
        simp only [branch_ok, bind_ok, dnameStep]
        split <;> rfl
      | Err u => cases u; simp only [branch_err, bind_ok, residual_err, dnameStep]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {d at_ len : Usize}
    {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.dname MI s reply d at_ len = ok (res, s', reply')) :
    Run MI s reply d at_ len res s' reply' := by
  unfold responder.resolve.Server.dname at h
  obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
  have once := hbind.run; have h := hbind.rest
  simp only [uncurry_apply_pair] at h
  cases ra with
  | Err u =>
    cases u
    simp only [branch_err, bind_ok, residual_err] at h
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .onceFull once
  | Ok u =>
    cases u
    simp only [branch_ok, bind_ok] at h
    obtain ⟨row, read, h⟩ := bind_inv h
    obtain ⟨st, view, h⟩ := bind_inv h
    obtain ⟨o, octets, h⟩ := bind_inv h
    obtain ⟨above, ownerLabels, h⟩ := bind_inv h
    obtain ⟨labels, nameLabels, h⟩ := bind_inv h
    obtain ⟨up, hup, h⟩ := bind_inv h
    obtain ⟨skipped, skip, h⟩ := bind_inv h
    obtain ⟨pre, hpre, h⟩ := bind_inv h
    obtain ⟨t, ht, h⟩ := bind_inv h
    have shape : Shape MI s1 d at_ row pre :=
      .mk read view octets ownerLabels nameLabels (sub_val hup) skip (sub_val hpre)
    have newLen := add_val ht
    split at h
    · rename_i gt
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .long once shape newLen (by scalar_tac)
    · rename_i le
      have fits : t.val ≤ responder.names.NAME_MAX.val := by scalar_tac
      refine .short once shape newLen fits ?_
      obtain ⟨o2, s2, reply2, hbind⟩ := bind_inv3 h
      have again := hbind.run; have h := hbind.rest
      simp only [uncurry_apply_pair] at h
      cases o2 with
      | none =>
        simp only at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .againFull again
      | some nm =>
        simp only at h
        obtain ⟨o3, s3, reply3, hbind⟩ := bind_inv3 h
        have stage := hbind.run; have h := hbind.rest
        simp only [uncurry_apply_pair] at h
        cases o3 with
        | none =>
          try simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
          obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
          exact .dataFull again stage
        | some a3 =>
          try simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            ↓reduceIte] at h
          obtain ⟨e, he, h⟩ := bind_inv h
          obtain ⟨i5, hi5, h⟩ := bind_inv h
          obtain ⟨de, hde, h⟩ := bind_inv h
          obtain ⟨r, s4, reply4, hbind⟩ := bind_inv3 h
          have push := hbind.run; have h := hbind.rest
          simp only [uncurry_apply_pair] at h
          have dataEnd : de.val = nm.val + pre.val + row.data_len.val := by
            have := add_val hi5; have := add_val hde; omega
          cases r with
          | Ok u =>
            cases u
            simp only [branch_ok, bind_ok] at h
            have hstep : (if (reply4.qtype = responder.store.CNAME) ||
                (reply4.qtype = responder.resolve.ANY) then
                ok (core.result.Result.Ok responder.resolve.Step.Done, s4, reply4)
              else ok (core.result.Result.Ok (responder.resolve.Step.Next nm t), s4, reply4) :
                Result _) = ok (dnameStep (.Ok ()) reply4.qtype nm t, s4, reply4) := by
              unfold dnameStep; split <;> rfl
            rw [hstep] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .pushed again stage (add_val he) dataEnd
              { name_start := rfl, name_end := rfl, kind := rfl, class_ := rfl, ttl := rfl,
                data_start := rfl, data_end := rfl } push
          | Err u =>
            cases u
            simp only [branch_err, bind_ok, residual_err] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .pushed (r := .Err ()) again stage (add_val he) dataEnd
              { name_start := rfl, name_end := rfl, kind := rfl, class_ := rfl, ttl := rfl,
                data_start := rfl, data_end := rfl } push

end Dname

/-- The effect lemma of `dname`. -/
theorem dname_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (d at_ len : Usize)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.dname MI s reply d at_ len = ok (res, s', reply') ↔
      Dname.Run MI s reply d at_ len res s' reply' :=
  ⟨Dname.to_run, Dname.of_run⟩

end DnsEffect.Responder.Resolve
