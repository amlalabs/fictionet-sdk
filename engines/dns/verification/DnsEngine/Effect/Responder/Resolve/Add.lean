import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Resolve.Push

/-! # `Server::add`, the one place proofs read it

`add` stages zone row `i` and puts it at the end of a section: the row's
owner is staged from the zone octets (`Owner::Own`) or is a name already in
the stage (`Owner::Staged`, a wildcard's or DNAME's owner), then its RDATA
is staged, then the record goes to `push`. It answers where the RDATA is in
the stage, or `Full` when the stage or the sections run out.

`add_effect` states a run as `Run`; `Named` is how the owner was placed. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- A `push` result carrying where the RDATA went. -/
def withData (r : core.result.Result Unit responder.resolve.Full) (data : Usize) :
    core.result.Result Usize responder.resolve.Full :=
  match r with
  | .Ok _ => .Ok data
  | .Err _ => .Err ()

variable {M Z R B O S X : Type}

namespace Add

/-- Where the owner of zone row `row` is in the stage: staged from the zone
octets, at `at_` to `e`, or not staged (the stage is full); or the given
staged name. -/
inductive Named (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (row : responder.RecordRow) :
    responder.resolve.Owner → Option (Usize × Usize) → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | own {at_ e : Usize} {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (stage : responder.write.Server.stage_octets MI s reply row.owner row.owner_len =
        ok (some at_, s1, reply1))
      (end_ : e.val = at_.val + row.owner_len.val) :
      Named MI s reply row .Own (some (at_, e)) s1 reply1
  | ownFull {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (stage : responder.write.Server.stage_octets MI s reply row.owner row.owner_len =
        ok (none, s1, reply1)) :
      Named MI s reply row .Own none s1 reply1
  | staged {at_ len e : Usize} (end_ : e.val = at_.val + len.val) :
      Named MI s reply row (.Staged at_ len) (some (at_, e)) s reply

/-- What a run of `add` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (part : responder.resolve.Part) (i : Usize)
    (owner : responder.resolve.Owner) :
    core.result.Result Usize responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | noOwner {row : responder.RecordRow} {s1 : responder.Server M Z R B O S X}
      {reply1 : responder.write.Reply}
      (read : responder.store.Server.record MI s i = ok row)
      (named : Named MI s reply row owner none s1 reply1) :
      Run MI s reply part i owner (.Err ()) s1 reply1
  | noData {row : responder.RecordRow} {at_ e : Usize} {s1 s2 : responder.Server M Z R B O S X}
      {reply1 reply2 : responder.write.Reply}
      (read : responder.store.Server.record MI s i = ok row)
      (named : Named MI s reply row owner (some (at_, e)) s1 reply1)
      (stage : responder.write.Server.stage_octets MI s1 reply1 row.data row.data_len =
        ok (none, s2, reply2)) :
      Run MI s reply part i owner (.Err ()) s2 reply2
  | pushed {row : responder.RecordRow} {at_ e data de : Usize}
      {s1 s2 s3 : responder.Server M Z R B O S X} {reply1 reply2 reply3 : responder.write.Reply}
      {rec : fictionet_proto_dns.dns_message.Record}
      {r : core.result.Result Unit responder.resolve.Full}
      (read : responder.store.Server.record MI s i = ok row)
      (named : Named MI s reply row owner (some (at_, e)) s1 reply1)
      (stage : responder.write.Server.stage_octets MI s1 reply1 row.data row.data_len =
        ok (some data, s2, reply2))
      (dataEnd : de.val = data.val + row.data_len.val)
      (built : Built rec at_ e row.kind row.class row.ttl data de)
      (push : responder.resolve.Server.push MI s2 reply2 part rec = ok (r, s3, reply3)) :
      Run MI s reply part i owner (withData r data) s3 reply3

variable {MI : responder.Memory M Z R B O S X}

set_option hygiene false in
/-- The record in the goal is `rec`, read field by field off `built`. -/
local macro "built_push" : tactic => `(tactic| (
    cases rec with
    | mk nm knd cls tl dt =>
    cases nm with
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
    | Ok u => simp only [branch_ok, bind_ok, withData]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, withData]))

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {part : responder.resolve.Part} {i : Usize} {owner : responder.resolve.Owner}
    {res : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply} (run : Run MI s reply part i owner res s' reply') :
    responder.resolve.Server.add MI s reply part i owner = ok (res, s', reply') := by
  unfold responder.resolve.Server.add
  cases run with
  | noOwner read named =>
    rw [read, bind_ok]
    cases named with
    | ownFull stage => simp only [stage, bind_ok, uncurry_apply_pair]
  | noData read named stage =>
    rw [read, bind_ok]
    cases named with
    | own stage1 end_ =>
      simp only [stage1, bind_ok, uncurry_apply_pair]
      rw [add_eq_of_val end_, bind_ok, stage, bind_ok]
      simp only [uncurry_apply_pair]
    | staged end_ =>
      simp only [bind_ok]
      rw [add_eq_of_val end_, bind_ok, stage, bind_ok]
      simp only [uncurry_apply_pair]
  | @pushed row at_ e data de s1 s2 s3 reply1 reply2 reply3 rec r read named stage dataEnd built push =>
    rw [read, bind_ok]
    cases named with
    | own stage1 end_ =>
      simp only [stage1, bind_ok, uncurry_apply_pair]
      rw [add_eq_of_val end_, bind_ok, stage, bind_ok]
      simp only [uncurry_apply_pair]
      rw [add_eq_of_val dataEnd, bind_ok]
      built_push
    | staged end_ =>
      simp only [bind_ok]
      rw [add_eq_of_val end_, bind_ok, stage, bind_ok]
      simp only [uncurry_apply_pair]
      rw [add_eq_of_val dataEnd, bind_ok]
      built_push

set_option hygiene false in
/-- The tail of `add` after the owner: the RDATA staged, the record pushed. -/
local macro "data_tail" : tactic => `(tactic| (
    obtain ⟨o1, s2, reply2, hbind⟩ := bind_inv3 h
    have stage := hbind.run; have h := hbind.rest
    simp only [uncurry_apply_pair] at h
    cases o1 with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .noData read named stage
    | some data =>
      simp only at h
      obtain ⟨de, hde, h⟩ := bind_inv h
      obtain ⟨r, s3, reply3, hbind⟩ := bind_inv3 h
      have push := hbind.run; have h := hbind.rest
      simp only [uncurry_apply_pair] at h
      cases r with
      | Ok u =>
        simp only [branch_ok, bind_ok] at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .pushed (r := .Ok u) read named stage (add_val hde)
          { name_start := rfl, name_end := rfl, kind := rfl, class_ := rfl, ttl := rfl,
            data_start := rfl, data_end := rfl } push
      | Err u =>
        cases u
        simp only [branch_err, bind_ok, residual_err] at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .pushed (r := .Err ()) read named stage (add_val hde)
          { name_start := rfl, name_end := rfl, kind := rfl, class_ := rfl, ttl := rfl,
            data_start := rfl, data_end := rfl } push))

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {part : responder.resolve.Part} {i : Usize} {owner : responder.resolve.Owner}
    {res : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s reply part i owner = ok (res, s', reply')) :
    Run MI s reply part i owner res s' reply' := by
  unfold responder.resolve.Server.add at h
  obtain ⟨row, read, h⟩ := bind_inv h
  cases owner with
  | Own =>
    obtain ⟨o, s1, reply1, hbind⟩ := bind_inv3 h
    have stage1 := hbind.run; have h := hbind.rest
    simp only [uncurry_apply_pair] at h
    cases o with
    | none =>
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .noOwner read (.ownFull stage1)
    | some at_ =>
      simp only at h
      obtain ⟨e, he, h⟩ := bind_inv h
      have named : Named MI s reply row .Own (some (at_, e)) s1 reply1 := .own stage1 (add_val he)
      data_tail
  | Staged at_ len =>
    simp only at h
    obtain ⟨e, he, h⟩ := bind_inv h
    have named : Named MI s reply row (.Staged at_ len) (some (at_, e)) s reply := .staged (add_val he)
    data_tail

end Add

/-- The effect lemma of `add`. -/
theorem add_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (part : responder.resolve.Part) (i : Usize)
    (owner : responder.resolve.Owner) (res : core.result.Result Usize responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.add MI s reply part i owner = ok (res, s', reply') ↔
      Add.Run MI s reply part i owner res s' reply' :=
  ⟨Add.to_run, Add.of_run⟩

end DnsEffect.Responder.Resolve
