import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::referral`, the one place proofs read it

A referral to the zone cut owned by NS record `cut` of zone `z` (RFC 1034
4.3.2 step 3b): NOERROR, every NS record of `z` with the cut's owner added
to the authority section in zone-row order, then the addresses of their
targets, glue first (`addresses` with `Pick::Glue`, then `Pick::NotGlue`).

`Walk` is the walk over the zone rows and its tail; `Cut` is what one row
is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Whether zone row `row` is an NS record of zone `z`. -/
def nsOfZone (row : responder.RecordRow) (z : Usize) : Bool :=
  (row.zone = z) && (row.kind = responder.store.NS)

variable {M Z R B O S X : Type}

namespace Referral

/-- Zone row `i` is `row`, and whether it is an NS record of zone `z` owned
by the name at `owner` in the zone octets. -/
inductive Cut (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z owner : Usize)
    (i : Usize) : responder.RecordRow → Bool → Prop
  | other {row : responder.RecordRow} (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row) (notNs : nsOfZone row z = false) :
      Cut MI s z owner i row false
  | ns {row : responder.RecordRow} {o : Slice U8} {b : Bool} (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row) (isNs : nsOfZone row z = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (owned : zones.same_name o row.owner o owner = ok b) :
      Cut MI s z owner i row b

/-- The walk over the zone rows from `i`, then the addresses. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (z owner : Usize) :
    responder.Server M Z R B O S X → responder.write.Reply → Usize →
      core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | pass {s s' : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
      {i i1 : Usize} {row : responder.RecordRow} {res : core.result.Result Unit responder.resolve.Full}
      (cut : Cut MI s z owner i row false) (step : i1.val = i.val + 1)
      (rest : Walk MI z owner s reply i1 res s' reply') :
      Walk MI z owner s reply i res s' reply'
  | added {s s1 s' : responder.Server M Z R B O S X} {reply reply1 reply' : responder.write.Reply}
      {i i1 d : Usize} {row : responder.RecordRow}
      {res : core.result.Result Unit responder.resolve.Full}
      (cut : Cut MI s z owner i row true)
      (add : responder.resolve.Server.add MI s reply .Authority i .Own = ok (.Ok d, s1, reply1))
      (step : i1.val = i.val + 1) (rest : Walk MI z owner s1 reply1 i1 res s' reply') :
      Walk MI z owner s reply i res s' reply'
  | full {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {i : Usize} {row : responder.RecordRow}
      (cut : Cut MI s z owner i row true)
      (add : responder.resolve.Server.add MI s reply .Authority i .Own = ok (.Err (), s1, reply1)) :
      Walk MI z owner s reply i (.Err ()) s1 reply1
  | glueFull {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {i stop : Usize} (past : s.records_len.val ≤ i.val)
      (stop_ : stop.val = reply.answers.val + reply.authorities.val)
      (glue : responder.resolve.Server.addresses MI s reply reply.answers stop .Glue =
        ok (.Err (), s1, reply1)) :
      Walk MI z owner s reply i (.Err ()) s1 reply1
  | tail {s s1 s' : responder.Server M Z R B O S X} {reply reply1 reply' : responder.write.Reply}
      {i stop : Usize} {res : core.result.Result Unit responder.resolve.Full}
      (past : s.records_len.val ≤ i.val)
      (stop_ : stop.val = reply.answers.val + reply.authorities.val)
      (glue : responder.resolve.Server.addresses MI s reply reply.answers stop .Glue =
        ok (.Ok (), s1, reply1))
      (others : responder.resolve.Server.addresses MI s1 reply1 reply.answers stop .NotGlue =
        ok (res, s', reply')) :
      Walk MI z owner s reply i res s' reply'

/-- What a run of `referral` answered: the cut's NS record read, then the
walk from the first zone row with the reply's RCODE NOERROR. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z cut : Usize) :
    core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | mk {rr : responder.RecordRow} {res : core.result.Result Unit responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
      (read : responder.store.Server.record MI s cut = ok rr)
      (walk : Walk MI z rr.owner s { reply with rcode := responder.write.NOERROR } 0#usize res s'
        reply') :
      Run MI s reply z cut res s' reply'

variable {MI : responder.Memory M Z R B O S X}

/-- The zone row `Cut` reads is in use. -/
theorem Cut.lt {s : responder.Server M Z R B O S X} {z owner i : Usize} {row : responder.RecordRow} {b : Bool}
    (h : Cut MI s z owner i row b) : i.val < s.records_len.val := by
  cases h <;> assumption

/-- The zone row `Cut` reads. -/
theorem Cut.read {s : responder.Server M Z R B O S X} {z owner i : Usize} {row : responder.RecordRow} {b : Bool}
    (h : Cut MI s z owner i row b) : responder.store.Server.record MI s i = ok row := by
  cases h <;> assumption

/-- A row `Cut` reads as owned by the cut's owner is an NS record of `z`. -/
theorem Cut.isNs {s : responder.Server M Z R B O S X} {z owner i : Usize} {row : responder.RecordRow}
    (h : Cut MI s z owner i row true) : nsOfZone row z = true := by
  cases h; assumption

/-- For an NS record of `z`, `Cut` holds whether its owner is the name at
`owner`. -/
theorem Cut.owner {s : responder.Server M Z R B O S X} {z owner i : Usize} {row : responder.RecordRow} {b : Bool}
    (h : Cut MI s z owner i row b) (hns : nsOfZone row z = true) {o : Slice U8}
    (ho : responder.store.Server.octets MI s = ok o) : zones.same_name o row.owner o owner = ok b := by
  cases h <;> simp_all

private theorem ns_eq (row : responder.RecordRow) (z : Usize) :
    ((row.zone = z) && (row.kind = responder.store.NS)) = nsOfZone row z := rfl

set_option hygiene false in
/-- One zone row's test in the translation, read off a `Cut` of `ns`. -/
local macro "ns_mpr" : tactic => `(tactic| (
    have : i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte, read, bind_ok]
    rw [ns_eq, isNs]
    simp only [↓reduceIte, octets, owned, bind_ok]))

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z owner i : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply} (walk : Walk MI z owner s reply i res s' reply') :
    responder.resolve.Server.referral_loop MI s reply z owner i = ok (res, s', reply') := by
  induction walk with
  | @pass s s' reply reply' i i1 row res cut step rest ih =>
    unfold responder.resolve.Server.referral_loop
    cases cut with
    | other lt read notNs =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, bind_ok]
      rw [ns_eq, notNs]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
    | ns lt read isNs octets owned =>
      ns_mpr
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @added s s1 s' reply reply1 reply' i i1 d row res cut add step rest ih =>
    unfold responder.resolve.Server.referral_loop
    cases cut with
    | ns lt read isNs octets owned =>
      ns_mpr
      simp only [↓reduceIte, add, bind_ok, uncurry_apply_pair, branch_ok]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @full s s1 reply reply1 i row cut add =>
    unfold responder.resolve.Server.referral_loop
    cases cut with
    | ns lt read isNs octets owned =>
      ns_mpr
      simp only [↓reduceIte, add, bind_ok, uncurry_apply_pair, branch_err, residual_err]
  | @glueFull s s1 reply reply1 i stop past stop_ glue =>
    unfold responder.resolve.Server.referral_loop
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [add_eq_of_val stop_, bind_ok, glue, bind_ok]
    simp only [uncurry_apply_pair, branch_err, bind_ok, residual_err]
  | @tail s s1 s' reply reply1 reply' i stop res past stop_ glue others =>
    unfold responder.resolve.Server.referral_loop
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte]
    rw [add_eq_of_val stop_, bind_ok, glue, bind_ok]
    simp only [uncurry_apply_pair, branch_ok, bind_ok, others]

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z owner i : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply}
    (h : responder.resolve.Server.referral_loop MI s reply z owner i = ok (res, s', reply')) :
    Walk MI z owner s reply i res s' reply' := by
  unfold responder.resolve.Server.referral_loop at h
  split at h
  · rename_i lt
    have lt' : i.val < s.records_len.val := by scalar_tac
    obtain ⟨row, read, h⟩ := bind_inv h
    rw [ns_eq] at h
    cases hns : nsOfZone row z
    · simp only [hns, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_inv h
      have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
      exact .pass (.other lt' read hns) step (to_walk h)
    · simp only [hns, ↓reduceIte] at h
      obtain ⟨o, octets, h⟩ := bind_inv h
      obtain ⟨bo, owned, h⟩ := bind_inv h
      cases bo
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_inv h
        have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
        exact .pass (.ns lt' read hns octets owned) step (to_walk h)
      · simp only [↓reduceIte] at h
        have cut : Cut MI s z owner i row true := .ns lt' read hns octets owned
        obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
        have add := hbind.run; have h := hbind.rest
        simp only [uncurry_apply_pair] at h
        cases ra with
        | Ok d =>
          simp only [branch_ok, bind_ok] at h
          obtain ⟨i1, hi1, h⟩ := bind_inv h
          have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
          exact .added cut add step (to_walk h)
        | Err u =>
          cases u
          simp only [branch_err, bind_ok, residual_err] at h
          obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
          exact .full cut add
  · rename_i ge
    have past : s.records_len.val ≤ i.val := by scalar_tac
    obtain ⟨stop, hstop, h⟩ := bind_inv h
    have stop_ := add_val hstop
    obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
    have glue := hbind.run; have h := hbind.rest
    simp only [uncurry_apply_pair] at h
    cases ra with
    | Ok u =>
      cases u
      simp only [branch_ok, bind_ok] at h
      exact .tail past stop_ glue h
    | Err u =>
      cases u
      simp only [branch_err, bind_ok, residual_err] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .glueFull past stop_ glue
termination_by Usize.max + 1 - i.val
decreasing_by all_goals (have := add_val hi1; have := i1.hBounds; simp at this; scalar_tac)

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z cut : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply} (run : Run MI s reply z cut res s' reply') :
    responder.resolve.Server.referral MI s reply z cut = ok (res, s', reply') := by
  cases run with
  | mk read walk =>
    unfold responder.resolve.Server.referral
    rw [read, bind_ok]
    exact of_walk walk

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z cut : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply}
    (h : responder.resolve.Server.referral MI s reply z cut = ok (res, s', reply')) :
    Run MI s reply z cut res s' reply' := by
  unfold responder.resolve.Server.referral at h
  obtain ⟨rr, read, h⟩ := bind_inv h
  exact .mk read (to_walk h)

end Referral

/-- The effect lemma of `referral`. -/
theorem referral_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z cut : Usize)
    (res : core.result.Result Unit responder.resolve.Full) (s' : responder.Server M Z R B O S X)
    (reply' : responder.write.Reply) :
    responder.resolve.Server.referral MI s reply z cut = ok (res, s', reply') ↔
      Referral.Run MI s reply z cut res s' reply' :=
  ⟨Referral.to_run, Referral.of_run⟩

end DnsEffect.Responder.Resolve
