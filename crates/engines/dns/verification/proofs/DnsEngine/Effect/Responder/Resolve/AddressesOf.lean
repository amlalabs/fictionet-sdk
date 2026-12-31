import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Push

/-! # `Server::addresses_of`, the one place proofs read it

The A records (and with `six`, the AAAA records) held for the name at `t` in
the stage, in class `cls`, when their zone may use them (`usable`): each zone
row in order that is one of them, whose RRset is neither in the answer nor in
the additional section as it was before (`rrset_among`), is `add`ed to the glue
(`glue`) or to the other additional records; `Full` stops the walk.

`Walk` is the walk over the zone rows; `At` is what one row is. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Whether zone row `row` is an A record, or with `six` an AAAA record, of
class `cls`. -/
def wantedB (row : responder.RecordRow) (six : Bool) (cls : Std.U16) : Bool :=
  ((row.kind = responder.store.A) || (six && (row.kind = responder.store.AAAA))) && (row.class = cls)

/-- The section `addresses_of` adds to. -/
def partOf (glue : Bool) : responder.resolve.Part := if glue then .Glue else .Extra

variable {M Z R B O S X : Type}

namespace AddressesOf

/-- Zone row `i` is `row`, and whether it is an address record for the name
at `t`. -/
inductive At (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (t : Usize)
    (six : Bool) (cls : Std.U16) (i : Usize) : responder.RecordRow → Bool → Prop
  | unwanted {row : responder.RecordRow} (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row) (notWanted : wantedB row six cls = false) :
      At MI s t six cls i row false
  | other {row : responder.RecordRow} {o st : Slice U8} (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row) (wanted : wantedB row six cls = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (owner : zones.same_name o row.owner st t = ok false) :
      At MI s t six cls i row false
  | wanted {row : responder.RecordRow} {o st : Slice U8} (lt : i.val < s.records_len.val)
      (read : responder.store.Server.record MI s i = ok row) (wanted : wantedB row six cls = true)
      (octets : responder.store.Server.octets MI s = ok o)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (owner : zones.same_name o row.owner st t = ok true) :
      At MI s t six cls i row true

/-- The walk over the zone rows from `i`; the additional section before it is the rows of the reply from `first` up to `stop`. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (t : Usize) (six : Bool) (cls : Std.U16)
    (part : responder.resolve.Part) (first stop : Usize) :
    responder.Server M Z R B O S X → responder.write.Reply → Usize →
      core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | done {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {i : Usize}
      (past : s.records_len.val ≤ i.val) : Walk MI t six cls part first stop s reply i (.Ok ()) s reply
  | pass {s s' : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
      {i i1 : Usize} {row : responder.RecordRow} {res : core.result.Result Unit responder.resolve.Full}
      (at_ : At MI s t six cls i row false) (step : i1.val = i.val + 1)
      (rest : Walk MI t six cls part first stop s reply i1 res s' reply') :
      Walk MI t six cls part first stop s reply i res s' reply'
  | present {s s' : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
      {i i1 : Usize} {row : responder.RecordRow} {b1 b2 : Bool}
      {res : core.result.Result Unit responder.resolve.Full}
      (at_ : At MI s t six cls i row true)
      (answered : responder.resolve.Server.rrset_among MI s 0#usize reply.answers row = ok b1)
      (held : responder.resolve.Server.rrset_among MI s first stop row = ok b2)
      (inReply : b1 = true ∨ b2 = true) (step : i1.val = i.val + 1)
      (rest : Walk MI t six cls part first stop s reply i1 res s' reply') :
      Walk MI t six cls part first stop s reply i res s' reply'
  | added {s s1 s' : responder.Server M Z R B O S X} {reply reply1 reply' : responder.write.Reply}
      {i i1 d : Usize} {row : responder.RecordRow}
      {res : core.result.Result Unit responder.resolve.Full}
      (at_ : At MI s t six cls i row true)
      (answered : responder.resolve.Server.rrset_among MI s 0#usize reply.answers row = ok false)
      (held : responder.resolve.Server.rrset_among MI s first stop row = ok false)
      (add : responder.resolve.Server.add MI s reply part i .Own = ok (.Ok d, s1, reply1))
      (step : i1.val = i.val + 1) (rest : Walk MI t six cls part first stop s1 reply1 i1 res s' reply') :
      Walk MI t six cls part first stop s reply i res s' reply'
  | full {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {i : Usize} {row : responder.RecordRow}
      (at_ : At MI s t six cls i row true)
      (answered : responder.resolve.Server.rrset_among MI s 0#usize reply.answers row = ok false)
      (held : responder.resolve.Server.rrset_among MI s first stop row = ok false)
      (add : responder.resolve.Server.add MI s reply part i .Own = ok (.Err (), s1, reply1)) :
      Walk MI t six cls part first stop s reply i (.Err ()) s1 reply1

variable {MI : responder.Memory M Z R B O S X}

/-- The zone row `At` reads is in use. -/
theorem At.lt {s : responder.Server M Z R B O S X} {t : Usize} {six : Bool} {cls : Std.U16} {i : Usize}
    {row : responder.RecordRow} {b : Bool} (h : At MI s t six cls i row b) : i.val < s.records_len.val := by
  cases h <;> assumption

/-- The zone row `At` reads. -/
theorem At.read {s : responder.Server M Z R B O S X} {t : Usize} {six : Bool} {cls : Std.U16} {i : Usize}
    {row : responder.RecordRow} {b : Bool} (h : At MI s t six cls i row b) :
    responder.store.Server.record MI s i = ok row := by
  cases h <;> assumption

/-- A row `At` reads as owned by the name is one `wantedB` takes. -/
theorem At.isWanted {s : responder.Server M Z R B O S X} {t : Usize} {six : Bool} {cls : Std.U16} {i : Usize}
    {row : responder.RecordRow} (h : At MI s t six cls i row true) : wantedB row six cls = true := by
  cases h; assumption

/-- The stage a row `At` reads as owned by the name is compared in. -/
theorem At.view {s : responder.Server M Z R B O S X} {t : Usize} {six : Bool} {cls : Std.U16} {i : Usize}
    {row : responder.RecordRow} (h : At MI s t six cls i row true) :
    ∃ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st := by
  cases h; exact ⟨_, ‹_›⟩

/-- A row `At` takes is owned by the name at `t`. -/
theorem At.owner {s : responder.Server M Z R B O S X} {t : Usize} {six : Bool} {cls : Std.U16} {i : Usize}
    {row : responder.RecordRow} (h : At MI s t six cls i row true) {o st : Slice U8}
    (ho : responder.store.Server.octets MI s = ok o)
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    zones.same_name o row.owner st t = ok true := by
  cases h; simp_all

private theorem wanted_eq (row : responder.RecordRow) (six : Bool) (cls : Std.U16) :
    (((row.kind = responder.store.A) || (six && (row.kind = responder.store.AAAA))) &&
      (row.class = cls)) = wantedB row six cls := rfl

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {t : Usize}
    {six : Bool} {cls : Std.U16} {part : responder.resolve.Part} {first stop i : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply} (walk : Walk MI t six cls part first stop s reply i res s' reply') :
    responder.resolve.Server.addresses_of_loop MI s reply t six cls part first stop i = ok (res, s', reply') := by
  induction walk with
  | @done s reply i past =>
    unfold responder.resolve.Server.addresses_of_loop
    have : ¬ i < s.records_len := by scalar_tac
    simp only [this, ↓reduceIte]
  | @pass s s' reply reply' i i1 row res at_ step rest ih =>
    unfold responder.resolve.Server.addresses_of_loop
    cases at_ with
    | unwanted lt read notWanted =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, bind_ok]
      rw [wanted_eq, notWanted]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
    | other lt read wanted octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, bind_ok]
      rw [wanted_eq, wanted]
      simp only [↓reduceIte, octets, view, owner, bind_ok, Bool.false_eq_true]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @present s s' reply reply' i i1 row b1 b2 res at_ answered held inReply step rest ih =>
    unfold responder.resolve.Server.addresses_of_loop
    cases at_ with
    | wanted lt read wanted octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, bind_ok]
      rw [wanted_eq, wanted]
      simp only [↓reduceIte, octets, view, owner, bind_ok, answered, held]
      have hc : (decide (¬ b1 = true) && decide (¬ b2 = true)) = false := by
        rcases inReply with h | h <;> simp [h]
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @added s s1 s' reply reply1 reply' i i1 d row res at_ answered held add step rest ih =>
    unfold responder.resolve.Server.addresses_of_loop
    cases at_ with
    | wanted lt read wanted octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, bind_ok]
      rw [wanted_eq, wanted]
      simp only [↓reduceIte, octets, view, owner, bind_ok, answered, held, Bool.not_false,
        decide_true, Bool.and_self, add, uncurry_apply_pair, branch_ok,
        Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @full s s1 reply reply1 i row at_ answered held add =>
    unfold responder.resolve.Server.addresses_of_loop
    cases at_ with
    | wanted lt read wanted octets view owner =>
      have : i < s.records_len := by scalar_tac
      simp only [this, ↓reduceIte, read, bind_ok]
      rw [wanted_eq, wanted]
      simp only [↓reduceIte, octets, view, owner, bind_ok, answered, held, Bool.not_false,
        decide_true, Bool.and_self, add, uncurry_apply_pair, branch_err, residual_err,
        Bool.false_eq_true, not_false_eq_true, ↓reduceIte]

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {t : Usize}
    {six : Bool} {cls : Std.U16} {part : responder.resolve.Part} {first stop i : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply}
    (h : responder.resolve.Server.addresses_of_loop MI s reply t six cls part first stop i = ok (res, s', reply')) :
    Walk MI t six cls part first stop s reply i res s' reply' := by
  unfold responder.resolve.Server.addresses_of_loop at h
  split at h
  · rename_i lt
    have lt' : i.val < s.records_len.val := by scalar_tac
    obtain ⟨row, read, h⟩ := bind_inv h
    rw [wanted_eq] at h
    cases hw : wantedB row six cls
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i1, hi1, h⟩ := bind_inv h
      have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
      exact .pass (.unwanted lt' read hw) step (to_walk h)
    · simp only [hw, ↓reduceIte] at h
      obtain ⟨o, octets, h⟩ := bind_inv h
      obtain ⟨st, view, h⟩ := bind_inv h
      obtain ⟨bo, owner, h⟩ := bind_inv h
      cases bo
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨i1, hi1, h⟩ := bind_inv h
        have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
        exact .pass (.other lt' read hw octets view owner) step (to_walk h)
      · simp only [↓reduceIte] at h
        have at_ : At MI s t six cls i row true := .wanted lt' read hw octets view owner
        obtain ⟨b1, answered, h⟩ := bind_inv h
        obtain ⟨b2, held, h⟩ := bind_inv h
        by_cases inReply : b1 = true ∨ b2 = true
        · have hc : (decide (¬ b1 = true) && decide (¬ b2 = true)) = false := by
            rcases inReply with h' | h' <;> simp [h']
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨i1, hi1, h⟩ := bind_inv h
          have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
          exact .present at_ answered held inReply step (to_walk h)
        · have e1 : b1 = false := by cases b1 <;> simp_all
          have e2 : b2 = false := by cases b2 <;> simp_all
          subst e1 e2
          simp only [Bool.not_false, decide_true, Bool.and_self, ↓reduceIte, Bool.false_eq_true,
            not_false_eq_true] at h
          obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
          have add := hbind.run; have h := hbind.rest
          simp only [uncurry_apply_pair] at h
          cases ra with
          | Ok d =>
            simp only [branch_ok, bind_ok] at h
            obtain ⟨i1, hi1, h⟩ := bind_inv h
            have step : i1.val = i.val + 1 := by have := add_val hi1; simpa using this
            exact .added at_ answered held add step (to_walk h)
          | Err u =>
            cases u
            simp only [branch_err, bind_ok, residual_err] at h
            obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
            exact .full at_ answered held add
  · rename_i ge
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .done (by scalar_tac)
termination_by Usize.max + 1 - i.val
decreasing_by all_goals (have := add_val hi1; have := i1.hBounds; simp at this; scalar_tac)

theorem part_ok (glue : Bool) :
    (if glue then ok responder.resolve.Part.Glue else ok responder.resolve.Part.Extra :
      Result responder.resolve.Part) = ok (partOf glue) := by
  unfold partOf; split <;> rfl

end AddressesOf

/-- The additional records of `reply`, after OPT's row, are its rows from `first` up to `stop`. -/
structure Additionals (reply : responder.write.Reply) (first stop : Usize) : Prop where
  start : first.val = reply.answers.val + reply.authorities.val + optRow reply
  length : stop.val = first.val + reply.glue.val + reply.extra.val

/-- What `addresses_of` does: the walk over the zone rows from the first, adding
to `part`, when the zone of the name may use its addresses, and nothing when not. -/
inductive AddressesOf (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (t : Usize) (six : Bool) (cls : Std.U16) (part : responder.resolve.Part) :
    core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X → responder.write.Reply → Prop
  | unusable (usable : responder.resolve.Server.usable MI s t cls = ok false) :
      AddressesOf MI s reply t six cls part (.Ok ()) s reply
  | walk {first stop : Usize} {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
      {reply' : responder.write.Reply} (usable : responder.resolve.Server.usable MI s t cls = ok true)
      (before : Additionals reply first stop)
      (walk : AddressesOf.Walk MI t six cls part first stop s reply 0#usize res s' reply') :
      AddressesOf MI s reply t six cls part res s' reply'

variable (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (reply : responder.write.Reply) (t : Usize)
  (six : Bool) (cls : Std.U16) (glue : Bool) (res : core.result.Result Unit responder.resolve.Full)
  (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply)

/-- The effect lemma of `addresses_of`. -/
theorem addresses_of_effect :
    responder.resolve.Server.addresses_of MI s reply t six cls glue = ok (res, s', reply') ↔
      AddressesOf MI s reply t six cls (partOf glue) res s' reply' := by
  unfold responder.resolve.Server.addresses_of
  simp only [AddressesOf.part_ok, opt_eq, bind_ok]
  have opt := opt_val reply
  constructor
  · intro h
    obtain ⟨b, usable, h⟩ := bind_inv h
    cases b with
    | false => obtain ⟨rfl, rfl, rfl⟩ := triple_inj h; exact .unusable usable
    | true =>
      obtain ⟨_, answered, h⟩ := bind_inv h
      obtain ⟨_, first, h⟩ := bind_inv h
      obtain ⟨_, glued, h⟩ := bind_inv h
      obtain ⟨_, stop, h⟩ := bind_inv h
      have := add_val answered; have := add_val first; have := add_val glued; have := add_val stop
      exact .walk usable { start := by omega, length := by omega } (AddressesOf.to_walk h)
  · rintro (usable | ⟨usable, before, walk⟩)
    · simp [usable]
    · rename_i first stop
      have := before.start; have := before.length; have := stop.hBounds
      obtain ⟨_, answered, _⟩ := add_fits reply.answers reply.authorities (by scalar_tac)
      obtain ⟨_, glued, _⟩ := add_fits first reply.glue (by scalar_tac)
      simp only [usable, bind_ok, ↓reduceIte, answered, glued]
      rw [add_eq_of_val (z := first) (by omega), bind_ok, glued, bind_ok, add_eq_of_val (z := stop) (by omega), bind_ok]
      exact AddressesOf.of_walk walk

/-- Whatever `usable` says, `addresses_of` is a walk over zone rows: over none of them when it says no. -/
theorem addresses_of_walk (h : responder.resolve.Server.addresses_of MI s reply t six cls glue = ok (res, s', reply')) :
    ∃ i first stop, AddressesOf.Walk MI t six cls (partOf glue) first stop s reply i res s' reply' := by
  cases (addresses_of_effect ..).mp h with
  | unusable => exact ⟨_, 0#usize, 0#usize, .done le_rfl⟩
  | walk _ _ walk => exact ⟨_, _, _, walk⟩

end DnsEffect.Responder.Resolve
