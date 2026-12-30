import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::addresses`, the one place proofs read it

For each record in rows `from` to `to` with a target (`target`), the
addresses held for the target (`addresses_of`), in the record's class: for
an NS record whose target is at or below its owner (`zones::below`), as glue
(RFC 9471 3.1); for the others, as other addresses. `pick` says which of the
two kinds of target this pass takes (`takenB`); `Full` stops the walk. A row
whose target an earlier row of the pass had (`looked_up`) adds nothing.

`Walk` is the walk over the rows; `At` is what one row points at. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Whether a pass of `pick` takes a target of a record of TYPE `kind`,
`inside` saying whether the target is at or below the record's owner. -/
def takenB (pick : responder.resolve.Pick) (kind : Std.U16) (inside : Bool) : Bool :=
  match pick with
  | .Glue => (kind = responder.store.NS) && inside
  | .NotGlue => ¬ ((kind = responder.store.NS) && inside)
  | .All => true

/-- Whether a pass of `pick` adds glue. -/
def glueOf : responder.resolve.Pick → Bool
  | .Glue => true
  | .NotGlue => false
  | .All => false

variable {M Z R B O S X : Type}

namespace Addresses

/-- Row `n` of the sections is `r`, and what it points at: no target, or the
target `t`, whether AAAA is wanted too (`six`), and, for an NS record, whether
`t` is at or below `r`'s owner (`inside`). -/
inductive At (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (stop n : Usize) :
    fictionet_proto_dns.dns_message.Record → Option (Usize × Bool × Bool) → Prop
  | none {r : fictionet_proto_dns.dns_message.Record} {st : Slice U8} (lt : n.val < stop.val)
      (read : responder.write.Server.row MI s n = ok r)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (target : responder.resolve.target r.kind r.class st r.data.start = ok none) :
      At MI s stop n r none
  | some {r : fictionet_proto_dns.dns_message.Record} {st : Slice U8} {t : Usize} {six inside : Bool}
      (lt : n.val < stop.val) (read : responder.write.Server.row MI s n = ok r)
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (target : responder.resolve.target r.kind r.class st r.data.start = ok (some (t, six)))
      (below : r.kind = responder.store.NS → zones.below st t st r.name.wire.start = ok inside) :
      At MI s stop n r (some (t, six, inside))

/-- The walk over rows `n` up to `stop`, of a pass that began at row `start`. -/
inductive Walk (MI : responder.Memory M Z R B O S X) (start stop : Usize) (pick : responder.resolve.Pick) :
    responder.Server M Z R B O S X → responder.write.Reply → Usize →
      core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | done {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {n : Usize}
      (past : stop.val ≤ n.val) : Walk MI start stop pick s reply n (.Ok ()) s reply
  | noTarget {s s' : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
      {n n1 : Usize} {r : fictionet_proto_dns.dns_message.Record}
      {res : core.result.Result Unit responder.resolve.Full}
      (at_ : At MI s stop n r none) (step : n1.val = n.val + 1)
      (rest : Walk MI start stop pick s reply n1 res s' reply') :
      Walk MI start stop pick s reply n res s' reply'
  | notTaken {s s' : responder.Server M Z R B O S X} {reply reply' : responder.write.Reply}
      {n n1 t : Usize} {six inside : Bool} {r : fictionet_proto_dns.dns_message.Record}
      {res : core.result.Result Unit responder.resolve.Full}
      (at_ : At MI s stop n r (some (t, six, inside)))
      (notTaken : takenB pick r.kind inside = true → responder.resolve.Server.looked_up MI s start n pick r t = ok true)
      (step : n1.val = n.val + 1) (rest : Walk MI start stop pick s reply n1 res s' reply') :
      Walk MI start stop pick s reply n res s' reply'
  | taken {s s1 s' : responder.Server M Z R B O S X} {reply reply1 reply' : responder.write.Reply}
      {n n1 t : Usize} {six inside : Bool} {r : fictionet_proto_dns.dns_message.Record}
      {res : core.result.Result Unit responder.resolve.Full}
      (at_ : At MI s stop n r (some (t, six, inside))) (taken : takenB pick r.kind inside = true)
      (fresh : responder.resolve.Server.looked_up MI s start n pick r t = ok false)
      (addrs : responder.resolve.Server.addresses_of MI s reply t six r.class (glueOf pick) =
        ok (.Ok (), s1, reply1))
      (step : n1.val = n.val + 1) (rest : Walk MI start stop pick s1 reply1 n1 res s' reply') :
      Walk MI start stop pick s reply n res s' reply'
  | full {s s1 : responder.Server M Z R B O S X} {reply reply1 : responder.write.Reply}
      {n t : Usize} {six inside : Bool} {r : fictionet_proto_dns.dns_message.Record}
      (at_ : At MI s stop n r (some (t, six, inside))) (taken : takenB pick r.kind inside = true)
      (fresh : responder.resolve.Server.looked_up MI s start n pick r t = ok false)
      (addrs : responder.resolve.Server.addresses_of MI s reply t six r.class (glueOf pick) =
        ok (.Err (), s1, reply1)) :
      Walk MI start stop pick s reply n (.Err ()) s1 reply1

variable {MI : responder.Memory M Z R B O S X}

/-- The row `At` reads is before `stop`. -/
theorem At.lt {s : responder.Server M Z R B O S X} {stop n : Usize}
    {r : fictionet_proto_dns.dns_message.Record} {x : Option (Usize × Bool × Bool)}
    (h : At MI s stop n r x) : n.val < stop.val := by
  cases h <;> assumption

/-- The row `At` reads. -/
theorem At.read {s : responder.Server M Z R B O S X} {stop n : Usize}
    {r : fictionet_proto_dns.dns_message.Record} {x : Option (Usize × Bool × Bool)}
    (h : At MI s stop n r x) : responder.write.Server.row MI s n = ok r := by
  cases h <;> assumption

/-- What `target` answered for the row `At` reads. -/
theorem At.target {s : responder.Server M Z R B O S X} {stop n : Usize}
    {r : fictionet_proto_dns.dns_message.Record} {x : Option (Usize × Bool × Bool)}
    (h : At MI s stop n r x) {st : Slice U8}
    (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    responder.resolve.target r.kind r.class st r.data.start = ok (x.map fun p => (p.1, p.2.1)) := by
  cases h <;> simp_all

/-- Whether the target `At` found is at or below the owner of the row, an NS record. -/
theorem At.below {s : responder.Server M Z R B O S X} {stop n t : Usize} {six inside : Bool}
    {r : fictionet_proto_dns.dns_message.Record} (h : At MI s stop n r (Option.some (t, six, inside)))
    {st : Slice U8} (hst : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (ns : r.kind = responder.store.NS) : zones.below st t st r.name.wire.start = ok inside := by
  cases h; simp_all

/-- The target `wanted` answers for a record of TYPE `kind` that points at `x`: none if a pass of `pick` does not take it. -/
def wantedOf (pick : responder.resolve.Pick) (kind : U16) (x : Option (Usize × Bool × Bool)) : Option (Usize × Bool) :=
  (x.filter fun p => takenB pick kind p.2.2).map fun p => (p.1, p.2.1)

/-- What `wanted` answers for the row `At` reads. -/
theorem At.wanted {s : responder.Server M Z R B O S X} {stop n : Usize} {r : fictionet_proto_dns.dns_message.Record}
    {x : Option (Usize × Bool × Bool)} (h : At MI s stop n r x) (pick : responder.resolve.Pick) :
    responder.resolve.Server.wanted MI s r pick = ok (wantedOf pick r.kind x) := by
  unfold responder.resolve.Server.wanted
  cases h with
  | none lt read view target => simp only [view, target, bind_ok]; rfl
  | @some st t six inside lt read view target below =>
    simp only [view, target, bind_ok, uncurry_apply_pair]
    by_cases ns : r.kind = responder.store.NS
    · simp only [ns, ↓reduceIte, below ns, bind_ok]
      cases pick <;> cases inside <;> simp [wantedOf, takenB]
    · cases pick <;> simp [ns, wantedOf, takenB]

/-- A row for which `wanted` answers points at something. -/
theorem At.of_wanted {s : responder.Server M Z R B O S X} {stop n : Usize} {r : fictionet_proto_dns.dns_message.Record}
    {pick : responder.resolve.Pick} {found : Option (Usize × Bool)} (lt : n.val < stop.val)
    (read : responder.write.Server.row MI s n = ok r) (run : responder.resolve.Server.wanted MI s r pick = ok found) :
    ∃ x, At MI s stop n r x ∧ wantedOf pick r.kind x = found := by
  suffices ∃ x, At MI s stop n r x from this.imp fun _ at_ => ⟨at_, DnsEffect.Lib.ok_inj ((at_.wanted pick).symm.trans run)⟩
  unfold responder.resolve.Server.wanted at run
  obtain ⟨st, view, run⟩ := bind_inv run
  obtain ⟨p, target, run⟩ := bind_inv run
  cases p with
  | none => exact ⟨_, .none lt read view target⟩
  | some p =>
    by_cases ns : r.kind = responder.store.NS
    · simp only [ns, ↓reduceIte] at run
      obtain ⟨inside, below, -⟩ := bind_inv run
      exact ⟨_, .some lt read view target fun _ => below⟩
    · exact ⟨_, .some (inside := false) lt read view target fun h => absurd h ns⟩

theorem of_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {start stop : Usize} {pick : responder.resolve.Pick} {n : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply} (walk : Walk MI start stop pick s reply n res s' reply') :
    responder.resolve.Server.addresses_loop MI s reply start stop pick n = ok (res, s', reply') := by
  induction walk with
  | @done s reply n past =>
    unfold responder.resolve.Server.addresses_loop
    simp only [show ¬ n < stop by scalar_tac, ↓reduceIte]
  | @noTarget s s' reply reply' n n1 r res at_ step rest ih =>
    unfold responder.resolve.Server.addresses_loop
    simp only [show n < stop by have := at_.lt; scalar_tac, ↓reduceIte, at_.read, at_.wanted pick, bind_ok, wantedOf, Option.filter, Option.map]
    rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @notTaken s s' reply reply' n n1 t six inside r res at_ notTaken step rest ih =>
    unfold responder.resolve.Server.addresses_loop
    simp only [show n < stop by have := at_.lt; scalar_tac, ↓reduceIte, at_.read, at_.wanted pick, bind_ok, wantedOf, Option.filter]
    by_cases taken : takenB pick r.kind inside = true
    swap
    · simp only [taken, Bool.false_eq_true, ↓reduceIte, Option.map]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
    · simp only [taken, ↓reduceIte, Option.map, uncurry_apply_pair, notTaken taken, bind_ok]
      rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih
  | @taken s s1 s' reply reply1 reply' n n1 t six inside r res at_ taken fresh addrs step rest ih =>
    unfold responder.resolve.Server.addresses_loop
    simp only [show n < stop by have := at_.lt; scalar_tac, ↓reduceIte, at_.read, at_.wanted pick, bind_ok, wantedOf, Option.filter,
      taken, Option.map, uncurry_apply_pair, fresh, Bool.false_eq_true]
    cases pick <;> simp only [glueOf] at addrs <;>
      simp only [bind_ok, addrs, uncurry_apply_pair, branch_ok] <;>
      (rw [add_eq_of_val (by simp; omega), bind_ok]; exact ih)
  | @full s s1 reply reply1 n t six inside r at_ taken fresh addrs =>
    unfold responder.resolve.Server.addresses_loop
    simp only [show n < stop by have := at_.lt; scalar_tac, ↓reduceIte, at_.read, at_.wanted pick, bind_ok, wantedOf, Option.filter,
      taken, Option.map, uncurry_apply_pair, fresh, Bool.false_eq_true]
    cases pick <;> simp only [glueOf] at addrs <;>
      simp only [bind_ok, addrs, uncurry_apply_pair, branch_err, residual_err]

theorem to_walk {s : responder.Server M Z R B O S X} {reply : responder.write.Reply}
    {start stop : Usize} {pick : responder.resolve.Pick} {n : Usize}
    {res : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {reply' : responder.write.Reply}
    (h : responder.resolve.Server.addresses_loop MI s reply start stop pick n = ok (res, s', reply')) :
    Walk MI start stop pick s reply n res s' reply' := by
  unfold responder.resolve.Server.addresses_loop at h
  split at h
  · rename_i lt
    obtain ⟨r, read, h⟩ := bind_inv h
    obtain ⟨_, run, h⟩ := bind_inv h
    obtain ⟨x, at_, rfl⟩ := At.of_wanted (stop := stop) (by scalar_tac) read run
    rcases x with _ | ⟨t, six, inside⟩
    · obtain ⟨n1, hn1, h⟩ := bind_inv h
      exact .noTarget at_ (by simpa using add_val hn1) (to_walk h)
    cases taken : takenB pick r.kind inside
    · simp only [wantedOf, Option.filter, taken, Bool.false_eq_true, ↓reduceIte, Option.map] at h
      obtain ⟨n1, hn1, h⟩ := bind_inv h
      exact .notTaken at_ (by simp [taken]) (by simpa using add_val hn1) (to_walk h)
    simp only [wantedOf, Option.filter, taken, ↓reduceIte, Option.map, uncurry_apply_pair] at h
    obtain ⟨seen, looked, h⟩ := bind_inv h
    cases seen
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨g, hg, h⟩ := bind_inv h
      obtain rfl : g = glueOf pick := by
        cases pick <;> simp only [glueOf] <;> exact (DnsEffect.Lib.ok_inj hg).symm
      obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
      have addrs := hbind.run; have h := hbind.rest
      simp only [uncurry_apply_pair] at h
      cases ra with
      | Ok u =>
        simp only [branch_ok, bind_ok] at h
        obtain ⟨n1, hn1, h⟩ := bind_inv h
        exact .taken at_ taken looked addrs (by simpa using add_val hn1) (to_walk h)
      | Err u =>
        cases u
        simp only [branch_err, bind_ok, residual_err] at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .full at_ taken looked addrs
    · simp only [↓reduceIte] at h
      obtain ⟨n1, hn1, h⟩ := bind_inv h
      exact .notTaken at_ (fun _ => looked) (by simpa using add_val hn1) (to_walk h)
  · obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .done (by scalar_tac)
termination_by Usize.max + 1 - n.val
decreasing_by all_goals (have := add_val hn1; have := n1.hBounds; simp at this; scalar_tac)

end Addresses

/-- The effect lemma of `addresses`: the walk over rows `from` to `to`. -/
theorem addresses_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (start stop : Usize) (pick : responder.resolve.Pick)
    (res : core.result.Result Unit responder.resolve.Full) (s' : responder.Server M Z R B O S X)
    (reply' : responder.write.Reply) :
    responder.resolve.Server.addresses MI s reply start stop pick = ok (res, s', reply') ↔
      Addresses.Walk MI start stop pick s reply start res s' reply' := by
  unfold responder.resolve.Server.addresses
  exact ⟨Addresses.to_walk, Addresses.of_walk⟩

/-- `additional`, the addresses of the targets of the answer's records (RFC
3596 3): `addresses` over the answer with every target taken. -/
theorem additional_eq (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) :
    responder.resolve.Server.additional MI s reply =
      responder.resolve.Server.addresses MI s reply 0#usize reply.answers .All := by
  unfold responder.resolve.Server.additional; rfl

end DnsEffect.Responder.Resolve
