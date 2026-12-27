module
public import StreamsProofs.Lemmas.Reach
import all Aeneas.Std.Primitives
import all Aeneas.Std.Scalar.SaturatingOps
import all Init.Internal.Order.Basic
@[expose] public section

/-! # The adapter `Over`: results of the translated code, what the user did,
octets, and the send side across calls

`crates/interfaces/streams/src/over.rs`, `Over`, sits between one stream of the
streams interface (any provider of `InPlace` and `Calls`) and any user of
the byte-stream interface. `Over::up` hands the user one event per call;
`Over::down` takes the user's commands from a closure (`FnMut`), in order.
This file holds what both sides read: the user's acts (`Act`), the run of
the command closure (`Gives`), the octets of events and writes (`DataOf`,
`WritesOf`), and the send side's invariant across calls (`SendInv`). -/

open Aeneas Aeneas.Std Aeneas.Data.Coinductive Result
open fictionet_interface_streams
open fictionet_interface_byte_stream (Event Command Control ReceiveEnd Failure)
open Machines.Streams

namespace Streams.Over
/-! ## Results of the translated code -/

theorem bind_ok_inv {α β : Type _} {x : Result α} {f : α → Result β} {v : β}
    (h : (x >>= f) = ok v) : ∃ a, x = ok a ∧ f a = ok v := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa only [bind_tc_ok] using h⟩
  | vis e k =>
    cases e
    rw [bind_tc_vis] at h
    exact (vis_not_ok h).elim
  | div =>
    rw [bind_tc_div] at h
    exact (div_not_ok h).elim

unseal Result in
attribute [local implicit_reducible] Result in
theorem ok_admissible {α : Type _} (post : α → Prop) :
    Lean.Order.admissible (fun r : Result α => ∀ v, r = .ok v → post v) := by
  intro set chain sound v returned
  have ret : Lean.Order.CCPO.csup chain = @ITree.ret RustEffect α v := returned
  exact sound _ (ITree.csup_ret_mem chain ret) v rfl

theorem admissible4 {A₁ A₂ A₃ A₄ R : Type _} (post : A₁ → A₂ → A₃ → A₄ → R → Prop) :
    Lean.Order.admissible (fun f : A₁ → A₂ → A₃ → A₄ → Result R =>
      ∀ a₁ a₂ a₃ a₄ r, f a₁ a₂ a₃ a₄ = ok r → post a₁ a₂ a₃ a₄ r) := by
  refine Lean.Order.admissible_pi_apply
    (fun a₁ (g : A₂ → A₃ → A₄ → Result R) => ∀ a₂ a₃ a₄ r, g a₂ a₃ a₄ = ok r → post a₁ a₂ a₃ a₄ r) (fun a₁ => ?_)
  refine Lean.Order.admissible_pi_apply
    (fun a₂ (g : A₃ → A₄ → Result R) => ∀ a₃ a₄ r, g a₃ a₄ = ok r → post a₁ a₂ a₃ a₄ r) (fun a₂ => ?_)
  refine Lean.Order.admissible_pi_apply
    (fun a₃ (g : A₄ → Result R) => ∀ a₄ r, g a₄ = ok r → post a₁ a₂ a₃ a₄ r) (fun a₃ => ?_)
  refine Lean.Order.admissible_pi_apply
    (fun a₄ (g : Result R) => ∀ r, g = ok r → post a₁ a₂ a₃ a₄ r) (fun a₄ => ?_)
  exact ok_admissible _

theorem admissible5 {A₁ A₂ A₃ A₄ A₅ R : Type _} (post : A₁ → A₂ → A₃ → A₄ → A₅ → R → Prop) :
    Lean.Order.admissible (fun f : A₁ → A₂ → A₃ → A₄ → A₅ → Result R =>
      ∀ a₁ a₂ a₃ a₄ a₅ r, f a₁ a₂ a₃ a₄ a₅ = ok r → post a₁ a₂ a₃ a₄ a₅ r) := by
  refine Lean.Order.admissible_pi_apply
    (fun a₁ (g : A₂ → A₃ → A₄ → A₅ → Result R) => ∀ a₂ a₃ a₄ a₅ r, g a₂ a₃ a₄ a₅ = ok r → post a₁ a₂ a₃ a₄ a₅ r) (fun a₁ => ?_)
  exact admissible4 (post a₁)

theorem lift_ok {α : Type _} {x y : α} (h : lift x = ok y) : y = x :=
  (Result.ok_injective h).symm

theorem add_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem sub_ok {ty : UScalarTy} {x y z : UScalar ty} (h : x - y = ok z) :
    x.val = z.val + y.val := by
  have e := UScalar.sub_equiv x y
  rw [h] at e
  simp only [Result.match.ok] at e
  exact e.2.1

theorem uadd_eq {ty : UScalarTy} {x y z : UScalar ty} (h : x.val + y.val = z.val) :
    x + y = ok z := by
  have e := UScalar.add_equiv x y
  cases hr : x + y with
  | ret r =>
    rw [hr] at e
    simp only [Result.match.ok] at e
    exact congrArg ok (UScalar.eq_of_val_eq (e.2.1.trans h))
  | vis i k =>
    rw [hr] at e
    cases i with
    | fail err =>
      simp only [Result.match.vis] at e
      exact absurd (by have := z.hBounds; simp only [UScalar.inBounds]; omega) e
  | div =>
    rw [hr] at e
    simp only [Result.match.div] at e
    exact e.elim

theorem usub_eq {ty : UScalarTy} {x y z : UScalar ty} (h : x.val = z.val + y.val) :
    x - y = ok z := by
  have e := UScalar.sub_equiv x y
  cases hr : x - y with
  | ret r =>
    rw [hr] at e
    simp only [Result.match.ok] at e
    exact congrArg ok (UScalar.eq_of_val_eq (by omega))
  | vis i k =>
    rw [hr] at e
    cases i with
    | fail err =>
      simp only [Result.match.vis] at e
      omega
  | div =>
    rw [hr] at e
    simp only [Result.match.div] at e
    exact e.elim

theorem cast_u64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have hb := x.hBounds
  have : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ UScalarTy.U64.numBits := by
    apply Nat.pow_le_pow_right (by decide)
    cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  omega

/-! ## What the user did -/

/-- One thing the user did: took the event `ev` (`up` answered it), or, at
a call of its command closure, gave the command `cmd` or nothing. -/
inductive Act (B : Type) where
  /-- It was handed the one event `ev`. -/
  | fed (ev : Event B)
  /-- Its closure gave the command `cmd`. -/
  | gave (cmd : Command B)
  /-- Its closure gave nothing. -/
  | idle

section User

variable {B Q : Type}
  (cm : core.ops.function.FnMut Q Unit (Option (Command B)))

/-- The command closure's run through `acts`, in order, from `c` to `c'`:
each call (`call_mut`) gave a command (`gave`) or nothing (`idle`). -/
inductive Gives : Q → List (Act B) → Q → Prop
  | nil (c : Q) : Gives c [] c
  | gave {c c₁ c' : Q} {acts : List (Act B)} {cmd : Command B} :
      cm.call_mut c () = ok (some cmd, c₁) → Gives c₁ acts c' → Gives c (.gave cmd :: acts) c'
  | idle {c c₁ c' : Q} {acts : List (Act B)} :
      cm.call_mut c () = ok (none, c₁) → Gives c₁ acts c' → Gives c (.idle :: acts) c'

variable {cm} in
theorem Gives.append {c c₁ c₂ : Q} {a b : List (Act B)} (ha : Gives cm c a c₁)
    (hb : Gives cm c₁ b c₂) : Gives cm c (a ++ b) c₂ := by
  induction ha with
  | nil => exact hb
  | gave hn _ ih => exact .gave hn (ih hb)
  | idle hn _ ih => exact .idle hn (ih hb)

end User

/-! ## Octets -/

section Octets

variable {B : Type} (asRef : core.convert.AsRef B (Slice U8))

/-- `span` reads as the octets `w`, through the translated `Octets::bytes`. -/
def Reads (span : fictionet_core.byte_stream.octets.Octets B) (w : List U8) : Prop :=
  ∃ s, fictionet_core.byte_stream.octets.Octets.bytes asRef span = ok s ∧ s.val = w

variable {asRef} in
theorem Reads.unique {span : fictionet_core.byte_stream.octets.Octets B} {w w' : List U8}
    (h : Reads asRef span w) (h' : Reads asRef span w') : w = w' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', rfl⟩ := h'
  rw [hs] at hs'
  simp only [Result.ok.injEq] at hs'
  rw [hs']

/-- The world's `Make` is faithful: a buffer it makes reads, through `asRef`,
as `first` then `second`. The adapter copies the ready octets into such a
buffer and hands it up as the `Data` event's span. -/
def MakeLaw {M : Type} (mk : over.Make M B) : Prop :=
  ∀ (m : M) (first second : Slice U8) (buf : B) (m' : M),
    mk.make m first second = ok (some buf, m') →
    ∃ s, asRef.as_ref buf = ok s ∧ s.val = first.val ++ second.val

/-- `os`: the octets of the `Data` events fed in `acts`, in order. -/
inductive DataOf : List (Act B) → List U8 → Prop
  | nil : DataOf [] []
  | data {sp : fictionet_core.byte_stream.octets.Octets B} {w os : List U8} {acts : List (Act B)} :
      Reads asRef sp w → DataOf acts os → DataOf (.fed (.Data sp) :: acts) (w ++ os)
  | other {a : Act B} {os : List U8} {acts : List (Act B)} :
      (∀ sp, a ≠ .fed (.Data sp)) → DataOf acts os → DataOf (a :: acts) os

/-- `ws`: the octets of each `Write` the user gave in `acts`, in order. -/
inductive WritesOf : List (Act B) → List (List U8) → Prop
  | nil : WritesOf [] []
  | write {sp : fictionet_core.byte_stream.octets.Octets B} {w : List U8} {ws : List (List U8)}
      {acts : List (Act B)} :
      Reads asRef sp w → WritesOf acts ws → WritesOf (.gave (.Write sp) :: acts) (w :: ws)
  | other {a : Act B} {ws : List (List U8)} {acts : List (Act B)} :
      (∀ sp, a ≠ .gave (.Write sp)) → WritesOf acts ws → WritesOf (a :: acts) ws

variable {asRef}

/-- The octets of the `Data` events are one list: `DataOf` is exact. -/
theorem DataOf.unique {acts : List (Act B)} {os os' : List U8} (h : DataOf asRef acts os)
    (h' : DataOf asRef acts os') : os = os' := by
  induction h generalizing os' with
  | nil => cases h'; rfl
  | data hr _ ih =>
    cases h' with
    | data hr' h' => rw [hr.unique hr', ih h']
    | other hn _ => exact absurd rfl (hn _)
  | other hn _ ih =>
    cases h' with
    | data => exact absurd rfl (hn _)
    | other _ h' => exact ih h'

theorem DataOf.append {a b : List (Act B)} {x y : List U8} (ha : DataOf asRef a x)
    (hb : DataOf asRef b y) : DataOf asRef (a ++ b) (x ++ y) := by
  induction ha with
  | nil => exact hb
  | data hr _ ih => simpa only [List.cons_append, List.append_assoc] using DataOf.data hr ih
  | other hn _ ih => exact .other hn ih

/-- With no `Data` event, no octets. -/
theorem DataOf.none {acts : List (Act B)} (h : ∀ a ∈ acts, ∀ sp, a ≠ .fed (.Data sp)) :
    DataOf asRef acts [] := by
  induction acts with
  | nil => exact .nil
  | cons a acts ih =>
    exact .other (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- With no `Write`, no writes. -/
theorem WritesOf.of_none {acts : List (Act B)} (h : ∀ a ∈ acts, ∀ sp, a ≠ .gave (.Write sp)) :
    WritesOf asRef acts [] := by
  induction acts with
  | nil => exact .nil
  | cons a acts ih => exact .other (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem WritesOf.append {a b : List (Act B)} {x y : List (List U8)} (ha : WritesOf asRef a x)
    (hb : WritesOf asRef b y) : WritesOf asRef (a ++ b) (x ++ y) := by
  induction ha with
  | nil => exact hb
  | write hr _ ih => exact .write hr ih
  | other hn _ ih => exact .other hn ih

theorem WritesOf.append_inv {a b : List (Act B)} {ws : List (List U8)}
    (h : WritesOf asRef (a ++ b) ws) :
    ∃ x y, ws = x ++ y ∧ WritesOf asRef a x ∧ WritesOf asRef b y := by
  induction a generalizing ws with
  | nil => exact ⟨[], ws, rfl, .nil, h⟩
  | cons c a ih =>
    cases h with
    | write hr h =>
      obtain ⟨x, y, rfl, hx, hy⟩ := ih h
      exact ⟨_ :: x, y, rfl, .write hr hx, hy⟩
    | other hn h =>
      obtain ⟨x, y, rfl, hx, hy⟩ := ih h
      exact ⟨x, y, rfl, .other hn hx, hy⟩

/-- With no `Write`, no writes. -/
theorem WritesOf.none {acts : List (Act B)} {ws : List (List U8)}
    (h : ∀ a ∈ acts, ∀ sp, a ≠ .gave (.Write sp)) (hw : WritesOf asRef acts ws) : ws = [] := by
  induction hw with
  | nil => rfl
  | @write sp _ _ _ _ _ _ => exact (h (.gave (.Write sp)) (by simp) sp rfl).elim
  | other _ _ ih => exact ih fun b hb => h b (by simp [hb])

end Octets

/-! ## The calls below -/

/-- The CLOSE or ABORT the adapter makes for a command. -/
def control {B : Type} : Act B → List Op
  | .gave .FinishWrite => [.close]
  | .gave .Close => [.close]
  | .gave .Abort => [.abort]
  | _ => []

/-- The call the adapter makes for a held control: CLOSE for a finish or a
close, ABORT for an abort. -/
def controlCall : Control → Call Unit
  | .FinishWrite => .Close
  | .Close => .Close
  | .Abort => .Abort

/-- The CLOSE or ABORT the adapter makes for a held control, if one is held. -/
def heldOp : Option Control → List Op
  | some .FinishWrite => [.close]
  | some .Close => [.close]
  | some .Abort => [.abort]
  | none => []

/-- CLOSE and ABORT. -/
def isControl : Op → Bool
  | .close => true
  | .abort => true
  | _ => false

/-- `ops`, each at end `e`. -/
def tagged (e : Side) (ops : List Op) : List (Side × Op) := ops.map fun op => (e, op)

@[simp] theorem tagged_nil (e : Side) : tagged e [] = [] := rfl

theorem tagged_append (e : Side) (a b : List Op) :
    tagged e (a ++ b) = tagged e a ++ tagged e b := by
  simp [tagged]

theorem atEnd_tagged (e : Side) (ops : List Op) : atEnd e (tagged e ops) = ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp [tagged, atEnd]

/-- STATUS's answer says the receiving direction ended, as the adapter reads
it (`Ending::ended`). -/
def Ends {N : Type} (en : over.Ending N) (info : N) : Prop := en.ended info = ok true

/-! ## The send side -/

/-- `s` is, write by write, a prefix of each of the writes `ws`, in order. -/
inductive Sends : List (List U8) → List U8 → Prop
  | nil : Sends [] []
  | snoc {ws : List (List U8)} {s t w : List U8} : Sends ws s → t <+: w → Sends (ws ++ [w]) (s ++ t)

/-- What was SENT is a sublist of what was written, in order. -/
theorem Sends.sublist {ws : List (List U8)} {s : List U8} (h : Sends ws s) : List.Sublist s ws.flatten := by
  induction h with
  | nil => exact List.Sublist.slnil
  | snoc _ ht ih =>
    simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using
      ih.append ht.sublist

/-- Every write sent whole. -/
theorem Sends.whole (ws : List (List U8)) : Sends ws ws.flatten := by
  induction ws using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton ws w ih =>
    simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using
      Sends.snoc ih (List.prefix_refl w)

section Send

variable {S B : Type} (asRef : core.convert.AsRef B (Slice U8))

/-- The adapter's send side, across polls. `ws`: the octets of every
`Write` the user gave, in order; `sent`: the octets SENT on the slot, in
order; `dropped`: some SEND the provider refused, or answered that the slot
names no stream, made the adapter drop the write it held (`write_some` sets
`out` to `None` on `Refused` and `Gone`, and keeps it on `Waits`).

What is held is one of three:
* nothing of any write (`out` is `None`), and maybe a control (`control`):
  what was SENT is, write by write, a prefix of each write, and, unless a
  write was dropped, all of them;
* a write (`out`, `done`) and no control: the earlier writes are as above
  and the held one, last, is SENT up to `done`. -/
def SendInv (o : over.Over S B) (sent : List U8) (ws : List (List U8)) (dropped : Bool) : Prop :=
  match o.out with
  | none => Sends ws sent ∧ (dropped = false → sent = ws.flatten)
  | some sp => o.control = none ∧ ∃ ws₀ s₀ w, Reads asRef sp w ∧ ws = ws₀ ++ [w] ∧ Sends ws₀ s₀ ∧
      o.done.val ≤ w.length ∧ sent = s₀ ++ w.take o.done.val ∧
      (dropped = false → s₀ = ws₀.flatten)

/-- The octets of the held write not yet SENT. -/
def Held (o : over.Over S B) (rest : List U8) : Prop :=
  match o.out with
  | none => rest = []
  | some sp => ∃ w, Reads asRef sp w ∧ rest = w.drop o.done.val

variable {asRef}

/-- What was SENT is, in order, a sublist of what the user wrote. -/
theorem SendInv.sublist {o : over.Over S B} {sent : List U8} {ws : List (List U8)} {d : Bool}
    (h : SendInv asRef o sent ws d) : List.Sublist sent ws.flatten := by
  unfold SendInv at h
  split at h
  · exact h.1.sublist
  · obtain ⟨-, ws₀, s₀, w, _, rfl, hs, _, rfl, _⟩ := h
    have := (Sends.snoc hs (List.take_prefix o.done.val w)).sublist
    simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using this

/-- While no write was dropped, what was SENT followed by what is held and
not yet SENT is exactly what the user wrote: what was SENT is a prefix of
it. -/
theorem SendInv.exact {o : over.Over S B} {sent : List U8} {ws : List (List U8)}
    (h : SendInv asRef o sent ws false) {rest : List U8} (hr : Held asRef o rest) :
    sent ++ rest = ws.flatten ∧ sent <+: ws.flatten := by
  unfold SendInv at h
  unfold Held at hr
  split at h
  · rename_i hout
    rw [hout] at hr
    subst hr
    rw [h.2 rfl]
    simp
  · rename_i sp hout
    rw [hout] at hr
    obtain ⟨-, ws₀, s₀, w, hw, rfl, _, _, rfl, h₀⟩ := h
    obtain ⟨w', hw', rfl⟩ := hr
    rw [hw.unique hw', h₀ rfl]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc, List.take_append_drop]
    exact ⟨trivial, (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)⟩

/-- Before the first poll: nothing written, nothing SENT. -/
theorem SendInv.start (o : over.Over S B) (h : o.out = none) : SendInv asRef o [] [] false := by
  unfold SendInv
  rw [h]
  exact ⟨.nil, fun _ => rfl⟩

/-- `SendInv` reads only `out`, `done` and `control`. -/
theorem SendInv.congr {o o' : over.Over S B} {sent : List U8} {ws : List (List U8)} {d : Bool}
    (hout : o'.out = o.out) (hdone : o'.done = o.done) (hctl : o'.control = o.control)
    (h : SendInv asRef o sent ws d) : SendInv asRef o' sent ws d := by
  unfold SendInv at h ⊢
  rw [hout, hdone, hctl]
  exact h

/-- With no write held, `SendInv` does not read the held control. -/
theorem SendInv.of_out_none {o o' : over.Over S B} {sent : List U8} {ws : List (List U8)}
    {d : Bool} (hout : o.out = none) (hout' : o'.out = none) (h : SendInv asRef o sent ws d) :
    SendInv asRef o' sent ws d := by
  unfold SendInv at h ⊢
  rw [hout] at h
  rw [hout']
  exact h

/-- `Held` reads only `out` and `done`. -/
theorem Held.congr {o o' : over.Over S B} {rest : List U8}
    (hout : o'.out = o.out) (hdone : o'.done = o.done) (h : Held asRef o rest) :
    Held asRef o' rest := by
  unfold Held at h ⊢
  rw [hout, hdone]
  exact h

theorem SendInv.weaken {o : over.Over S B} {sent : List U8} {ws : List (List U8)} {d : Bool}
    (h : SendInv asRef o sent ws d) (d' : Bool) : SendInv asRef o sent ws (d || d') := by
  unfold SendInv at h ⊢
  split at h
  · exact ⟨h.1, fun hd => h.2 (by simp only [Bool.or_eq_false_iff] at hd; exact hd.1)⟩
  · obtain ⟨hctl, ws₀, s₀, w, hw, hws, hs, hdone, hsent, h₀⟩ := h
    exact ⟨hctl, ws₀, s₀, w, hw, hws, hs, hdone, hsent,
      fun hd => h₀ (by simp only [Bool.or_eq_false_iff] at hd; exact hd.1)⟩

end Send

end Streams.Over
