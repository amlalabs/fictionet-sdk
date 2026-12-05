module
public import StreamsProofs.Lemmas.Reach
import all Aeneas.Std.Primitives
import all Aeneas.Std.Scalar.SaturatingOps
import all Init.Internal.Order.Basic
@[expose] public section

/-! # One poll of the adapter `Over` is a run of the provider and of the user

`interfaces/streams/src/over.rs`, `Over::poll`, sits between one stream of
the streams interface (any provider of `InPlace` and `Calls`) and any user
of the byte-stream interface. `poll_run` says what one poll that returned
`ok` (the translated `over.Over.poll`) did, for any provider and any user:

* Below, a run of the provider (`Streams.Reached`): from any reached state
  with log `log`, the state the poll returns is reached with `log ++ Δ`,
  every entry of `Δ` at the adapter's own slot.
* Above, a run of the user (`Acts`) through exactly the events it was
  stepped with and the commands it gave, in order.
* Between them: the octets of the `Data` events fed, in order, are exactly
  what `Δ` RECEIVEd at the slot; `Ended` is fed exactly when `Δ` logs the
  end, after every `Data` of the poll; every CLOSE and ABORT `Δ` logs is
  the one the adapter made for a held control (`FinishWrite`, `Close` or
  `Abort`), in order: the one held when the poll began, then those the
  user gave in the poll; the control still held after the poll comes after
  them; and the send side keeps `SendInv` across polls: what was SENT is,
  write by write, a prefix of each `Write` the user gave, and while no
  write was dropped it is all the user wrote except the part of the held
  write not yet sent. A write is held, or a control, never both.

A SEND or a control the provider answers `Waits` stays held, to be tried
again at the next poll. Only a SEND answered `Refused` or `Gone` makes the
adapter drop the held write: `poll_run` says when that happened
(`Refused`). `poll_keeps_held` says nothing held is lost to a `Waits`: a
held write or control is kept as it was unless the provider answered its
call with something other than `Waits` (`Answered`).

Two laws are taken, each a named hypothesis: `RoomLaw` (a user with room
takes the event it is stepped with) and `MakeLaw` (a buffer the world makes
reads as the octets it was made from).

`Example.poll_pipe` shows the hypotheses can all hold: a poll over the in-memory
pipe (`interfaces/streams/src/pipe.rs`) and a small user hands one octet
up. -/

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

/-! ## The user's run -/

/-- The `Source` the adapter steps the user with: one item. -/
abbrev one (B : Type) :=
  over.One.Insts.Fictionet_codecMachineSource (fictionet_codec.machine.Up (Event B))

/-- One thing the user did in a poll. -/
inductive Act (B : Type) where
  /-- It was stepped with the one event `ev`. -/
  | fed (ev : Event B)
  /-- Pulled, it gave the command `cmd`. -/
  | gave (cmd : Command B)
  /-- Pulled, it gave nothing. -/
  | idle

section User

variable {B E : Type}
  (sm : fictionet_codec.machine.SM E (fictionet_codec.machine.Up (Event B)))
  (rm : fictionet_codec.machine.Room E (fictionet_codec.machine.Up (Event B)))
  (src : fictionet_codec.machine.Source E (fictionet_codec.machine.Down (Command B)))

/-- The user's run through `acts`, in order, from `u` to `u'`.
* `fed ev`: its `room` said true, and its `step` with the one event `ev`
  took it: the source came back empty.
* `gave cmd`: its `next` gave `cmd`.
* `idle`: its `next` gave nothing. -/
inductive Acts : E → List (Act B) → E → Prop
  | nil (u : E) : Acts u [] u
  | fed {u u₁ u' : E} {acts : List (Act B)} {ev : Event B} {now : fictionet_core.Time}
      {x : Option fictionet_core.Time} :
      rm.room u = ok true → sm.step (one B) u now (some ev) = ok (x, u₁, none) →
      Acts u₁ acts u' → Acts u (.fed ev :: acts) u'
  | gave {u u₁ u' : E} {acts : List (Act B)} {cmd : Command B} :
      src.next u = ok (some cmd, u₁) → Acts u₁ acts u' → Acts u (.gave cmd :: acts) u'
  | idle {u u₁ u' : E} {acts : List (Act B)} :
      src.next u = ok (none, u₁) → Acts u₁ acts u' → Acts u (.idle :: acts) u'

variable {sm rm src} in
theorem Acts.append {u u₁ u₂ : E} {a b : List (Act B)} (ha : Acts sm rm src u a u₁)
    (hb : Acts sm rm src u₁ b u₂) : Acts sm rm src u (a ++ b) u₂ := by
  induction ha with
  | nil => exact hb
  | fed hr hs _ ih => exact .fed hr hs (ih hb)
  | gave hn _ ih => exact .gave hn (ih hb)
  | idle hn _ ih => exact .idle hn (ih hb)

/-- The `Room` law, as much of it as the adapter needs: a user whose `room`
said true, stepped with a source of one event, takes it (the source comes
back empty). The adapter steps the user only after `room` said true, and
drops the source the step hands back. -/
def RoomLaw : Prop :=
  ∀ (u : E) (now : fictionet_core.Time) (ev : Event B) (x : Option fictionet_core.Time)
    (u₁ : E) (rest : over.One (fictionet_codec.machine.Up (Event B))),
    rm.room u = ok true → sm.step (one B) u now (some ev) = ok (x, u₁, rest) → rest = none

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

/-! ## One poll, function by function -/

section Poll

variable {S B E P M N T I C : Type}
  {asRef : core.convert.AsRef B (Slice U8)} {cl : core.clone.Clone B}
  {sm : fictionet_codec.machine.SM E (fictionet_codec.machine.Up (Event B))}
  {rm : fictionet_codec.machine.Room E (fictionet_codec.machine.Up (Event B))}
  {src : fictionet_codec.machine.Source E (fictionet_codec.machine.Down (Command B))}
  {ip : InPlace P S N} {cs : Calls P S Unit T I C} {en : over.Ending N} {mk : over.Make M B}

theorem index_to_ok {s r : Slice U8} {n : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) s
      { «end» := n } = ok r) : r.val = s.val.take n.val := by
  simp only [Slice.index_SliceIndexRangeToUsizeSliceInst,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · rw [← Result.ok_injective h]
    simp
  · exact absurd h fail_not_ok

theorem cut_ok (hmk : MakeLaw asRef mk) {o : over.Over S B} {p : P} {m m' : M}
    {res : Option (B × Usize)}
    (h : over.Over.cut asRef cl ip mk o p m = ok (res, m')) :
    ∃ a b, ip.readable p o.slot = ok (a, b) ∧ ∀ buf count, res = some (buf, count) →
      count.val ≤ (ready a b).length ∧
      ∃ s, asRef.as_ref buf = ok s ∧ s.val = (ready a b).take count.val := by
  unfold over.Over.cut at h
  obtain ⟨⟨a, b⟩, hrd, h⟩ := bind_ok_inv h
  refine ⟨a, b, hrd, ?_⟩
  intro buf count hres
  obtain ⟨total, htot, h⟩ := bind_ok_inv h
  have htot := add_ok htot
  obtain ⟨cnt, hcnt, h⟩ := bind_ok_inv h
  have hle : cnt.val ≤ total.val := by
    split at hcnt <;> simp only [Result.ok.injEq] at hcnt <;> subst hcnt
    · exact Nat.le_refl _
    · rename_i hlt; simp only [UScalar.lt_equiv] at hlt; omega
  simp only [Slice.len_val, Slice.length] at htot
  split at h
  · obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [← h1] at hres
    cases hres
  · obtain ⟨⟨m₁, bufo⟩, hmake, h⟩ := bind_ok_inv h
    cases bufo with
    | none =>
      obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [← h1] at hres
      cases hres
    | some bytes =>
      obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [← h1] at hres
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      refine ⟨by simp only [ready, List.length_append]; omega, ?_⟩
      split at hmake
      · rename_i hfit
        simp only [UScalar.le_equiv, Slice.len_val] at hfit
        obtain ⟨s₁, hs₁, hmake⟩ := bind_ok_inv hmake
        obtain ⟨s₂, hs₂, hmake⟩ := bind_ok_inv hmake
        obtain ⟨⟨bo, m₂⟩, hmk', hmake⟩ := bind_ok_inv hmake
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hmake)
        obtain ⟨sl, hsl, hval⟩ := hmk _ _ _ _ _ hmk'
        refine ⟨sl, hsl, ?_⟩
        rw [hval, index_to_ok hs₁, index_to_ok hs₂, ready, List.take_append_of_le_length hfit]
        simp
      · rename_i hfit
        simp only [UScalar.le_equiv, Slice.len_val, Slice.length, not_le] at hfit
        obtain ⟨i₄, hi₄, hmake⟩ := bind_ok_inv hmake
        have hi₄ := sub_ok hi₄
        simp only [Slice.len_val, Slice.length] at hi₄
        obtain ⟨s₂, hs₂, hmake⟩ := bind_ok_inv hmake
        obtain ⟨⟨bo, m₂⟩, hmk', hmake⟩ := bind_ok_inv hmake
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hmake)
        obtain ⟨sl, hsl, hval⟩ := hmk _ _ _ _ _ hmk'
        refine ⟨sl, hsl, ?_⟩
        rw [hval, index_to_ok hs₂, ready, List.take_append, List.take_of_length_le (l := a.val) (by omega)]
        congr 2
        omega

theorem new_reads {buf : B} {s : Slice U8} (hs : asRef.as_ref buf = ok s)
    {o₁ : fictionet_core.byte_stream.octets.Octets B}
    (h : fictionet_core.byte_stream.octets.Octets.new asRef buf = ok o₁) : Reads asRef o₁ s.val := by
  unfold fictionet_core.byte_stream.octets.Octets.new at h
  obtain ⟨pc, hpc, h⟩ := bind_ok_inv h
  unfold fictionet_core.piece.Piece.new at hpc
  obtain ⟨s', hs', hpc⟩ := bind_ok_inv hpc
  rw [hs] at hs'
  cases Result.ok_injective hs'
  cases Result.ok_injective hpc
  cases Result.ok_injective h
  refine ⟨s, ?_, rfl⟩
  unfold fictionet_core.byte_stream.octets.Octets.bytes
    fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref
  simp only [hs, bind_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
  simp

theorem lift_ok {α : Type _} {x y : α} (h : lift x = ok y) : y = x :=
  (Result.ok_injective h).symm

theorem piece_ok (hrl : RoomLaw sm rm) (hmk : MakeLaw asRef mk) {side : S → Side} {p₀ : P}
    {o : over.Over S B} {u u' : E} {p p' : P} {m m' : M} {now : fictionet_core.Time}
    {count : U64} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    (h : over.Over.piece asRef cl sm rm ip cs mk o u p m now = ok (count, u', p', m')) :
    ∃ ops acts, Reached ip cs side (Ends en) p₀ p' (log ++ tagged (side o.slot) ops) ∧
      Acts sm rm src u acts u' ∧ DataOf asRef acts (received ops) ∧
      count.val = (received ops).length ∧
      (∀ a ∈ acts, ∃ sp, a = .fed (.Data sp)) ∧ (∀ op ∈ ops, ∃ os, op = .receive os) := by
  have none_done : ∀ {p'' : P}, Reached ip cs side (Ends en) p₀ p'' log → u' = u → count = 0#u64 →
      ∃ ops acts, Reached ip cs side (Ends en) p₀ p'' (log ++ tagged (side o.slot) ops) ∧
        Acts sm rm src u acts u' ∧ DataOf asRef acts (received ops) ∧
        count.val = (received ops).length ∧
        (∀ a ∈ acts, ∃ sp, a = .fed (.Data sp)) ∧ (∀ op ∈ ops, ∃ os, op = .receive os) := by
    intro p'' hr' hu hc
    subst hu hc
    exact ⟨[], [], by simpa using hr', .nil _, .nil, rfl, by simp, by simp⟩
  unfold over.Over.piece at h
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  split at h
  · rename_i hroom'
    subst hroom'
    obtain ⟨⟨res, m₁⟩, hcut, h⟩ := bind_ok_inv h
    obtain ⟨a, b, hrd, hcut⟩ := cut_ok hmk hcut
    cases res with
    | none =>
      obtain ⟨hc, hu, rfl, -⟩ := by simpa using (Result.ok_injective h)
      exact none_done hr hu.symm hc.symm
    | some bc =>
      obtain ⟨bytes, cnt⟩ := bc
      obtain ⟨hle, sl, hsl, hval⟩ := hcut bytes cnt rfl
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      have hi := lift_ok hi
      obtain ⟨⟨answer, p₁⟩, hcall, h⟩ := bind_ok_inv h
      obtain ⟨b₁, hb₁, h⟩ := bind_ok_inv h
      cases answer with
      | Taken =>
        have hb₁ := Result.ok_injective hb₁
        subst hb₁
        simp only [ite_true] at h
        obtain ⟨o₁, ho₁, h⟩ := bind_ok_inv h
        obtain ⟨⟨x, u₁, rest⟩, hstep, h⟩ := bind_ok_inv h
        obtain ⟨i₁, hi₁, h⟩ := bind_ok_inv h
        have hi₁ := lift_ok hi₁
        obtain ⟨hc, hu, rfl, -⟩ := by simpa using (Result.ok_injective h)
        subst hc hu hi₁ hi
        have hrest := hrl _ _ _ _ _ _ hroom hstep
        subst hrest
        have hn : (UScalar.cast UScalarTy.U64 cnt).val = cnt.val := cast_u64 cnt
        refine ⟨[.receive ((ready a b).take cnt.val)], [.fed (.Data o₁)], ?_, .fed hroom hstep (.nil _),
          ?_, ?_, by simp, by simp⟩
        · have := Reached.receive (n := UScalar.cast UScalarTy.U64 cnt) hr hrd (by rw [hn]; exact hle)
            hcall
          simpa [tagged, hn] using this
        · have := DataOf.data (new_reads hsl ho₁) (DataOf.nil (asRef := asRef))
          simpa [hval] using this
        · simp only [received_receive, List.length_take, hn]
          simp only [ready, List.length_append] at hle ⊢
          omega
      | Waits t =>
        have hb₁ := Result.ok_injective hb₁
        subst hb₁
        obtain ⟨hc, hu, rfl, -⟩ := by simpa using (Result.ok_injective h)
        exact none_done (Reached.untaken hr hcall (by simp)) hu.symm hc.symm
      | Gone e =>
        have hb₁ := Result.ok_injective hb₁
        subst hb₁
        obtain ⟨hc, hu, rfl, -⟩ := by simpa using (Result.ok_injective h)
        exact none_done (Reached.untaken hr hcall (by simp)) hu.symm hc.symm
      | Refused e =>
        have hb₁ := Result.ok_injective hb₁
        subst hb₁
        obtain ⟨hc, hu, rfl, -⟩ := by simpa using (Result.ok_injective h)
        exact none_done (Reached.untaken hr hcall (by simp)) hu.symm hc.symm
  · obtain ⟨hc, hu, rfl, -⟩ := by simpa using (Result.ok_injective h)
    exact none_done hr hu.symm hc.symm

/-- The ready octets up, piece by piece: the provider RECEIVEd, at the slot,
exactly the octets of the `Data` events the user was fed, in order. -/
theorem up_loop_ok (hrl : RoomLaw sm rm) (hmk : MakeLaw asRef mk) {side : S → Side} {p₀ : P}
    (o : over.Over S B) (now : fictionet_core.Time) :
    ∀ (u : E) (p : P) (m : M) (taken : U64) (going : Bool) (r : U64 × E × P × M),
      over.Over.up_loop asRef cl sm rm ip cs mk o u p m now taken going = ok r →
      ∀ log, Reached ip cs side (Ends en) p₀ p log →
      ∃ ops acts, Reached ip cs side (Ends en) p₀ r.2.2.1 (log ++ tagged (side o.slot) ops) ∧
        Acts sm rm src u acts r.2.1 ∧ DataOf asRef acts (received ops) ∧
        r.1.val = taken.val + (received ops).length ∧
        (∀ a ∈ acts, ∃ sp, a = .fed (.Data sp)) ∧ (∀ op ∈ ops, ∃ os, op = .receive os) := by
  apply over.Over.up_loop.fixpoint_induct asRef cl sm rm ip cs mk o now
    (fun f => ∀ u p m taken going r, f u p m taken going = ok r →
      ∀ log, Reached ip cs side (Ends en) p₀ p log →
      ∃ ops acts, Reached ip cs side (Ends en) p₀ r.2.2.1 (log ++ tagged (side o.slot) ops) ∧
        Acts sm rm src u acts r.2.1 ∧ DataOf asRef acts (received ops) ∧
        r.1.val = taken.val + (received ops).length ∧
        (∀ a ∈ acts, ∃ sp, a = .fed (.Data sp)) ∧ (∀ op ∈ ops, ∃ os, op = .receive os))
  · exact admissible5 _
  · intro f ih u p m taken going r h log hr
    dsimp only at h
    split at h
    · obtain ⟨⟨count, u₁, p₁, m₁⟩, hpiece, h⟩ := bind_ok_inv h
      obtain ⟨ops₁, acts₁, hr₁, ha₁, hd₁, hc₁, hf₁, hro₁⟩ := piece_ok (src := src) hrl hmk hr hpiece
      obtain ⟨taken₁, ht, h⟩ := bind_ok_inv h
      have ht := add_ok ht
      obtain ⟨ops₂, acts₂, hr₂, ha₂, hd₂, hc₂, hf₂, hro₂⟩ := ih _ _ _ _ _ _ h _ hr₁
      refine ⟨ops₁ ++ ops₂, acts₁ ++ acts₂, ?_, ha₁.append ha₂, ?_, ?_, ?_, ?_⟩
      · simpa [tagged_append] using hr₂
      · simpa using hd₁.append hd₂
      · simp only [received_append, List.length_append]
        omega
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hf₁ a ha
        · exact hf₂ a ha
      · intro op hop
        rcases List.mem_append.mp hop with hop | hop
        · exact hro₁ op hop
        · exact hro₂ op hop
    · cases Result.ok_injective h
      exact ⟨[], [], by simpa using hr, .nil _, .nil, by simp, by simp, by simp⟩

theorem fed_one (hrl : RoomLaw sm rm) {u u₁ : E} {now : fictionet_core.Time} {ev : Event B}
    {x : Option fictionet_core.Time} {rest : over.One (fictionet_codec.machine.Up (Event B))}
    (hroom : rm.room u = ok true) (hstep : sm.step (one B) u now (some ev) = ok (x, u₁, rest)) :
    Acts sm rm src u [.fed ev] u₁ := by
  have hrest := hrl _ _ _ _ _ _ hroom hstep
  subst hrest
  exact .fed hroom hstep (.nil _)

/-- The end: the user is fed `Ended` exactly when the provider's run logs
the end at the slot (STATUS says the receiving direction ended, nothing
ready). -/
theorem end_ok (hrl : RoomLaw sm rm) {side : S → Side} {p₀ : P} {o o' : over.Over S B}
    {u u' : E} {p : P} {now : fictionet_core.Time} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    (h : over.Over.end asRef cl sm rm ip en o u p now = ok (o', u')) :
    o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control ∧
    ∃ ops acts, Reached ip cs side (Ends en) p₀ p (log ++ tagged (side o.slot) ops) ∧
      Acts sm rm src u acts u' ∧
      ((ops = [] ∧ acts = []) ∨ (ops = [.ended] ∧ ∃ e, acts = [.fed (.Ended e)])) := by
  have nothing : o' = o → u' = u → o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control ∧
      ∃ ops acts, Reached ip cs side (Ends en) p₀ p (log ++ tagged (side o.slot) ops) ∧
        Acts sm rm src u acts u' ∧
        ((ops = [] ∧ acts = []) ∨ (ops = [.ended] ∧ ∃ e, acts = [.fed (.Ended e)])) := by
    rintro rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, [], [], by simpa using hr, .nil _, .inl ⟨rfl, rfl⟩⟩
  unfold over.Over.end at h
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨st, hst, h⟩ := bind_ok_inv h
    obtain ⟨ended, hended, h⟩ := bind_ok_inv h
    split at h
    · rename_i hended'
      subst hended'
      obtain ⟨⟨a, c⟩, hrd, h⟩ := bind_ok_inv h
      obtain ⟨i₂, hi₂, h⟩ := bind_ok_inv h
      have hi₂ := add_ok hi₂
      split at h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
        exact nothing h1.symm h2.symm
      · rename_i hz
        have hz : i₂.val = 0 := by simpa using hz
        obtain ⟨room, hroom, h⟩ := bind_ok_inv h
        split at h
        · rename_i hroom'
          subst hroom'
          obtain ⟨⟨x, u₁, rest⟩, hstep, h⟩ := bind_ok_inv h
          obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
          subst h1 h2
          cases st with
          | none => exact absurd (Result.ok_injective hended) (by simp)
          | some info =>
            have hready : ready a c = [] := by
              simp only [Slice.len_val, Slice.length] at hi₂
              simp only [ready, ← List.length_eq_zero_iff, List.length_append]
              omega
            refine ⟨rfl, rfl, rfl, rfl, [.ended], _, ?_, fed_one hrl hroom hstep, .inr ⟨rfl, _, rfl⟩⟩
            simpa [tagged] using Reached.ended hr hst hended hrd hready
        · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
          exact nothing h1.symm h2.symm
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
      exact nothing h1.symm h2.symm
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    exact nothing h1.symm h2.symm

/-- What the adapter reports up after the end: `WriteFinished`, `Closed`
or `Failed`, never `Data` or `Ended`. -/
def Report {B : Type} (a : Act B) : Prop :=
  a = .fed .WriteFinished ∨ a = .fed .Closed ∨ ∃ f, a = .fed (.Failed f)

theorem report_ok (hrl : RoomLaw sm rm) {o o' : over.Over S B} {u u' : E} {p : P}
    {now : fictionet_core.Time}
    (h : over.Over.report asRef cl sm rm ip en o u p now = ok (o', u')) :
    o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control ∧
    ∃ acts, Acts sm rm src u acts u' ∧ ∀ a ∈ acts, Report a := by
  have nothing : o' = o → u' = u → o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control ∧
      ∃ acts, Acts sm rm src u acts u' ∧ ∀ a ∈ acts, Report a := by
    rintro rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, [], .nil _, by simp⟩
  unfold over.Over.report at h
  obtain ⟨st, hst, h⟩ := bind_ok_inv h
  cases st with
  | none =>
    unfold over.Over.report_gone at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
      exact nothing h1.symm h2.symm
    · obtain ⟨room, hroom, h⟩ := bind_ok_inv h
      split at h
      · rename_i hroom'
        subst hroom'
        obtain ⟨b₂, hb₂, h⟩ := bind_ok_inv h
        obtain ⟨ev, hev, h⟩ := bind_ok_inv h
        obtain ⟨⟨x, u₁, rest⟩, hstep, h⟩ := bind_ok_inv h
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
        subst h1 h2
        refine ⟨rfl, rfl, rfl, rfl, _, fed_one hrl hroom hstep, ?_⟩
        intro a ha
        simp only [List.mem_singleton] at ha
        subst ha
        split at hev
        · cases Result.ok_injective hev
          exact .inr (.inl rfl)
        · cases Result.ok_injective hev
          exact .inr (.inr ⟨_, rfl⟩)
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
        exact nothing h1.symm h2.symm
  | some info =>
    obtain ⟨q, hq, h⟩ := bind_ok_inv h
    unfold over.Over.report_finish at h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨b₁, hb₁, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
        exact nothing h1.symm h2.symm
      · split at h
        · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
          exact nothing h1.symm h2.symm
        · obtain ⟨room, hroom, h⟩ := bind_ok_inv h
          split at h
          · rename_i hroom'
            subst hroom'
            obtain ⟨⟨x, u₁, rest⟩, hstep, h⟩ := bind_ok_inv h
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
            subst h1 h2
            refine ⟨rfl, rfl, rfl, rfl, _, fed_one hrl hroom hstep, ?_⟩
            intro a ha
            simp only [List.mem_singleton] at ha
            subst ha
            exact .inl rfl
          · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
            exact nothing h1.symm h2.symm
    · obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
      exact nothing h1.symm h2.symm

/-! ### The send side, function by function -/

theorem take_setSlice_zero {α : Type _} (l t : List α) (h : t.length ≤ l.length) :
    (l.setSlice! 0 t).take t.length = t := by
  simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add,
    Nat.min_eq_left h, List.take_length]
  exact List.take_left

theorem copy_part_ok {room bytes room₁ : Slice U8} {done count : Usize}
    (h : over.copy_part room bytes done = ok (count, room₁)) :
    room₁.length = room.length ∧ count.val ≤ room.length ∧
    (count.val ≠ 0 → done.val + count.val ≤ bytes.length) ∧
    room₁.val.take count.val = (bytes.val.drop done.val).take count.val := by
  unfold over.copy_part at h
  dsimp only at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    simp
  · rename_i hlt
    simp only [ge_iff_le, UScalar.le_equiv, Slice.len_val, Slice.length, not_le] at hlt
    obtain ⟨left, hleft, h⟩ := bind_ok_inv h
    have hleft := sub_ok hleft
    simp only [Slice.len_val, Slice.length] at hleft
    obtain ⟨cnt, hcnt, h⟩ := bind_ok_inv h
    have hcnt : cnt.val ≤ left.val ∧ cnt.val ≤ room.val.length := by
      split at hcnt <;> cases Result.ok_injective hcnt
      · rename_i hl; simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at hl ⊢; omega
      · rename_i hl; simp only [UScalar.lt_equiv, Slice.len_val, Slice.length, not_lt] at hl
        simp only [Slice.len_val, Slice.length]; omega
    obtain ⟨⟨s₁, back⟩, hs₁, h⟩ := bind_ok_inv h
    simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at hs₁
    split at hs₁
    swap
    · rename_i hno; exact absurd (by simpa using hcnt.2) hno
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hs₁)
    obtain ⟨i₃, hi₃, h⟩ := bind_ok_inv h
    have hi₃ := add_ok hi₃
    obtain ⟨s₂, hs₂, h⟩ := bind_ok_inv h
    simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
      core.slice.index.SliceIndexRangeUsizeSlice.index] at hs₂
    split at hs₂
    swap
    · rename_i hno
      exact absurd (by simp only [UScalar.le_equiv, Slice.length]; constructor <;> omega) hno
    cases Result.ok_injective hs₂
    obtain ⟨s₃, hs₃, h⟩ := bind_ok_inv h
    simp only [core.slice.Slice.copy_from_slice] at hs₃
    split at hs₃
    · cases Result.ok_injective hs₃
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have hpart : (bytes.val.slice done.val i₃.val) = (bytes.val.drop done.val).take cnt.val := by
        simp only [List.slice, hi₃, Nat.add_sub_cancel_left]
      refine ⟨by simp, hcnt.2, fun _ => by simp only [Slice.length]; omega, ?_⟩
      simp only [Slice.from_val, hpart]
      have hl : ((bytes.val.drop done.val).take cnt.val).length = cnt.val := by
        simp only [List.length_take, List.length_drop]; omega
      have key := take_setSlice_zero room.val _ (show ((bytes.val.drop done.val).take cnt.val).length ≤ room.val.length by rw [hl]; exact hcnt.2)
      rw [hl] at key
      exact key
    · exact absurd hs₃ fail_not_ok

theorem bytes_det {sp : fictionet_core.byte_stream.octets.Octets B} {s s' : Slice U8}
    (h : fictionet_core.byte_stream.octets.Octets.bytes asRef sp = ok s)
    (h' : fictionet_core.byte_stream.octets.Octets.bytes asRef sp = ok s') : s = s' := by
  rw [h] at h'
  exact Result.ok_injective h'

theorem sat_sub_val (x y : Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val,
    BitVec.toNat_ofNat]
  rw [Nat.zero_max]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  simp only [UScalar.val] at this
  omega

/-- A SEND on slot `s` the provider refused, or answered that the slot names
no stream (`Refused` or `Gone`, never `Waits`): made from a state reached
with `log` and then the first calls of `ops`, of at most as many octets as
the front of the free room the adapter was shown there
(`writable_front_mut`) and wrote in. -/
def Refused (ip : InPlace P S N) (cs : Calls P S Unit T I C) (side : S → Side)
    (en : over.Ending N) (p₀ : P) (s : S) (log : List (Side × Op)) (ops : List Op) : Prop :=
  ∃ q₀ q pre now n x c q' room room' back, pre <+: ops ∧
    Reached ip cs side (Ends en) p₀ q₀ (log ++ tagged (side s) pre) ∧
    ip.writable_front_mut q₀ s = ok (some room, back) ∧ room'.length = room.length ∧
    n.val ≤ room'.length ∧ q = back (some room') ∧
    cs.call q now s (.Send n x) = ok (c, q') ∧ ((∃ e, c = .Refused e) ∨ (∃ e, c = .Gone e))

/-- A call on slot `s` that `isCall` picks out, answered by the provider with
something other than `Waits` (`Taken`, `Gone` or `Refused`): made from a
state reached with `log` and then the first calls of `ops`. -/
def Answered (ip : InPlace P S N) (cs : Calls P S Unit T I C) (side : S → Side)
    (en : over.Ending N) (p₀ : P) (s : S) (log : List (Side × Op)) (ops : List Op)
    (isCall : Call Unit → Prop) : Prop :=
  ∃ q pre now c r q', pre <+: ops ∧
    Reached ip cs side (Ends en) p₀ q (log ++ tagged (side s) pre) ∧ isCall c ∧
    cs.call q now s c = ok (r, q') ∧ ∀ w, r ≠ .Waits w

/-- A SEND, of any count. -/
def IsSend (c : Call Unit) : Prop := ∃ n, c = .Send n ()

theorem Refused.extend {side : S → Side} {p₀ : P} {s : S} {log : List (Side × Op)}
    {ops : List Op} (h : Refused ip cs side en p₀ s log ops) (more : List Op) :
    Refused ip cs side en p₀ s log (ops ++ more) := by
  obtain ⟨q₀, q, pre, now, n, x, c, q', room, room', back, hpre, hq, hw, hl, hn, hb, hc, hne⟩ := h
  exact ⟨q₀, q, pre, now, n, x, c, q', room, room', back, hpre.trans (List.prefix_append _ _), hq,
    hw, hl, hn, hb, hc, hne⟩

theorem Refused.shift {side : S → Side} {p₀ : P} {s : S} {log : List (Side × Op)}
    {ops₁ ops₂ : List Op} (h : Refused ip cs side en p₀ s (log ++ tagged (side s) ops₁) ops₂) :
    Refused ip cs side en p₀ s log (ops₁ ++ ops₂) := by
  obtain ⟨q₀, q, pre, now, n, x, c, q', room, room', back, hpre, hq, hw, hl, hn, hb, hc, hne⟩ := h
  refine ⟨q₀, q, ops₁ ++ pre, now, n, x, c, q', room, room', back,
    (List.prefix_append_right_inj _).mpr hpre, ?_, hw, hl, hn, hb, hc, hne⟩
  simpa [tagged_append] using hq

theorem Answered.extend {side : S → Side} {p₀ : P} {s : S} {log : List (Side × Op)}
    {ops : List Op} {isCall : Call Unit → Prop} (h : Answered ip cs side en p₀ s log ops isCall)
    (more : List Op) : Answered ip cs side en p₀ s log (ops ++ more) isCall := by
  obtain ⟨q, pre, now, c, r, q', hpre, hq, hc, hcall, hne⟩ := h
  exact ⟨q, pre, now, c, r, q', hpre.trans (List.prefix_append _ _), hq, hc, hcall, hne⟩

theorem Answered.shift {side : S → Side} {p₀ : P} {s : S} {log : List (Side × Op)}
    {ops₁ ops₂ : List Op} {isCall : Call Unit → Prop}
    (h : Answered ip cs side en p₀ s (log ++ tagged (side s) ops₁) ops₂ isCall) :
    Answered ip cs side en p₀ s log (ops₁ ++ ops₂) isCall := by
  obtain ⟨q, pre, now, c, r, q', hpre, hq, hc, hcall, hne⟩ := h
  refine ⟨q, ops₁ ++ pre, now, c, r, q', (List.prefix_append_right_inj _).mpr hpre, ?_, hc, hcall,
    hne⟩
  simpa [tagged_append] using hq

/-- One step of the held write: as much of it as the front of the free
room takes, SENT. A write with nothing left is done; a SEND answered `Waits`
leaves it held; one answered `Refused` or `Gone` drops it (`Refused`). A
held write with octets left is kept as it was, and the loop stops, unless
the provider answered its SEND with something other than `Waits`
(`Answered`). -/
theorem write_some_ok {side : S → Side} {p₀ : P} {o o' : over.Over S B} {p p' : P}
    {now : fictionet_core.Time} {going : Bool} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    (h : over.Over.write_some asRef cl ip cs o p now = ok (going, o', p')) :
    o'.slot = o.slot ∧ o'.control = o.control ∧
    ∃ ops, Reached ip cs side (Ends en) p₀ p' (log ++ tagged (side o.slot) ops) ∧
      (∀ op ∈ ops, ∃ t, op = .send t) ∧
      (∀ rest, Held asRef o rest → rest ≠ [] →
        (going = false ∧ o'.out = o.out ∧ o'.done = o.done ∧ ops = []) ∨
        Answered ip cs side en p₀ o.slot log ops IsSend) ∧
      ∀ sl ws d, SendInv asRef o sl ws d → ∃ d', SendInv asRef o' (sl ++ sent ops) ws (d || d') ∧
        (d' = true → Refused ip cs side en p₀ o.slot log ops ∧ going = false ∧
          (d = false → List.IsPrefix (sl ++ sent ops) ws.flatten)) := by
  unfold over.Over.write_some at h
  cases hout : o.out with
  | none =>
    rw [hout] at h
    obtain ⟨⟨oo, left⟩, hm, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
    refine ⟨rfl, rfl, [], by simpa using hr, by simp, fun rest hrest hne => ?_,
      fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
    · unfold Held at hrest
      rw [hout] at hrest
      exact absurd hrest hne
    · simpa using SendInv.of_out_none (o' := ({ o with out := none } : over.Over S B)) hout rfl hinv
  | some sp =>
    rw [hout] at h
    obtain ⟨⟨oo, left⟩, hm, h⟩ := bind_ok_inv h
    dsimp only at hm
    obtain ⟨s, hs, hm⟩ := bind_ok_inv hm
    obtain ⟨l₁, hl₁, hm⟩ := bind_ok_inv hm
    have hl₁ := lift_ok hl₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm)
    have hlv : l₁.val = s.val.length - o.done.val := by
      rw [hl₁, sat_sub_val]
      simp
    -- The held write is `s`.
    have before : ∀ sl ws d, SendInv asRef o sl ws d → o.control = none ∧ ∃ ws₀ s₀,
        ws = ws₀ ++ [s.val] ∧ Sends ws₀ s₀ ∧ o.done.val ≤ s.val.length ∧
        sl = s₀ ++ s.val.take o.done.val ∧ (d = false → s₀ = ws₀.flatten) := by
      intro sl ws d hinv
      unfold SendInv at hinv
      rw [hout] at hinv
      obtain ⟨hctl, ws₀, s₀, w, hw, hws, hs₀, hd, hsl, h₀⟩ := hinv
      have hw' : w = s.val := hw.unique ⟨s, hs, rfl⟩
      subst hw'
      exact ⟨hctl, ws₀, s₀, hws, hs₀, hd, hsl, h₀⟩
    have rest_of : ∀ rest, Held asRef o rest → rest = s.val.drop o.done.val := by
      intro rest hrest
      unfold Held at hrest
      rw [hout] at hrest
      obtain ⟨w, hw, rfl⟩ := hrest
      rw [hw.unique ⟨s, hs, rfl⟩]
    simp only [uncurry_apply_pair] at h
    split at h
    · -- Nothing left to send: the write is done.
      rename_i hz
      have hz : l₁.val = 0 := by simp [hz]
      obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, rfl, [], by simpa using hr, by simp, fun rest hrest hne => ?_,
        fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
      · rw [rest_of rest hrest] at hne
        exact absurd (List.drop_eq_nil_of_le (by omega)) hne
      · obtain ⟨-, ws₀, s₀, rfl, hs₀, -, hsl, h₀⟩ := before sl ws d hinv
        have hwhole : s.val.take o.done.val = s.val := List.take_of_length_le (by omega)
        unfold SendInv
        simp only [sent_nil, List.append_nil, Bool.or_false]
        rw [hsl, hwhole]
        exact ⟨Sends.snoc hs₀ (List.prefix_refl _), fun hd₀ => by rw [h₀ hd₀]; simp⟩
    · rename_i hz
      have hz : l₁.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by simpa using h0))
      obtain ⟨⟨p₁, count⟩, hm2, h⟩ := bind_ok_inv h
      obtain ⟨⟨o₁, back⟩, hwf, hm2⟩ := bind_ok_inv hm2
      -- The write stays held and nothing is SENT.
      have kept : ∀ {p₂ : P}, Reached ip cs side (Ends en) p₀ p₂ log →
          ({ o with out := some sp } : over.Over S B).slot = o.slot ∧
          ({ o with out := some sp } : over.Over S B).control = o.control ∧ ∃ ops,
          Reached ip cs side (Ends en) p₀ p₂ (log ++ tagged (side o.slot) ops) ∧
          (∀ op ∈ ops, ∃ t, op = .send t) ∧
          (∀ rest, Held asRef o rest → rest ≠ [] →
            (false = false ∧ ({ o with out := some sp } : over.Over S B).out = some sp ∧
              ({ o with out := some sp } : over.Over S B).done = o.done ∧ ops = []) ∨
            Answered ip cs side en p₀ o.slot log ops IsSend) ∧
          ∀ sl ws d, SendInv asRef o sl ws d → ∃ d',
            SendInv asRef ({ o with out := some sp } : over.Over S B) (sl ++ sent ops) ws (d || d') ∧
            (d' = true → Refused ip cs side en p₀ o.slot log ops ∧ false = false ∧
              (d = false → List.IsPrefix (sl ++ sent ops) ws.flatten)) := by
        intro p₂ hr₂
        refine ⟨rfl, rfl, [], by simpa using hr₂, by simp,
          fun _ _ _ => .inl ⟨rfl, rfl, rfl, rfl⟩, fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
        simpa using SendInv.congr (o' := ({ o with out := some sp } : over.Over S B)) hout.symm rfl rfl
          hinv
      cases o₁ with
      | none =>
        simp only [uncurry_apply_pair] at hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm2)
        obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
        exact kept (Reached.write hr hwf (by simp) (fun _ => rfl))
      | some room =>
        simp only [uncurry_apply_pair] at hm2
        obtain ⟨bs, hbs, hm2⟩ := bind_ok_inv hm2
        obtain ⟨⟨c₁, room₁⟩, hcp, hm2⟩ := bind_ok_inv hm2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hm2)
        have hbs' : s = bs := bytes_det hs hbs
        subst hbs'
        obtain ⟨hlen, hle, hdone, htake⟩ := copy_part_ok hcp
        simp only [uncurry_apply_pair] at h
        have hwr : Reached ip cs side (Ends en) p₀ (back (some room₁)) log :=
          Reached.write hr hwf (by intro r hr'; cases hr'; exact ⟨room₁, rfl, hlen⟩) (by simp)
        split at h
        · obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
          exact kept hwr
        · rename_i hc
          have hc : c₁.val ≠ 0 := by
            intro h0; apply hc; exact UScalar.eq_of_val_eq (by simpa using h0)
          obtain ⟨i, hi, h⟩ := bind_ok_inv h
          have hi := lift_ok hi
          obtain ⟨⟨answer, p₂⟩, hcall, h⟩ := bind_ok_inv h
          have hn : i.val = c₁.val := by rw [hi]; exact cast_u64 c₁
          have hd := hdone hc
          simp only [Slice.length] at hd
          -- The SEND, answered other than `Waits`.
          have answered : ∀ {c : Called (Call Unit) C} {p₃ : P},
              cs.call (back (some room₁)) now o.slot (Call.Send i ()) = ok (c, p₃) →
              (∀ w, c ≠ .Waits w) → ∀ ops, Answered ip cs side en p₀ o.slot log ops IsSend :=
            fun hc₃ hne ops => ⟨back (some room₁), [], now, _, _, _, List.nil_prefix,
              by simpa using hwr, ⟨i, rfl⟩, hc₃, hne⟩
          -- A SEND refused, or on a slot that names no stream, drops the write.
          have dropped : ∀ {c : Called (Call Unit) C},
              cs.call (back (some room₁)) now o.slot (Call.Send i ()) = ok (c, p₂) →
              ((∃ e, c = .Refused e) ∨ (∃ e, c = .Gone e)) →
              ({ o with out := none } : over.Over S B).slot = o.slot ∧
              ({ o with out := none } : over.Over S B).control = o.control ∧ ∃ ops,
              Reached ip cs side (Ends en) p₀ p₂ (log ++ tagged (side o.slot) ops) ∧
              (∀ op ∈ ops, ∃ t, op = .send t) ∧
              (∀ rest, Held asRef o rest → rest ≠ [] →
                (false = false ∧ ({ o with out := none } : over.Over S B).out = some sp ∧
                  ({ o with out := none } : over.Over S B).done = o.done ∧ ops = []) ∨
                Answered ip cs side en p₀ o.slot log ops IsSend) ∧
              ∀ sl ws d, SendInv asRef o sl ws d → ∃ d',
                SendInv asRef ({ o with out := none } : over.Over S B) (sl ++ sent ops) ws (d || d') ∧
                (d' = true → Refused ip cs side en p₀ o.slot log ops ∧ false = false ∧
                  (d = false → List.IsPrefix (sl ++ sent ops) ws.flatten)) := by
            intro c hc₂ hrg
            have hne : c ≠ .Taken := by rcases hrg with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp
            have hnw : ∀ w, c ≠ .Waits w := by
              intro w; rcases hrg with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp
            refine ⟨rfl, rfl, [], by simpa using Reached.untaken hwr hc₂ hne, by simp,
              fun _ _ _ => .inr (answered hc₂ hnw _), fun sl ws d hinv => ⟨true, ?_, fun _ => ?_⟩⟩
            · obtain ⟨-, ws₀, s₀, rfl, hs₀, -, hsl, -⟩ := before sl ws d hinv
              unfold SendInv
              simp only [List.append_nil, sent_nil, Bool.or_true]
              rw [hsl]
              exact ⟨Sends.snoc hs₀ (List.take_prefix _ _), fun h => absurd h (by simp)⟩
            · refine ⟨⟨p, back (some room₁), [], now, i, (), c, p₂, room, room₁, back, List.nil_prefix,
                by simpa using hr, hwf, hlen, by rw [hn, hlen]; exact hle, rfl, hc₂, hrg⟩, rfl,
                fun hd₀ => ?_⟩
              -- What was SENT before the drop: every earlier write, then a prefix of this one.
              obtain ⟨-, ws₀, s₀, rfl, -, -, hsl, h₀⟩ := before sl ws d hinv
              rw [sent_nil, List.append_nil, hsl, h₀ hd₀]
              simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
              exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
          cases answer with
          | Taken =>
            simp only [uncurry_apply_pair] at h
            obtain ⟨i₁, hi₁, h⟩ := bind_ok_inv h
            have hi₁ := add_ok hi₁
            have hreach := Reached.send (n := i) (x := ()) hr hwf hlen (by rw [hn, hlen]; exact hle)
              rfl hcall
            have hsent : room₁.val.take i.val = (s.val.drop o.done.val).take c₁.val := by
              rw [hn, htake]
            have key : ∀ sl s₀ : List U8, sl = s₀ ++ s.val.take o.done.val →
                sl ++ sent [.send (room₁.val.take i.val)] = s₀ ++ s.val.take i₁.val := by
              intro sl s₀ hsl
              rw [hsl, sent_send, hsent, hi₁, List.take_add, List.append_assoc]
            have hans := answered hcall (by simp)
            split at h
            · -- The rest of the write SENT: it is done.
              rename_i hge
              simp only [ge_iff_le, UScalar.le_equiv] at hge
              obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
              refine ⟨rfl, rfl, [.send (room₁.val.take i.val)], by simpa [tagged] using hreach,
                by simp, fun _ _ _ => .inr (hans _), fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
              obtain ⟨-, ws₀, s₀, rfl, hs₀, -, hsl, h₀⟩ := before sl ws d hinv
              have hwhole : s.val.take i₁.val = s.val := List.take_of_length_le (by omega)
              unfold SendInv
              simp only [Bool.or_false]
              rw [key sl s₀ hsl, hwhole]
              refine ⟨Sends.snoc hs₀ (List.prefix_refl _), fun hd₀ => ?_⟩
              rw [h₀ hd₀]
              simp
            · -- Part of the write SENT: the rest stays held.
              rename_i hge
              simp only [ge_iff_le, UScalar.le_equiv, not_le] at hge
              obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
              refine ⟨rfl, rfl, [.send (room₁.val.take i.val)], by simpa [tagged] using hreach,
                by simp, fun _ _ _ => .inr (hans _), fun sl ws d hinv => ⟨false, ?_, by simp⟩⟩
              obtain ⟨hctl, ws₀, s₀, rfl, hs₀, -, hsl, h₀⟩ := before sl ws d hinv
              unfold SendInv
              simp only [Bool.or_false]
              exact ⟨hctl, ws₀, s₀, s.val, ⟨s, hs, rfl⟩, rfl, hs₀, by omega, key sl s₀ hsl, h₀⟩
          | Waits t =>
            obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
            exact kept (Reached.untaken hwr hcall (by simp))
          | Gone e =>
            obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
            exact dropped hcall (.inr ⟨e, rfl⟩)
          | Refused e =>
            obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
            exact dropped hcall (.inl ⟨e, rfl⟩)

/-- A held write is read (`Octets::bytes`) by every step of it that returns. -/
theorem write_some_reads {o o' : over.Over S B} {p p' : P} {now : fictionet_core.Time}
    {going : Bool} (h : over.Over.write_some asRef cl ip cs o p now = ok (going, o', p'))
    {sp : fictionet_core.byte_stream.octets.Octets B} (hout : o.out = some sp) :
    ∃ w, Reads asRef sp w := by
  unfold over.Over.write_some at h
  rw [hout] at h
  obtain ⟨⟨oo, left⟩, hm, -⟩ := bind_ok_inv h
  dsimp only at hm
  obtain ⟨s, hs, -⟩ := bind_ok_inv hm
  exact ⟨s.val, s, hs, rfl⟩

/-- The held control called: CLOSE for a finish or a close, ABORT for an
abort, logged when the provider took it. Taken, refused, or on a slot that
names no stream, it is no longer held; answered `Waits`, it stays held and
the loop stops. -/
theorem carry_control_ok {side : S → Side} {p₀ : P} {o o' : over.Over S B} {p p' : P}
    {now : fictionet_core.Time} {going : Bool} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    (h : over.Over.carry_control asRef cl ip cs o p now = ok (going, o', p')) :
    o'.slot = o.slot ∧ o'.out = o.out ∧ o'.done = o.done ∧ ∃ ops,
      Reached ip cs side (Ends en) p₀ p' (log ++ tagged (side o.slot) ops) ∧
      (∀ op ∈ ops, op = .close ∨ op = .abort) ∧
      List.Sublist (ops ++ heldOp o'.control) (heldOp o.control) ∧
      ∀ c, o.control = some c → (going = false ∧ o'.control = o.control ∧ ops = []) ∨
        Answered ip cs side en p₀ o.slot log ops (· = controlCall c) := by
  unfold over.Over.carry_control at h
  cases hc : o.control with
  | none =>
    rw [hc] at h
    obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
    exact ⟨rfl, rfl, rfl, [], by simpa using hr, by simp, by simp [hc], fun c hc' => by simp at hc'⟩
  | some c =>
    rw [hc] at h
    obtain ⟨call, hcall₀, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, p₁⟩, hcall, h⟩ := bind_ok_inv h
    have hcc : call = controlCall c := by
      cases c <;> exact (Result.ok_injective hcall₀).symm
    subst hcc
    have ans : (∀ w, r ≠ .Waits w) → ∀ ops c', some c = some c' →
        Answered ip cs side en p₀ o.slot log ops (· = controlCall c') := by
      intro hne ops c' hc'
      cases hc'
      exact ⟨p, [], now, controlCall c, r, p₁, List.nil_prefix, by simpa using hr, rfl, hcall, hne⟩
    cases r with
    | Taken =>
      cases c <;> obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      · exact ⟨rfl, rfl, rfl, [.close], by simpa [tagged] using Reached.close hr hcall, by simp,
          List.Sublist.refl _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩
      · exact ⟨rfl, rfl, rfl, [.close], by simpa [tagged] using Reached.close hr hcall, by simp,
          List.Sublist.refl _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩
      · exact ⟨rfl, rfl, rfl, [.abort], by simpa [tagged] using Reached.abort hr hcall, by simp,
          List.Sublist.refl _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩
    | Waits w =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, rfl, rfl, [], by simpa using Reached.untaken hr hcall (by simp), by simp, ?_,
        fun _ _ => .inl ⟨rfl, hc, rfl⟩⟩
      rw [hc]
      exact List.Sublist.refl _
    | Gone e =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      exact ⟨rfl, rfl, rfl, [], by simpa using Reached.untaken hr hcall (by simp), by simp,
        List.nil_sublist _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩
    | Refused e =>
      obtain ⟨rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
      exact ⟨rfl, rfl, rfl, [], by simpa using Reached.untaken hr hcall (by simp), by simp,
        List.nil_sublist _, fun c' hc' => .inr (ans (by simp) _ c' hc')⟩

/-- The user's next command, held: a write to copy, or a control to call. -/
theorem next_command_ok {o o' : over.Over S B} {u u' : E} {going : Bool}
    (hout : o.out = none) (hctl : o.control = none)
    (h : over.Over.next_command asRef cl src o u = ok (going, o', u')) :
    o'.slot = o.slot ∧ ∃ acts,
      Acts sm rm src u acts u' ∧ (∀ a ∈ acts, (∃ c, a = .gave c) ∨ a = .idle) ∧
      heldOp o'.control = acts.flatMap control ∧
      (∀ sp, o'.out = some sp → going = true ∧ acts = [.gave (.Write sp)]) ∧
      (o'.out = none → ∀ a ∈ acts, ∀ sp, a ≠ .gave (.Write sp)) ∧
      ∀ sl ws d, SendInv asRef o sl ws d → ∀ ws', WritesOf asRef acts ws' →
        SendInv asRef o' sl (ws ++ ws') d := by
  unfold over.Over.next_command at h
  obtain ⟨⟨oc, u₁⟩, hn, h⟩ := bind_ok_inv h
  cases oc with
  | none =>
    obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
    refine ⟨rfl, [.idle], .idle hn (.nil _), by simp, by simp [hctl, heldOp, control],
      fun sp h' => by simp [hout] at h', fun _ => by simp, fun sl ws d hinv ws' hw => ?_⟩
    rw [WritesOf.none (by simp) hw]
    simpa using hinv
  | some dc =>
    cases dc with
    | Write span =>
      obtain ⟨hg, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, [.gave (.Write span)], .gave hn (.nil _), by simp,
        by simp [hctl, heldOp, control], fun sp h' => ?_, fun h' => by simp at h',
        fun sl ws d hinv ws' hw => ?_⟩
      · simp only [Option.some.injEq] at h'
        subst h'
        exact ⟨by subst hg; rfl, rfl⟩
      cases hw with
      | write hr' hw' =>
        cases hw'
        · rename_i w
          unfold SendInv at hinv ⊢
          rw [hout] at hinv
          exact ⟨hctl, ws, sl, w, hr', rfl, hinv.1, by simp, by simp, hinv.2⟩
      | other hne _ => exact absurd rfl (hne _)
    | FinishWrite =>
      obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, [.gave .FinishWrite], .gave hn (.nil _), by simp, by simp [heldOp, control],
        fun sp h' => by simp [hout] at h', fun _ => by simp, fun sl ws d hinv ws' hw => ?_⟩
      rw [WritesOf.none (by simp) hw, List.append_nil]
      exact hinv.of_out_none hout hout
    | Close =>
      obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, [.gave .Close], .gave hn (.nil _), by simp, by simp [heldOp, control],
        fun sp h' => by simp [hout] at h', fun _ => by simp, fun sl ws d hinv ws' hw => ?_⟩
      rw [WritesOf.none (by simp) hw, List.append_nil]
      exact hinv.of_out_none hout hout
    | Abort =>
      obtain ⟨-, rfl, rfl⟩ := by simpa using Result.ok_injective h
      refine ⟨rfl, [.gave .Abort], .gave hn (.nil _), by simp, by simp [heldOp, control],
        fun sp h' => by simp [hout] at h', fun _ => by simp, fun sl ws d hinv ws' hw => ?_⟩
      rw [WritesOf.none (by simp) hw, List.append_nil]
      exact hinv.of_out_none hout hout

/-- What the loop `down` gives: the user's commands, in order, and the calls
the adapter made for them. Every CLOSE and ABORT is the one made for a held
control: the one held when the loop began, then those the user gave; the
control held at the end comes after them. -/
def DownPost (ip : InPlace P S N) (cs : Calls P S Unit T I C) (en : over.Ending N)
    (side : S → Side) (p₀ : P) (o : over.Over S B) (u : E) (p : P)
    (r : over.Over S B × E × P) : Prop :=
  ∀ log, Reached ip cs side (Ends en) p₀ p log →
  r.1.slot = o.slot ∧ ∃ ops acts,
    Reached ip cs side (Ends en) p₀ r.2.2 (log ++ tagged (side o.slot) ops) ∧
    Acts sm rm src u acts r.2.1 ∧ (∀ a ∈ acts, (∃ c, a = .gave c) ∨ a = .idle) ∧
    (∀ op ∈ ops, (∃ t, op = .send t) ∨ op = .close ∨ op = .abort) ∧
    List.Sublist (ops.filter isControl ++ heldOp r.1.control)
      (heldOp o.control ++ acts.flatMap control) ∧
    (∃ ws', WritesOf asRef acts ws') ∧
    ∀ sl ws d, SendInv asRef o sl ws d → ∀ ws', WritesOf asRef acts ws' →
      ∃ d', SendInv asRef r.1 (sl ++ sent ops) (ws ++ ws') (d || d') ∧
        (d' = true → Refused ip cs side en p₀ o.slot log ops ∧
          (d = false → List.IsPrefix (sl ++ sent ops) (ws ++ ws').flatten))

theorem is_some_false {α : Type _} {x : Option α} (h : ¬ core.option.Option.is_some x = true) :
    x = none := by
  cases x with
  | none => rfl
  | some _ => simp [core.option.Option.is_some] at h

/-- The user's writes and controls down, in order, while the provider takes
them. A loop that is not going returns at once; one that is going reads a
held write's octets. -/
theorem down_loop_ok {side : S → Side} {p₀ : P} (now : fictionet_core.Time) :
    ∀ (o : over.Over S B) (u : E) (p : P) (going : Bool) (r : over.Over S B × E × P),
      over.Over.down_loop asRef cl src ip cs o u p now going = ok r →
      (going = false → r = (o, u, p)) ∧
      (going = true → ∀ sp, o.out = some sp → ∃ w, Reads asRef sp w) ∧
      DownPost (asRef := asRef) (sm := sm) (rm := rm) (src := src) ip cs en side p₀ o u p r := by
  apply over.Over.down_loop.fixpoint_induct asRef cl src ip cs now
    (fun f => ∀ o u p going r, f o u p going = ok r →
      (going = false → r = (o, u, p)) ∧
      (going = true → ∀ sp, o.out = some sp → ∃ w, Reads asRef sp w) ∧
      DownPost (asRef := asRef) (sm := sm) (rm := rm) (src := src) ip cs en side p₀ o u p r)
  · exact admissible4 _
  · intro f ih o u p going r h
    dsimp only at h
    split at h
    · rename_i hgo
      have notf : going = false → r = (o, u, p) := fun hf => absurd (hgo.symm.trans hf) (by simp)
      split at h
      · -- A write held: some of it SENT.
        obtain ⟨⟨going₁, o₁, p₁⟩, hws, h⟩ := bind_ok_inv h
        refine ⟨notf, fun _ sp hsp => write_some_reads hws hsp, fun log hr => ?_⟩
        obtain ⟨hslot₁, hctl₁, ops₁, hr₁, hops₁, -, hs₁⟩ := write_some_ok hr hws
        have hf₁ : ops₁.filter isControl = [] := by
          rw [List.filter_eq_nil_iff]
          intro op hop
          obtain ⟨t, rfl⟩ := hops₁ op hop
          simp [isControl]
        cases going₁ with
        | false =>
          -- The loop stops after this step.
          obtain rfl := (ih _ _ _ _ _ h).1 rfl
          refine ⟨hslot₁, ops₁, [], hr₁, .nil _, by simp, fun op hop => .inl (hops₁ op hop), ?_,
            ⟨[], .nil⟩, ?_⟩
          · simp only [hf₁, hctl₁, List.nil_append, List.flatMap_nil, List.append_nil]
            exact List.Sublist.refl _
          · intro sl ws d hinv ws' hw
            cases hw
            obtain ⟨d₁, hinv₁, hd₁⟩ := hs₁ sl ws d hinv
            refine ⟨d₁, by simpa using hinv₁, fun hd => ?_⟩
            obtain ⟨href, -, hpre⟩ := hd₁ hd
            exact ⟨href, fun hd0 => by simpa using hpre hd0⟩
        | true =>
          obtain ⟨hslot₂, ops₂, acts₂, hr₂, ha₂, hg₂, hops₂, hc₂, hw₂, hs₂⟩ :=
            (ih _ _ _ _ _ h).2.2 _ hr₁
          rw [hslot₁] at hr₂ hs₂
          refine ⟨hslot₂.trans hslot₁, ops₁ ++ ops₂, acts₂, ?_, ha₂, hg₂, ?_, ?_, hw₂, ?_⟩
          · simpa [tagged_append] using hr₂
          · intro op hop
            rcases List.mem_append.mp hop with hop | hop
            · exact .inl (hops₁ op hop)
            · exact hops₂ op hop
          · rw [hctl₁] at hc₂
            simpa [List.filter_append, hf₁] using hc₂
          · intro sl ws d hinv ws' hw
            obtain ⟨d₁, hinv₁, hd₁⟩ := hs₁ sl ws d hinv
            -- A write dropped stops the loop: this one was not.
            have hd₁f : d₁ = false := by
              cases d₁ with
              | false => rfl
              | true => exact absurd (hd₁ rfl).2.1 (by simp)
            subst hd₁f
            obtain ⟨d₂, hinv₂, hd₂⟩ := hs₂ _ _ _ hinv₁ ws' hw
            refine ⟨d₂, by simpa [List.append_assoc] using hinv₂, fun hd => ?_⟩
            obtain ⟨href, hpre⟩ := hd₂ hd
            exact ⟨href.shift, fun hd0 => by simpa [List.append_assoc] using hpre (by simpa using hd0)⟩
      · rename_i hns
        have hout : o.out = none := is_some_false hns
        have noread : going = true → ∀ sp, o.out = some sp → ∃ w, Reads asRef sp w := by
          intro _ sp hsp
          rw [hout] at hsp
          cases hsp
        split at h
        · -- A control held: called.
          obtain ⟨⟨going₁, o₁, p₁⟩, hcc, h⟩ := bind_ok_inv h
          refine ⟨notf, noread, fun log hr => ?_⟩
          obtain ⟨hslot₁, hout₁, -, ops₁, hr₁, hops₁, hsub₁, -⟩ := carry_control_ok hr hcc
          obtain ⟨hslot₂, ops₂, acts₂, hr₂, ha₂, hg₂, hops₂, hc₂, hw₂, hs₂⟩ :=
            (ih _ _ _ _ _ h).2.2 _ hr₁
          rw [hslot₁] at hr₂ hs₂
          have hf₁ : ops₁.filter isControl = ops₁ := by
            rw [List.filter_eq_self]
            intro op hop
            rcases hops₁ op hop with rfl | rfl <;> rfl
          have hs0 : sent ops₁ = [] := by
            simp only [sent, List.flatMap_eq_nil_iff]
            intro op hop
            rcases hops₁ op hop with rfl | rfl <;> rfl
          refine ⟨hslot₂.trans hslot₁, ops₁ ++ ops₂, acts₂, ?_, ha₂, hg₂, ?_, ?_, hw₂, ?_⟩
          · simpa [tagged_append] using hr₂
          · intro op hop
            rcases List.mem_append.mp hop with hop | hop
            · exact .inr (hops₁ op hop)
            · exact hops₂ op hop
          · rw [List.filter_append, hf₁, List.append_assoc]
            have h₃ := hsub₁.append (List.Sublist.refl (acts₂.flatMap control))
            rw [List.append_assoc] at h₃
            exact ((List.Sublist.refl ops₁).append hc₂).trans h₃
          · intro sl ws d hinv ws' hw
            obtain ⟨d₂, hinv₂, hd₂⟩ := hs₂ sl ws d (hinv.of_out_none hout (hout₁.trans hout)) ws' hw
            refine ⟨d₂, by simpa [hs0] using hinv₂, fun hd => ⟨(hd₂ hd).1.shift, fun hd0 => ?_⟩⟩
            simpa [hs0] using (hd₂ hd).2 hd0
        · -- Nothing held: the user's next command.
          rename_i hnc'
          have hctl : o.control = none := is_some_false hnc'
          obtain ⟨⟨going₁, o₁, u₁⟩, hnc, h⟩ := bind_ok_inv h
          refine ⟨notf, noread, fun log hr => ?_⟩
          obtain ⟨hslot₁, acts₁, ha₁, hg₁, hheld₁, hwr₁, hnw₁, hs₁⟩ :=
            next_command_ok (sm := sm) (rm := rm) hout hctl hnc
          have ihh := ih _ _ _ _ _ h
          obtain ⟨hslot₂, ops₂, acts₂, hr₂, ha₂, hg₂, hops₂, hc₂, ⟨ws₂, hw₂⟩, hs₂⟩ := ihh.2.2 _ hr
          rw [hslot₁] at hr₂ hs₂
          refine ⟨hslot₂.trans hslot₁, ops₂, acts₁ ++ acts₂, hr₂, ha₁.append ha₂, ?_, hops₂, ?_, ?_,
            ?_⟩
          · intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact hg₁ a ha
            · exact hg₂ a ha
          · rw [hctl, List.flatMap_append, ← hheld₁]
            simpa [heldOp] using hc₂
          · -- The write the user gave, if any, is read by the loop's next step.
            cases hO : o₁.out with
            | none => exact ⟨ws₂, by simpa using (WritesOf.of_none (hnw₁ hO)).append hw₂⟩
            | some sp =>
              obtain ⟨hg1, hacts⟩ := hwr₁ sp hO
              obtain ⟨w, hw⟩ := ihh.2.1 hg1 sp hO
              exact ⟨w :: ws₂, by rw [hacts]; exact .write hw hw₂⟩
          · intro sl ws d hinv ws' hw
            obtain ⟨x, y, rfl, hx, hy⟩ := WritesOf.append_inv hw
            obtain ⟨d₂, hinv₂, hd₂⟩ := hs₂ _ _ _ (hs₁ sl ws d hinv x hx) y hy
            refine ⟨d₂, by simpa [List.append_assoc] using hinv₂, fun hd => ⟨(hd₂ hd).1, fun hd0 => ?_⟩⟩
            simpa [List.append_assoc] using (hd₂ hd).2 hd0
    · rename_i hng
      cases Result.ok_injective h
      refine ⟨fun _ => rfl, fun hg => absurd hg hng, fun log hr => ?_⟩
      refine ⟨rfl, [], [], by simpa using hr, .nil _, by simp, by simp, by simp, ⟨[], .nil⟩,
        fun sl ws d hinv ws' hw => ⟨false, ?_, by simp⟩⟩
      cases hw
      simpa using hinv

include sm rm in
/-- What the loop `down` does with a held write or control: unless the
provider answered its call with something other than `Waits`, it is kept as
it was. -/
theorem down_keeps {side : S → Side} {p₀ : P} (now : fictionet_core.Time)
    {o : over.Over S B} {u : E} {p : P} {r : over.Over S B × E × P}
    (h : over.Over.down_loop asRef cl src ip cs o u p now true = ok r)
    {log : List (Side × Op)} (hr : Reached ip cs side (Ends en) p₀ p log) :
    ∃ ops, Reached ip cs side (Ends en) p₀ r.2.2 (log ++ tagged (side o.slot) ops) ∧
      (∀ rest, Held asRef o rest → rest ≠ [] →
        (r.1.out = o.out ∧ r.1.done = o.done ∧ r.1.control = o.control) ∨
        Answered ip cs side en p₀ o.slot log ops IsSend) ∧
      (∀ c, o.out = none → o.control = some c →
        (r.1.out = o.out ∧ r.1.done = o.done ∧ r.1.control = o.control) ∨
        Answered ip cs side en p₀ o.slot log ops (· = controlCall c)) := by
  have hall := (down_loop_ok (asRef := asRef) (sm := sm) (rm := rm) (src := src) (en := en)
    (side := side) (p₀ := p₀) now o u p true r h).2.2 log hr
  obtain ⟨-, opsA, _, hrA, -⟩ := hall
  rw [over.Over.down_loop.eq_1, ite_eq_left rfl] at h
  dsimp only at h
  -- The loop after its first step.
  have stop : ∀ {o₁ : over.Over S B} {p₁ : P},
      over.Over.down_loop asRef cl src ip cs o₁ u p₁ now false = ok r → r = (o₁, u, p₁) := by
    intro o₁ p₁ h'
    rw [over.Over.down_loop.eq_1, ite_eq_right Bool.false_ne_true] at h'
    exact (Result.ok_injective h').symm
  split at h
  · -- A write held.
    rename_i hsome
    obtain ⟨⟨going₁, o₁, p₁⟩, hws, h⟩ := bind_ok_inv h
    obtain ⟨hslot₁, hctl₁, ops₁, hr₁, -, hk₁, -⟩ := write_some_ok hr hws
    obtain ⟨-, ops₂, _, hr₂, -⟩ :=
      (down_loop_ok (asRef := asRef) (sm := sm) (rm := rm) (src := src) (en := en) (side := side)
        (p₀ := p₀) now _ _ _ _ _ h).2.2 _ hr₁
    refine ⟨ops₁ ++ ops₂, ?_, fun rest hrest hne => ?_, fun c hout _ => ?_⟩
    · rw [hslot₁] at hr₂
      simpa [tagged_append] using hr₂
    · rcases hk₁ rest hrest hne with ⟨rfl, hout₁, hdone₁, rfl⟩ | hans
      · rw [stop h]
        exact .inl ⟨hout₁, hdone₁, hctl₁⟩
      · exact .inr (hans.extend ops₂)
    · simp [hout, core.option.Option.is_some] at hsome
  · rename_i hns
    have hout : o.out = none := is_some_false hns
    have nowrite : ∀ rest, Held asRef o rest → rest ≠ [] → False := by
      intro rest hrest hne
      unfold Held at hrest
      rw [hout] at hrest
      exact hne hrest
    split at h
    · -- A control held.
      obtain ⟨⟨going₁, o₁, p₁⟩, hcc, h⟩ := bind_ok_inv h
      obtain ⟨hslot₁, hout₁, hdone₁, ops₁, hr₁, -, -, hk₁⟩ := carry_control_ok hr hcc
      obtain ⟨-, ops₂, _, hr₂, -⟩ :=
        (down_loop_ok (asRef := asRef) (sm := sm) (rm := rm) (src := src) (en := en) (side := side)
          (p₀ := p₀) now _ _ _ _ _ h).2.2 _ hr₁
      rw [hslot₁] at hr₂
      refine ⟨ops₁ ++ ops₂, by simpa [tagged_append] using hr₂,
        fun rest hrest hne => (nowrite rest hrest hne).elim, fun c _ hc => ?_⟩
      rcases hk₁ c hc with ⟨rfl, hctl₁, rfl⟩ | hans
      · rw [stop h]
        exact .inl ⟨hout₁, hdone₁, hctl₁⟩
      · exact .inr (hans.extend ops₂)
    · -- Nothing held.
      rename_i hnc
      have hctl : o.control = none := is_some_false hnc
      refine ⟨opsA, hrA, fun rest hrest hne => (nowrite rest hrest hne).elim, fun c _ hc => ?_⟩
      rw [hctl] at hc
      cases hc

/-- `Ended` is fed after every `Data`: no `Data` follows an `Ended`. -/
def EndedLast {B : Type} (acts : List (Act B)) : Prop :=
  ∀ pre e post, acts = pre ++ .fed (.Ended e) :: post → ∀ sp, Act.fed (.Data sp) ∉ post

theorem endedLast_of {B : Type} {a b : List (Act B)}
    (ha : ∀ x ∈ a, ∀ e, x ≠ .fed (.Ended e)) (hb : ∀ x ∈ b, ∀ sp, x ≠ .fed (.Data sp)) :
    EndedLast (a ++ b) := by
  intro pre e post h sp hmem
  rcases List.append_eq_append_iff.mp h with ⟨a', rfl, hb'⟩ | ⟨c', hc', hpost⟩
  · exact hb _ (by rw [hb']; exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem)) sp rfl
  · cases c' with
    | nil =>
      simp only [List.nil_append] at hpost
      exact hb _ (by rw [← hpost]; exact List.mem_cons_of_mem _ hmem) sp rfl
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hpost
      exact ha _ (by rw [hc', ← hpost.1]; simp) e rfl

/-- **One poll.** For any provider of the stream (`ip`, `cs`) and any user
(`sm`, `rm`, `src`), a poll that returned `ok`:
1. below, is a run of the provider from any state it reached with `log` to
   the state the poll returns, reached with `log ++ Δ`, every entry of `Δ`
   at the adapter's own slot;
2. above, is a run of the user through exactly the events it was fed and
   the commands it gave, in order (`acts`), where
   * the octets of the `Data` events fed, in order, are exactly what `Δ`
     RECEIVEd, and the poll answers how many;
   * `Ended` is fed exactly when `Δ` logs the end, and after every `Data`;
   * every CLOSE and ABORT `Δ` logs is the one the adapter made for a held
     control, in order: the control held when the poll began, then the
     `FinishWrite`, `Close` or `Abort` the user gave; the control held
     after the poll comes after every one `Δ` logs;
   * every `Write` the user gave reads (`Octets::bytes`): the loop down
     reads a held write's octets before it SENDs any;
   * the send side keeps `SendInv`: with `ws'` the octets of the writes the
     user gave in this poll, what was SENT after the poll is, write by
     write, a prefix of each write; a write is dropped (`d'`) only when the
     provider answered a SEND of this poll `Refused` or `Gone`
     (`Refused`), never on `Waits`, of at most the free room it showed;
     the poll then stops, and if no write was dropped before, what was SENT
     is a prefix of all that was written.

`RoomLaw` and `MakeLaw` are the two laws taken of the user and of the
world. -/
theorem poll_run (roomLaw : RoomLaw sm rm) (makeLaw : MakeLaw asRef mk)
    {side : S → Side} {p₀ p : P} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    {o : over.Over S B} {u : E} {m : M} {now : fictionet_core.Time}
    {taken : U64} {o' : over.Over S B} {u' : E} {p' : P} {m' : M}
    (h : over.Over.poll asRef cl sm rm src ip cs en mk o u p m now = ok (taken, o', u', p', m')) :
    o'.slot = o.slot ∧ ∃ Δ acts,
      Reached ip cs side (Ends en) p₀ p' (log ++ Δ) ∧ (∀ x ∈ Δ, x.1 = side o.slot) ∧
      Acts sm rm src u acts u' ∧
      DataOf asRef acts (received (atEnd (side o.slot) Δ)) ∧
      taken.val = (received (atEnd (side o.slot) Δ)).length ∧
      ((∃ e, Act.fed (.Ended e) ∈ acts) ↔ (side o.slot, Op.ended) ∈ Δ) ∧
      EndedLast acts ∧
      List.Sublist ((atEnd (side o.slot) Δ).filter isControl ++ heldOp o'.control)
        (heldOp o.control ++ acts.flatMap control) ∧
      (∃ ws', WritesOf asRef acts ws') ∧
      ∀ ws d, SendInv asRef o (sent (atEnd (side o.slot) log)) ws d →
        ∀ ws', WritesOf asRef acts ws' →
        ∃ d', SendInv asRef o' (sent (atEnd (side o.slot) (log ++ Δ))) (ws ++ ws') (d || d') ∧
          (d' = true → Refused ip cs side en p₀ o.slot log (atEnd (side o.slot) Δ) ∧
            (d = false →
              List.IsPrefix (sent (atEnd (side o.slot) (log ++ Δ))) (ws ++ ws').flatten)) := by
  unfold over.Over.poll at h
  obtain ⟨⟨t₁, u₁, p₁, m₁⟩, hup, h⟩ := bind_ok_inv h
  obtain ⟨ops₁, acts₁, hr₁, ha₁, hd₁, ht₁, hf₁, hro₁⟩ :=
    up_loop_ok (src := src) roomLaw makeLaw o now _ _ _ _ _ _ hup log hr
  obtain ⟨⟨o₁, u₂⟩, hend, h⟩ := bind_ok_inv h
  obtain ⟨hs₁, hout₁, hdone₁, hctl₁, ops₂, acts₂, hr₂, ha₂, hend₂⟩ :=
    end_ok (src := src) roomLaw hr₁ hend
  obtain ⟨⟨o₂, u₃⟩, hrep, h⟩ := bind_ok_inv h
  obtain ⟨hs₂, hout₂, hdone₂, hctl₂, acts₃, ha₃, hrep₃⟩ := report_ok (src := src) roomLaw hrep
  obtain ⟨⟨o₃, u₄, p₂⟩, hdown, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
  have hr₂' : Reached ip cs side (Ends en) p₀ p₁ (log ++ tagged (side o.slot) (ops₁ ++ ops₂)) := by
    simpa [tagged_append] using hr₂
  obtain ⟨hs₃, ops₄, acts₄, hr₄, ha₄, hg₄, hops₄, hc₄, hw₄, hsend₄⟩ :=
    (down_loop_ok (asRef := asRef) (sm := sm) (rm := rm) (src := src) (en := en) (side := side)
      (p₀ := p₀) now o₂ u₃ p₁ true _ hdown).2.2 (log ++ tagged (side o.slot) (ops₁ ++ ops₂)) hr₂'
  rw [hs₂, hs₁] at hr₄ hsend₄
  rw [hs₂, hs₁] at hs₃
  -- The calls of this poll at the slot.
  have hops₂ : ∀ op ∈ ops₂, op = .ended := by
    rcases hend₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  have hacts₂ : ∀ a ∈ acts₂, ∃ e, a = .fed (.Ended e) := by
    rcases hend₂ with ⟨-, rfl⟩ | ⟨-, e, rfl⟩ <;> simp
  refine ⟨hs₃, tagged (side o.slot) (ops₁ ++ ops₂ ++ ops₄), acts₁ ++ acts₂ ++ acts₃ ++ acts₄,
    by simpa [tagged_append] using hr₄, fun x hx => by
      simp only [tagged, List.mem_map] at hx
      obtain ⟨op, -, rfl⟩ := hx
      rfl, ha₁.append (ha₂.append (ha₃.append ha₄)) |>
      fun h => by simpa [List.append_assoc] using h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [atEnd_tagged]
  · -- The octets up are the octets RECEIVEd.
    have hr₂0 : received ops₂ = [] := by
      rcases hend₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    have hr₄0 : received ops₄ = [] := by
      simp only [received, List.flatMap_eq_nil_iff]
      intro op hop
      rcases hops₄ op hop with ⟨t, rfl⟩ | rfl | rfl <;> rfl
    have hrest : DataOf asRef (acts₂ ++ acts₃ ++ acts₄) [] := by
      apply DataOf.none
      intro a ha sp heq
      subst heq
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨e, he⟩ := hacts₂ _ ha; cases he
        · rcases hrep₃ _ ha with he | he | ⟨f, he⟩ <;> cases he
      · rcases hg₄ _ ha with ⟨c, he⟩ | he <;> cases he
    simpa [List.append_assoc, hr₂0, hr₄0] using hd₁.append hrest
  · have hr₂0 : received ops₂ = [] := by
      rcases hend₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    have hr₄0 : received ops₄ = [] := by
      simp only [received, List.flatMap_eq_nil_iff]
      intro op hop
      rcases hops₄ op hop with ⟨t, rfl⟩ | rfl | rfl <;> rfl
    simp [ht₁, hr₂0, hr₄0]
  · -- `Ended` is fed exactly when the end is logged.
    constructor
    · rintro ⟨e, he⟩
      rcases hend₂ with ⟨rfl, rfl⟩ | ⟨rfl, -⟩
      · exfalso
        simp only [List.append_nil, List.mem_append] at he
        rcases he with (he | he) | he
        · obtain ⟨sp, hsp⟩ := hf₁ _ he; cases hsp
        · rcases hrep₃ _ he with h' | h' | ⟨f, h'⟩ <;> cases h'
        · rcases hg₄ _ he with ⟨c, h'⟩ | h' <;> cases h'
      · simp [tagged]
    · intro he
      simp only [tagged, List.mem_map, Prod.mk.injEq, true_and] at he
      obtain ⟨op, hop, rfl⟩ := he
      rcases List.mem_append.mp hop with hop | hop
      · rcases List.mem_append.mp hop with hop | hop
        · obtain ⟨os, hos⟩ := hro₁ _ hop; cases hos
        · rcases hend₂ with ⟨rfl, -⟩ | ⟨-, e, rfl⟩
          · cases hop
          · exact ⟨e, by simp⟩
      · rcases hops₄ _ hop with ⟨t, h'⟩ | h' | h' <;> cases h'
  · -- No `Data` after `Ended`.
    have := endedLast_of (a := acts₁) (b := acts₂ ++ acts₃ ++ acts₄)
      (by intro x hx e he; subst he; obtain ⟨sp, hsp⟩ := hf₁ _ hx; cases hsp)
      (by
        intro x hx sp he
        subst he
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨e, he⟩ := hacts₂ _ hx; cases he
          · rcases hrep₃ _ hx with h' | h' | ⟨f, h'⟩ <;> cases h'
        · rcases hg₄ _ hx with ⟨c, h'⟩ | h' <;> cases h')
    simpa [List.append_assoc] using this
  · -- CLOSE and ABORT come from the user's controls.
    have h₁ : ops₁.filter isControl = [] := by
      rw [List.filter_eq_nil_iff]
      intro op hop
      obtain ⟨os, rfl⟩ := hro₁ op hop
      simp [isControl]
    have h₂ : ops₂.filter isControl = [] := by
      rw [List.filter_eq_nil_iff]
      intro op hop
      rw [hops₂ op hop]
      simp [isControl]
    have hc : (acts₁ ++ acts₂ ++ acts₃).flatMap control = [] := by
      rw [List.flatMap_eq_nil_iff]
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨sp, rfl⟩ := hf₁ _ ha; rfl
        · obtain ⟨e, rfl⟩ := hacts₂ _ ha; rfl
      · rcases hrep₃ _ ha with rfl | rfl | ⟨f, rfl⟩ <;> rfl
    have : (acts₁ ++ acts₂ ++ acts₃ ++ acts₄).flatMap control = acts₄.flatMap control := by
      rw [List.flatMap_append, hc, List.nil_append]
    rw [this, List.filter_append, List.filter_append, h₁, h₂, ← hctl₁, ← hctl₂]
    simpa using hc₄
  · -- The writes the user gave are read.
    obtain ⟨ws₄, hw₄'⟩ := hw₄
    have hx : WritesOf asRef (acts₁ ++ acts₂ ++ acts₃) [] := WritesOf.of_none (by
      intro a ha sp he
      subst he
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨sp', h'⟩ := hf₁ _ ha; cases h'
        · obtain ⟨e, h'⟩ := hacts₂ _ ha; cases h'
      · rcases hrep₃ _ ha with h' | h' | ⟨f, h'⟩ <;> cases h')
    exact ⟨ws₄, by simpa using hx.append hw₄'⟩
  · -- The send side.
    intro ws d hinv ws' hw
    rw [atEnd_append, atEnd_tagged, sent_append]
    generalize sent (atEnd (side o.slot) log) = sl at hinv ⊢
    obtain ⟨x, y, rfl, hx, hy⟩ := WritesOf.append_inv hw
    have hx0 : x = [] := WritesOf.none (by
      intro a ha sp he
      subst he
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨sp', h'⟩ := hf₁ _ ha; cases h'
        · obtain ⟨e, h'⟩ := hacts₂ _ ha; cases h'
      · rcases hrep₃ _ ha with h' | h' | ⟨f, h'⟩ <;> cases h') hx
    subst hx0
    have hinv₂ : SendInv asRef o₂ sl ws d :=
      hinv.congr (hout₂.trans hout₁) (hdone₂.trans hdone₁) (hctl₂.trans hctl₁)
    obtain ⟨d', hinv', hd'⟩ := hsend₄ sl ws d hinv₂ y hy
    have hs0 : sent (ops₁ ++ ops₂) = [] := by
      simp only [sent, List.flatMap_eq_nil_iff]
      intro op hop
      rcases List.mem_append.mp hop with hop | hop
      · obtain ⟨os, rfl⟩ := hro₁ op hop; rfl
      · rw [hops₂ op hop]
    refine ⟨d', ?_, fun hd => ⟨(hd' hd).1.shift, fun hd0 => ?_⟩⟩
    · rw [sent_append, hs0]
      simpa using hinv'
    · rw [sent_append, hs0]
      simpa using (hd' hd).2 hd0

/-- **Nothing held is lost to a `Waits`.** For any provider and any user, a
poll that returned `ok`, from a state the provider reached with `log`, is a
run of the provider to the state it returns, with `log ++ Δ` (`Δ` at the
adapter's slot), in which:
* a held write with octets left to send (`Held`) is kept as it was (`out`,
  `done` and `control` unchanged) unless the provider answered a SEND of the
  poll with something other than `Waits` (`Answered`);
* a held control, with no write held, is kept as it was unless the provider
  answered its CLOSE or ABORT (`controlCall`) with something other than
  `Waits`.
So when the provider answers `Waits`, what was held stays held, to be tried
again at the next poll. -/
theorem poll_keeps_held (roomLaw : RoomLaw sm rm) (makeLaw : MakeLaw asRef mk)
    {side : S → Side} {p₀ p : P} {log : List (Side × Op)}
    (hr : Reached ip cs side (Ends en) p₀ p log)
    {o : over.Over S B} {u : E} {m : M} {now : fictionet_core.Time}
    {taken : U64} {o' : over.Over S B} {u' : E} {p' : P} {m' : M}
    (h : over.Over.poll asRef cl sm rm src ip cs en mk o u p m now = ok (taken, o', u', p', m')) :
    ∃ Δ, Reached ip cs side (Ends en) p₀ p' (log ++ tagged (side o.slot) Δ) ∧
      (∀ rest, Held asRef o rest → rest ≠ [] →
        (o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control) ∨
        Answered ip cs side en p₀ o.slot log Δ IsSend) ∧
      (∀ c, o.out = none → o.control = some c →
        (o'.out = o.out ∧ o'.done = o.done ∧ o'.control = o.control) ∨
        Answered ip cs side en p₀ o.slot log Δ (· = controlCall c)) := by
  unfold over.Over.poll at h
  obtain ⟨⟨t₁, u₁, p₁, m₁⟩, hup, h⟩ := bind_ok_inv h
  obtain ⟨ops₁, _, hr₁, _⟩ :=
    up_loop_ok (src := src) roomLaw makeLaw o now _ _ _ _ _ _ hup log hr
  obtain ⟨⟨o₁, u₂⟩, hend, h⟩ := bind_ok_inv h
  obtain ⟨hs₁, hout₁, hdone₁, hctl₁, ops₂, _, hr₂, _⟩ := end_ok (src := src) roomLaw hr₁ hend
  obtain ⟨⟨o₂, u₃⟩, hrep, h⟩ := bind_ok_inv h
  obtain ⟨hs₂, hout₂, hdone₂, hctl₂, _⟩ := report_ok (src := src) roomLaw hrep
  obtain ⟨⟨o₃, u₄, p₂⟩, hdown, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := by simpa using Result.ok_injective h
  have hr₂' : Reached ip cs side (Ends en) p₀ p₁ (log ++ tagged (side o.slot) (ops₁ ++ ops₂)) := by
    simpa [tagged_append] using hr₂
  have hout := hout₂.trans hout₁
  have hdone := hdone₂.trans hdone₁
  have hctl := hctl₂.trans hctl₁
  obtain ⟨ops₄, hr₄, hw₄, hc₄⟩ :=
    down_keeps (asRef := asRef) (sm := sm) (rm := rm) (src := src) (en := en) (side := side)
      (p₀ := p₀) now hdown hr₂'
  rw [hs₂, hs₁] at hr₄ hw₄ hc₄
  refine ⟨ops₁ ++ ops₂ ++ ops₄, by simpa [tagged_append] using hr₄, fun rest hrest hne => ?_,
    fun c hn hc => ?_⟩
  · rcases hw₄ rest (hrest.congr hout hdone) hne with ⟨h₁, h₂, h₃⟩ | hans
    · exact .inl ⟨h₁.trans hout, h₂.trans hdone, h₃.trans hctl⟩
    · exact .inr hans.shift
  · rcases hc₄ c (hout.trans hn) (hctl.trans hc) with ⟨h₁, h₂, h₃⟩ | hans
    · exact .inl ⟨h₁.trans hout, h₂.trans hdone, h₃.trans hctl⟩
    · exact .inr hans.shift

end Poll

/-! ## The hypotheses hold: a poll over the in-memory pipe -/

namespace Example

/-- The user's events. -/
abbrev Ev := fictionet_interface_byte_stream.Event (Slice U8)

/-- The user's buffers are slices, read as they are. -/
def asRefS : core.convert.AsRef (Slice U8) (Slice U8) := { as_ref := fun s => ok s }

/-- A user that keeps every event it is stepped with. -/
def userSM : fictionet_codec.machine.SM (List Ev) (fictionet_codec.machine.Up Ev) where
  step := fun src u _ i => do
    let (o, i₁) ← src.next i
    match o with
    | some ev => ok (none, u ++ [ev], i₁)
    | none => ok (none, u, i₁)

/-- It always has room. -/
def userRoom : fictionet_codec.machine.Room (List Ev) (fictionet_codec.machine.Up Ev) :=
  { room := fun _ => ok true, room_for := fun _ _ => ok true }

/-- It gives no command. -/
def userSrc : fictionet_codec.machine.Source (List Ev)
    (fictionet_codec.machine.Down (fictionet_interface_byte_stream.Command (Slice U8))) where
  next := fun u => ok (none, u)
  ready := fun _ => ok (Slice.from [] (by simp))
  skip := fun u _ => ok u
  front := fun _ => ok none
  discard := fun u => ok u
  octets := fun _ => ok (Slice.from [] (by simp), Slice.from [] (by simp))

/-- The world makes a slice of the two parts, when it fits. -/
def world : over.Make Unit (Slice U8) where
  make := fun m a b =>
    if h : a.val.length + b.val.length ≤ Usize.max then
      ok (some (Slice.from (a.val ++ b.val) (by simpa using h)), m)
    else ok (none, m)

/-- The ring toward end `B`, holding the octet `G` (71). -/
def ring₀ : pipe.Ring 1#usize :=
  { octets := Array.make 1#usize [71#u8], start := 0#usize, held := 1#usize, writing := .Open }

/-- The ring toward end `A`, empty. -/
def ring₁ : pipe.Ring 1#usize :=
  { octets := Array.make 1#usize [0#u8], start := 0#usize, held := 0#usize, writing := .Open }

/-- A pipe of one octet with `G` ready at end `B`. -/
def pipe₀ : pipe.Pipe 1#usize := { rings := Array.make 2#usize [ring₀, ring₁], life := .Open }

/-- The adapter on end `B`, pieces of at most four octets. -/
def over₀ : over.Over pipe.End (Slice U8) :=
  { slot := .B, out := none, control := none, done := 0#usize, segment := 4#usize, sending := .Open,
    told := .Nothing, finish := .Untold }

abbrev inPl := pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus 1#usize
abbrev cls := pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError 1#usize
abbrev ending := pipe.Status.Insts.Fictionet_interface_streamsOverEnding

theorem lit_sub_1_0 : (1#usize - 0#usize) = ok 1#usize := usub_eq (by simp)
theorem lit_add_0_1 : (0#usize + 1#usize) = ok 1#usize := uadd_eq (by simp)
theorem lit_add_1_0 : (1#usize + 0#usize) = ok 1#usize := uadd_eq (by simp)

/-- The octet `G`, ready. -/
def sG : Slice U8 := Slice.from [71#u8] (by simp; scalar_tac)
/-- No octet. -/
def sE : Slice U8 := Slice.from [] (by simp)

theorem readable₀ :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable pipe₀ .B = ok (sG, sE) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable,
    pipe.Pipe.aborted, pipe₀, pipe.incoming, Array.index_usize, pipe.Ring.readable, ring₀,
    lit_sub_1_0, lit_add_0_1, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, sG, sE]

theorem len_sG : sG.len = 1#usize := UScalar.eq_of_val_eq (by simp [sG])

theorem len_sE : sE.len = 0#usize := UScalar.eq_of_val_eq (by simp [sE])

theorem idx_sG : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 1#usize } sG = ok sG := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, sG]

theorem idx_sE : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } sE = ok sE := by
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index, sE]

theorem make_sG : world.make () sG sE = ok (some sG, ()) := by
  have fits : sG.val.length + sE.val.length ≤ Usize.max := by simp [sG, sE]; scalar_tac
  simp only [world, fits, _root_.dite_true]
  simp [sG, sE]

theorem cut₀ : over.Over.cut asRefS (BuiltinClone _) inPl world over₀ pipe₀ () =
    ok (some (sG, 1#usize), ()) := by
  unfold over.Over.cut
  simp only [over₀, readable₀, bind_ok, uncurry_apply_pair, len_sG, len_sE, lit_add_1_0]
  simp [idx_sG, idx_sE, make_sG]

/-- The ring toward `B` once `G` was taken. -/
def ring₀' : pipe.Ring 1#usize := { ring₀ with start := 0#usize, held := 0#usize }

/-- The pipe once `B` took `G`. -/
def pipe₁ : pipe.Pipe 1#usize := { rings := Array.make 2#usize [ring₀', ring₁], life := .Open }

/-- The time of the poll. -/
def now₀ : fictionet_core.Time := (0#u64 : U64)

theorem lit_sub_1_1 : (1#usize - 1#usize) = ok 0#usize := usub_eq (by simp)

theorem cast_1_u64 : UScalar.cast .U64 (1#usize) = 1#u64 := UScalar.eq_of_val_eq (by
  rw [cast_u64]; simp)

theorem cast_0_u64 : UScalar.cast .U64 (0#usize) = 0#u64 := UScalar.eq_of_val_eq (by
  rw [cast_u64]; simp)

theorem cast_1_usize : UScalar.cast .Usize (1#u64) = 1#usize := UScalar.eq_of_val_eq (by
  rw [UScalar.cast_val_eq]; simp)

theorem idx_first {A : Type} (a b : A) :
    Array.index_usize (Array.make 2#usize [a, b]) 0#usize = ok a := by
  simp [Array.index_usize]

theorem mut₀ {A : Type} (a b : A) :
    Array.index_mut_usize (Array.make 2#usize [a, b]) 0#usize =
      ok (a, fun x => Array.make 2#usize [x, b]) := by
  simp only [Array.index_mut_usize, idx_first, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq, true_and]
  funext x
  apply Std.Array.ext
  simp [Array.set_val_eq]

theorem receive₀ : pipe.Ring.receive ring₀ 1#u64 = ok (none, ring₀') := by
  simp [pipe.Ring.receive, ring₀, ring₀', lift, cast_1_u64, cast_1_usize, lit_sub_1_0, lit_sub_1_1]

theorem slot₀ : over₀.slot = .B := rfl

theorem call₀ : pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call
    pipe₀ now₀ .B (Call.Receive 1#u64) = ok (Called.Taken, pipe₁) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsCallsEndTupleTupleStatusError.call,
    pipe.Pipe.aborted, pipe₀, pipe.Pipe.serve, pipe.incoming, mut₀, receive₀, pipe₁]

/-- The span handed up: `G`, in the world's buffer. -/
def o₁ : fictionet_core.byte_stream.octets.Octets (Slice U8) :=
  .Range { bytes := sG, start := 0#usize, «end» := 1#usize }

theorem new₀ : fictionet_core.byte_stream.octets.Octets.new asRefS sG = ok o₁ := by
  simp [fictionet_core.byte_stream.octets.Octets.new, fictionet_core.piece.Piece.new, asRefS, o₁,
    len_sG]

theorem step₀ (u : List Ev) (ev : Ev) (now : fictionet_core.Time) :
    userSM.step (one (Slice U8)) u now (some ev) = ok (none, u ++ [ev], none) := by
  simp [userSM, over.One.Insts.Fictionet_codecMachineSource.next, core.option.Option.take]

theorem piece₁ : over.Over.piece asRefS (BuiltinClone _) userSM userRoom inPl cls world over₀ []
    pipe₀ () now₀ = ok (1#u64, [.Data o₁], pipe₁, ()) := by
  unfold over.Over.piece
  simp only [userRoom, bind_ok, ite_true, cut₀, lift, cast_1_u64, uncurry_apply_pair, slot₀,
    call₀, new₀, step₀, List.nil_append]

theorem lit_add_0_0 : (0#usize + 0#usize) = ok 0#usize := uadd_eq (by simp)
theorem lit_add64_0_1 : (0#u64 + 1#u64) = ok 1#u64 := uadd_eq (by simp)
theorem lit_add64_1_0 : (1#u64 + 0#u64) = ok 1#u64 := uadd_eq (by simp)

theorem readable₁ :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable pipe₁ .B = ok (sE, sE) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.readable,
    pipe.Pipe.aborted, pipe₁, pipe.incoming, Array.index_usize, pipe.Ring.readable, ring₀', ring₀,
    lit_sub_1_0, lit_add_0_0, core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, Array.to_slice, sE]

theorem cut₁ : over.Over.cut asRefS (BuiltinClone _) inPl world over₀ pipe₁ () = ok (none, ()) := by
  unfold over.Over.cut
  simp [over₀, readable₁, len_sE, lit_add_0_0]

theorem piece₂ (u : List Ev) : over.Over.piece asRefS (BuiltinClone _) userSM userRoom inPl cls world
    over₀ u pipe₁ () now₀ = ok (0#u64, u, pipe₁, ()) := by
  unfold over.Over.piece
  simp only [userRoom, bind_ok, ite_true, cut₁, uncurry_apply_pair]

theorem up₀ : over.Over.up asRefS (BuiltinClone _) userSM userRoom inPl cls world over₀ [] pipe₀ ()
    now₀ = ok (1#u64, [.Data o₁], pipe₁, ()) := by
  simp only [over.Over.up]
  rw [over.Over.up_loop.eq_1]
  simp only [ite_true, piece₁, bind_ok, uncurry_apply_pair, lit_add64_0_1]
  rw [over.Over.up_loop.eq_1]
  simp only [piece₂, bind_ok, uncurry_apply_pair, lit_add64_1_0]
  rw [over.Over.up_loop.eq_1]
  simp

theorem idx_second {A : Type} (a b : A) :
    Array.index_usize (Array.make 2#usize [a, b]) 1#usize = ok b := by
  simp [Array.index_usize]

/-- STATUS at `B` once `G` was taken: nothing ready, nothing queued, open. -/
def info₁ : pipe.Status := { ready := 0#u64, queued := 0#u64, ending := .Open }

theorem status₁ :
    pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status pipe₁ .B = ok (some info₁) := by
  simp [pipe.Pipe.Insts.Fictionet_interface_streamsInPlaceEndStatus.status, pipe.Pipe.aborted,
    pipe₁, pipe.Pipe.info, pipe.incoming, pipe.outgoing, idx_first, idx_second, ring₀', ring₀, ring₁,
    lift, cast_0_u64, info₁]

theorem end₁ (u : List Ev) : over.Over.end asRefS (BuiltinClone _) userSM userRoom inPl ending over₀ u
    pipe₁ now₀ = ok (over₀, u) := by
  unfold over.Over.end
  simp [over₀, status₁, pipe.Status.Insts.Fictionet_interface_streamsOverEnding.ended, info₁]

theorem report₁ (u : List Ev) : over.Over.report asRefS (BuiltinClone _) userSM userRoom inPl ending
    over₀ u pipe₁ now₀ = ok (over₀, u) := by
  unfold over.Over.report over.Over.report_finish
  simp [over₀, status₁, pipe.Status.Insts.Fictionet_interface_streamsOverEnding.queued, info₁]

theorem down₁ (u : List Ev) : over.Over.down asRefS (BuiltinClone _) userSrc inPl cls over₀ u pipe₁
    now₀ = ok (over₀, u, pipe₁) := by
  simp only [over.Over.down]
  rw [over.Over.down_loop.eq_1]
  simp [over₀, over.Over.next_command, userSrc]
  rw [over.Over.down_loop.eq_1]
  simp

/-- The poll: `G` goes up. -/
theorem poll₀ : over.Over.poll asRefS (BuiltinClone _) userSM userRoom userSrc inPl cls ending world
    over₀ [] pipe₀ () now₀ = ok (1#u64, over₀, [.Data o₁], pipe₁, ()) := by
  unfold over.Over.poll
  simp only [up₀, end₁, report₁, down₁, bind_ok, uncurry_apply_pair]

/-- The pipe's ends as the stream's. -/
def sideP : pipe.End → Side
  | .A => .a
  | .B => .b

/-- The user takes the event it is stepped with. -/
theorem roomLaw : RoomLaw userSM userRoom := by
  intro u now ev x u₁ rest _ h
  rw [step₀] at h
  have h' := Result.ok_injective h
  simp only [Prod.mk.injEq] at h'
  exact h'.2.2.symm

/-- The world's buffer reads as the two parts. -/
theorem makeLaw : MakeLaw asRefS world := by
  intro m a b buf m' h
  simp only [world] at h
  split at h
  · obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    cases h1
    exact ⟨_, rfl, by simp⟩
  · obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h)
    cases h1

/-- The events this user was fed, in order. -/
def fedOf : List (Act (Slice U8)) → List Ev
  | [] => []
  | .fed ev :: acts => ev :: fedOf acts
  | _ :: acts => fedOf acts

/-- This user keeps exactly the events it was fed. -/
theorem acts_user {u u' : List Ev} {acts : List (Act (Slice U8))}
    (h : Acts userSM userRoom userSrc u acts u') : u' = u ++ fedOf acts := by
  induction h with
  | nil => simp [fedOf]
  | fed _ hs _ ih =>
    rw [step₀] at hs
    obtain ⟨-, h₁⟩ := Prod.mk.inj (Result.ok_injective hs)
    obtain ⟨rfl, -⟩ := Prod.mk.inj h₁
    simp [fedOf, ih]
  | gave hn _ _ =>
    simp only [userSrc] at hn
    cases (Prod.mk.inj (Result.ok_injective hn)).1
  | idle hn _ ih =>
    simp only [userSrc] at hn
    cases (Prod.mk.inj (Result.ok_injective hn)).2
    simp [fedOf, ih]

theorem reads_o₁ : Reads asRefS o₁ [71#u8] := by
  refine ⟨sG, ?_, by simp [sG]⟩
  simp [o₁, fictionet_core.byte_stream.octets.Octets.bytes,
    fictionet_core.piece.Piece.Insts.CoreConvertAsRefSliceU8.as_ref, asRefS, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeUsizeSlice.get, sG]

/-- With `Data o₁` the only event fed, the octets of the `Data` events are `G`. -/
theorem data_of_one {acts : List (Act (Slice U8))} {os : List U8} (h : DataOf asRefS acts os) :
    ∀ pre, fedOf acts = pre → (pre = [.Data o₁] → os = [71#u8]) ∧ (pre = [] → os = []) := by
  induction h with
  | nil => intro pre hp; subst hp; simp [fedOf]
  | data hr _ ih =>
    intro pre hp
    subst hp
    refine ⟨fun h => ?_, fun h => by simp [fedOf] at h⟩
    simp only [fedOf, List.cons.injEq, Event.Data.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    rw [hr.unique reads_o₁, (ih _ rfl).2 hrest, List.append_nil]
  | @other a os acts hn _ ih =>
    intro pre hp
    subst hp
    cases a with
    | fed ev =>
      cases ev with
      | Data sp => exact absurd rfl (hn sp)
      | _ =>
        refine ⟨fun h => ?_, fun h => by simp [fedOf] at h⟩
        simp [fedOf] at h
    | gave c => exact ih _ rfl
    | idle => exact ih _ rfl

/-- **The statement is not vacuous.** Over the in-memory pipe, with `G`
ready at end `B`, and the user above that keeps what it is fed: both laws
hold, the pipe's state is reached, the send side starts in `SendInv`, the
poll returns `ok` having handed `G` up, and `poll_run` then says the
provider RECEIVEd exactly `G` at `B`, and that the user's run fed it as
`Data`. -/
theorem poll_pipe :
    RoomLaw userSM userRoom ∧ MakeLaw asRefS world ∧
    Reached inPl cls sideP (Ends ending) pipe₀ pipe₀ [] ∧
    SendInv asRefS over₀ (sent (atEnd (sideP over₀.slot) [])) [] false ∧
    over.Over.poll asRefS (BuiltinClone _) userSM userRoom userSrc inPl cls ending world
      over₀ [] pipe₀ () now₀ = ok (1#u64, over₀, [.Data o₁], pipe₁, ()) ∧
    ∃ Δ acts, Reached inPl cls sideP (Ends ending) pipe₀ pipe₁ Δ ∧
      Acts userSM userRoom userSrc [] acts [.Data o₁] ∧
      DataOf asRefS acts (received (atEnd .b Δ)) ∧ received (atEnd .b Δ) = [71#u8] := by
  have hr : Reached inPl cls sideP (Ends ending) pipe₀ pipe₀ [] := .start
  have hs : SendInv asRefS over₀ (sent (atEnd (sideP over₀.slot) [])) [] false :=
    SendInv.start over₀ rfl
  refine ⟨roomLaw, makeLaw, hr, hs, poll₀, ?_⟩
  obtain ⟨-, Δ, acts, hΔ, -, hacts, hdata, -⟩ := poll_run roomLaw makeLaw hr poll₀
  refine ⟨Δ, acts, by simpa using hΔ, hacts, hdata, ?_⟩
  have hu := acts_user hacts
  simp only [List.nil_append] at hu
  exact (data_of_one hdata _ hu.symm).1 rfl

end Example

end Streams.Over

#print axioms Streams.Over.poll_run
#print axioms Streams.Over.poll_keeps_held
#print axioms Streams.Over.Example.poll_pipe
