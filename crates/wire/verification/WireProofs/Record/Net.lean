module

public import WireProofs.Lemmas.Model

@[expose] public section

/-! # Field-indexed parts of a `Net`

Names every field of `NetModel.Net` (`NetPart`) and states when two network
machines agree on a part (`NetPart.Same`) or on every part outside a changed
list (`NetSameExcept`).
-/

namespace WireRecord

open NetModel

/-- Each stored field of `NetModel.Net`. -/
inductive NetPart where
  | config
  | lanes
  | firsts
  | at_
  | now
  | held
  | taken
  | delivered
  | drops
  deriving DecidableEq

/-- Two network machines agree on field `p`. -/
def NetPart.Same (p : NetPart) (a b : Net) : Prop :=
  match p with
  | .config => a.config = b.config
  | .lanes => a.lanes = b.lanes
  | .firsts => a.firsts = b.firsts
  | .at_ => a.«at» = b.«at»
  | .now => a.now = b.now
  | .held => a.held = b.held
  | .taken => a.taken = b.taken
  | .delivered => a.delivered = b.delivered
  | .drops => a.drops = b.drops

/-- Two network machines agree on every field outside `changed`. -/
def NetSameExcept (changed : List NetPart) (a b : Net) : Prop :=
  ∀ p : NetPart, p ∉ changed → p.Same a b

theorem NetSameExcept.config {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .config ∉ changed) : a.config = b.config :=
  h .config hp

theorem NetSameExcept.lanes {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .lanes ∉ changed) : a.lanes = b.lanes :=
  h .lanes hp

theorem NetSameExcept.firsts {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .firsts ∉ changed) : a.firsts = b.firsts :=
  h .firsts hp

theorem NetSameExcept.at_ {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .at_ ∉ changed) : a.«at» = b.«at» :=
  h .at_ hp

theorem NetSameExcept.now {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .now ∉ changed) : a.now = b.now :=
  h .now hp

theorem NetSameExcept.held {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .held ∉ changed) : a.held = b.held :=
  h .held hp

theorem NetSameExcept.taken {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .taken ∉ changed) : a.taken = b.taken :=
  h .taken hp

theorem NetSameExcept.delivered {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .delivered ∉ changed) : a.delivered = b.delivered :=
  h .delivered hp

theorem NetSameExcept.drops {changed : List NetPart} {a b : Net}
    (h : NetSameExcept changed a b) (hp : .drops ∉ changed) : a.drops = b.drops :=
  h .drops hp

end WireRecord
