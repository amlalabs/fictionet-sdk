import DnsEngine.Record.Resolver
import DnsEngine.Inv.Resolver.Def

/-! # Field-indexed frame for the resolver's run invariant

`InvPart` names the parts of the resolver state and draw log that `Inv`
clauses read, `InvFld` names the six fields of `Inv`, `inv_iff` checks both
directions against `Inv`, and `Inv.frame` keeps every clause that reads no
changed part. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResolverRecord

namespace DnsResolverInv

variable {L S A C Q P X : Usize}

/-- Parts of the resolver state and draw log that `Inv` clauses read. -/
inductive InvPart where
  | dns (p : DnsPart)
  | rows
  | draws
  deriving DecidableEq

/-- What it means for an `InvPart` to be preserved from `(d, s)` to `(d', s')`.
For `draws`, preservation means monotonicity (`∀ x ∈ d, x ∈ d'`). -/
def InvPart.Same (p : InvPart) (d d' : List (U16 × U16)) (s s' : Dns L S A C Q P X) : Prop :=
  match p with
  | .dns q => q.Same s s'
  | .rows => s'.lookups.rows = s.lookups.rows
  | .draws => ∀ x ∈ d, x ∈ d'

theorem InvPart.Same.refl (p : InvPart) (d : List (U16 × U16)) (s : Dns L S A C Q P X) :
    p.Same d d s s := by
  cases p with
  | dns q => exact DnsPart.Same.refl q s
  | rows => rfl
  | draws => exact fun _ h => h

/-- Parts of `Dns` that no `Inv` field reads. -/
def InvPart.unread : List InvPart :=
  [ .dns .now, .dns .connection_count, .dns .opening_count, .dns .client_credits,
    .dns .server_idle, .dns .lookups, .dns .rtts, .dns .connections, .dns .opening ]

/-- One constructor per field of `Inv`. -/
inductive InvFld where
  | config
  | cfgOk
  | queue
  | rows
  | draw
  | dims
  deriving DecidableEq

/-- Each field's exact statement. -/
def InvFld.holds (cfg : Config P X) (d : List (U16 × U16)) (s : Dns L S A C Q P X) : InvFld → Prop
  | .config => s.config = cfg
  | .cfgOk => CfgOk cfg
  | .queue => QGood cfg d s.output
  | .rows => RowsOk cfg s.lookups.rows
  | .draw => ∀ id port, s.draw = some (id, port) → (id, port) ∈ d
  | .dims => S.val ≤ 64 ∧ cfg.work_limit.val ≤ A.val

/-- Extract any field from `Inv`. -/
theorem Inv.field {cfg : Config P X} {d : List (U16 × U16)} {s : Dns L S A C Q P X}
    (h : Inv cfg d s) : ∀ f : InvFld, f.holds cfg d s
  | .config => h.config
  | .cfgOk => h.cfgOk
  | .queue => h.queue
  | .rows => h.rows
  | .draw => h.draw
  | .dims => h.dims

/-- Build `Inv` from all of its fields. -/
theorem Inv.ofFields {cfg : Config P X} {d : List (U16 × U16)} {s : Dns L S A C Q P X}
    (h : ∀ f : InvFld, f.holds cfg d s) : Inv cfg d s :=
  { config := h .config
    cfgOk := h .cfgOk
    queue := h .queue
    rows := h .rows
    draw := h .draw
    dims := h .dims }

/-- `Inv` is equivalent to holding every `InvFld`. -/
theorem inv_iff {cfg : Config P X} {d : List (U16 × U16)} {s : Dns L S A C Q P X} :
    Inv cfg d s ↔ ∀ f : InvFld, f.holds cfg d s :=
  ⟨Inv.field, Inv.ofFields⟩

/-- Which parts of the state and draw log each `Inv` field reads. -/
def InvFld.reads : InvFld → List InvPart
  | .config => [.dns .config]
  | .cfgOk => []
  | .queue => [.dns .output, .draws]
  | .rows => [.rows]
  | .draw => [.dns .draw, .draws]
  | .dims => []

/-- Whether field `f` reads at least one part in `changed`. -/
def InvFld.Touched (f : InvFld) (changed : List InvPart) : Bool :=
  f.reads.any (fun p => changed.contains p)

theorem InvFld.not_mem_of_untouched {f : InvFld} {changed : List InvPart}
    (hu : f.Touched changed = false) {p : InvPart} (hp : p ∈ f.reads) :
    p ∉ changed := by
  simp [InvFld.Touched] at hu
  exact hu p hp

/-- An untouched field carries across from `(d, s)` to `(d', s')`. -/
theorem InvFld.frame {cfg : Config P X} {d d' : List (U16 × U16)} {s s' : Dns L S A C Q P X}
    (f : InvFld) (changed : List InvPart)
    (same : ∀ p, p ∉ changed → p.Same d d' s s')
    (hu : f.Touched changed = false)
    (hf : f.holds cfg d s) : f.holds cfg d' s' := by
  have hs : ∀ p ∈ f.reads, p.Same d d' s s' :=
    fun p hp => same p (InvFld.not_mem_of_untouched hu hp)
  cases f with
  | config =>
    have hc : s'.config = s.config := hs (.dns .config) (by simp [InvFld.reads])
    exact hc.trans hf
  | cfgOk => exact hf
  | queue =>
    have ho : s'.output = s.output := hs (.dns .output) (by simp [InvFld.reads])
    have hd : ∀ x ∈ d, x ∈ d' := hs .draws (by simp [InvFld.reads])
    obtain ⟨xs, hxs, hall⟩ := hf
    exact ⟨xs, ho ▸ hxs, fun x hx => queuedOk_mono hd x (hall x hx)⟩
  | rows =>
    have hr : s'.lookups.rows = s.lookups.rows := hs .rows (by simp [InvFld.reads])
    simpa [InvFld.holds, hr] using hf
  | draw =>
    have hdw : s'.draw = s.draw := hs (.dns .draw) (by simp [InvFld.reads])
    have hd : ∀ x ∈ d, x ∈ d' := hs .draws (by simp [InvFld.reads])
    intro id port heq
    exact hd _ (hf id port (hdw ▸ heq))
  | dims => exact hf

/-- Field-indexed frame for `Inv`: prove only the fields whose `reads`
intersect `changed`. -/
theorem Inv.frame {cfg : Config P X} {d d' : List (U16 × U16)} {s s' : Dns L S A C Q P X}
    (h : Inv cfg d s) (changed : List InvPart)
    (same : ∀ p, p ∉ changed → p.Same d d' s s')
    (rest : ∀ f : InvFld, f.Touched changed = true → f.holds cfg d' s') :
    Inv cfg d' s' :=
  Inv.ofFields fun f =>
    match ht : f.Touched changed with
    | true => rest f ht
    | false => f.frame changed same ht (h.field f)

/-- Discharge `∀ p, p ∉ changed → p.Same d d' s s'` for `{ s with ... }` updates. -/
macro "inv_same" : tactic =>
  `(tactic| (intro p hp; cases p with
    | dns q => cases q <;> simp_all [InvPart.Same, InvPart.unread, DnsPart.Same]
    | rows => simp_all [InvPart.Same, InvPart.unread]
    | draws => simp_all [InvPart.Same, InvPart.unread]))

end DnsResolverInv
