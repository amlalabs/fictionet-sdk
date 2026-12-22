import FictionetProtoIp
import Ip.Facts.ProtoSpec
import Ipv6Walk
import Ipv6Walk.Constants

/-! # The exts of one step of the IPv6 walk

`Ipv6Walk.step_spec` relates one Rust step to `rfc/ip`'s `walkChain` through
`StepRel`, which says nothing about the extension headers the spec records.
This file gives the step with the recorded headers instead: a Next step from
the header at `pos` records the entry for `pos` and then what the walk from
the next header records; the Fragment end at `pos` records just its entry.
What the Rust step does comes from `Ipv6Walk.step_shows`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6Walk

set_option autoImplicit false

namespace Ipv6DecodeStep

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

variable {R : Type} {inst : ipv6.Recognizes R} {cfg : Ipv6Config} (hrep : Represents inst cfg)
-- `ipv6::decode` hands every upper-layer protocol to its caller, so the node it
-- is read against recognizes them all (`R::upper` is the sender's, `ipv6::encode`'s).
variable (hup : ∀ n, cfg.recognizesUpper n = true)

/-- `xs` is the entry at `pos` followed by `rest`. -/
def ConsAt (pos : Nat) (rest : List Ipv6ExtEntry) : List Ipv6ExtEntry → Prop
  | e :: xs => e.pos = pos ∧ xs = rest
  | [] => False

/-- `xs` is one entry, at `pos`. -/
def OnlyAt (pos : Nat) : List Ipv6ExtEntry → Prop
  | [e] => e.pos = pos
  | _ => False

theorem consAt_iff (pos : Nat) (rest xs : List Ipv6ExtEntry) :
    ConsAt pos rest xs ↔ ∃ e, xs = e :: rest ∧ e.pos = pos := by
  cases xs with
  | nil => simp [ConsAt]
  | cons e ys => simp [ConsAt, and_comm]

theorem onlyAt_iff (pos : Nat) (xs : List Ipv6ExtEntry) :
    OnlyAt pos xs ↔ ∃ e, xs = [e] ∧ e.pos = pos := by
  match xs with
  | [] => simp [OnlyAt]
  | [e] => simp [OnlyAt]
  | _ :: _ :: _ => simp [OnlyAt]

/-- What one Rust step records against the spec walk `cw` from `pos`: a
Next step goes on from `pos` to a header after it, named by `pos`, and the
walk there records what `cw` records after `pos`'s entry; the Fragment end
records only `pos`'s entry. A refused step says nothing. -/
def StepX (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) (cw : ChainWalk) (pos : Nat) : ipv6.Step → Prop
  | .Next n a f => pos < a.val ∧ a.val ≤ bd.end.val ∧ f.val = pos ∧
      ConsAt pos (WC cfg p bd n.val f.val false a.val).exts cw.exts
  | .End (.Fragment a) => a.val = pos ∧ OnlyAt pos cw.exts
  | _ => True

/-- Both specs of one computation hold of its value. -/
theorem spec_and {α : Type} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ P ⦄) (h2 : m ⦃ Q ⦄) :
    m ⦃ r => P r ∧ Q r ⦄ := by
  obtain ⟨v, hv, hP⟩ := ok_of_spec h1
  obtain ⟨w, hw, hQ⟩ := ok_of_spec h2
  rw [hv, Result.ok.injEq] at hw
  subst hw
  rw [hv, WP.spec_ok]
  exact ⟨hP, hQ⟩

include hrep in
/-- One step of the walk, with the headers it records. -/
theorem step_x (p : Slice U8) (bd : ipv6.Bounds) (next : U8) (at' field : Usize) (first : Bool)
    (hE : bd.end.val ≤ p.length) (h40 : 40 ≤ at'.val) (hpos : at'.val ≤ bd.end.val)
    (hend : bd.end.val = 40 + bd.payload.val) :
    ipv6.step inst p bd next at' field first ⦃ s =>
      StepX cfg p bd (WC cfg p bd next.val field.val first at'.val) at'.val s ⦄ := by
  obtain ⟨s, run⟩ := step_answers hrep p bd next at' field first hE h40 hpos hend
  have shown := step_shows hrep p bd next at' field first hE hpos run
  rw [run, WP.spec_ok]
  match s with
  | .Refused _ => trivial
  | .End (.Upper _ _) => trivial
  | .End (.Ipsec _ _) => trivial
  | .End (.NoNext _) => trivial
  | .Next n a f =>
    obtain ⟨rfl, ⟨named, ext⟩ | ⟨named, atom⟩⟩ := shown
    · obtain ⟨e, at_, exts⟩ := (walk_past_extension hE named ext field.val).2
      exact ⟨by rw [ext.next_at]; omega, ext.inside, rfl, (consAt_iff _ _ _).mpr ⟨e, exts, at_⟩⟩
    · obtain ⟨e, at_, exts⟩ := (walk_past_atomic (cfg := cfg) hE atom field.val first).2
      rw [named]
      exact ⟨by rw [atom.next_at]; omega, by rw [atom.next_at]; exact atom.header_fits, rfl,
        (consAt_iff _ _ _).mpr ⟨e, exts, at_⟩⟩
  | .End (.Fragment f) =>
    obtain ⟨named, whole⟩ := shown
    rw [named]
    obtain ⟨e, at_, _, exts⟩ := walk_ends_at_fragment hE whole field.val first
    exact ⟨congrArg _ whole.at_eq, (onlyAt_iff _ _).mpr ⟨e, exts, at_⟩⟩

end Ipv6DecodeStep
