import Ipv6Walk.Extension
import Ipv6Walk.Fragment

/-! # The headers the IPv6 walk passes -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6Walk

open Ipv6WalkInternal

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- From the header `nx` at `a`, named by the field at `field`, the walk passes options, Routing and atomic
Fragment headers and comes to the header `m` at `b`, named by the field at `named`. -/
inductive Passes (cfg : Ipv6Config) (p : Slice U8) (bd : ipv6.Bounds) :
    U8 → Usize → Usize → Bool → U8 → Usize → Usize → Bool → Prop
  | here {nx : U8} {a field : Usize} {first : Bool} : Passes cfg p bd nx a field first nx a field first
  | extension {nx n m : U8} {a a' b field named : Usize} {first last : Bool}
      (kind : (nx.val = nhHopByHop ∧ first = true) ∨ nx.val = nhDestination ∨ nx.val = nhRouting)
      (ext : ExtensionProps cfg p bd nx n a a') (rest : Passes cfg p bd n a' a false m b named last) :
      Passes cfg p bd nx a field first m b named last
  | atomic {nx n m : U8} {a a' b field named : Usize} {first last : Bool}
      (kind : nx.val = nhFragment) (atom : FragAtomProps p bd n a a')
      (rest : Passes cfg p bd n a' a false m b named last) :
      Passes cfg p bd nx a field first m b named last

variable {cfg : Ipv6Config} {p : Slice U8} {bd : ipv6.Bounds} {nx m : U8} {a b field named : Usize} {first last : Bool}

/-- The walk only goes on, inside the packet, and the last header is named by a field it passed. -/
theorem Passes.bounds (way : Passes cfg p bd nx a field first m b named last) (inside : a.val ≤ bd.end.val) :
    a.val ≤ b.val ∧ b.val ≤ bd.end.val ∧ (named = field ∨ (a.val ≤ named.val ∧ named.val < b.val)) := by
  induction way with
  | here => exact ⟨Nat.le_refl _, inside, Or.inl rfl⟩
  | extension _ ext _ ih =>
    obtain ⟨on, fits, rfl | ⟨low, high⟩⟩ := ih ext.inside
    all_goals have := ext.next_at
    · exact ⟨by omega, fits, Or.inr ⟨Nat.le_refl _, by omega⟩⟩
    · exact ⟨by omega, fits, Or.inr ⟨by omega, high⟩⟩
  | atomic _ atom _ ih =>
    have := atom.next_at
    have := atom.header_fits
    obtain ⟨on, fits, rfl | ⟨low, high⟩⟩ := ih (by omega)
    · exact ⟨by omega, fits, Or.inr ⟨Nat.le_refl _, by omega⟩⟩
    · exact ⟨by omega, fits, Or.inr ⟨by omega, high⟩⟩

/-- The spec's walk passes the same headers: it ends as from the last one, and the headers it records before
that are the ones passed, the last of them holding the field that names it. -/
theorem Passes.walk (hE : bd.end.val ≤ p.length) (way : Passes cfg p bd nx a field first m b named last) :
    (WC cfg p bd nx.val field first a.val).result = (WC cfg p bd m.val named last b.val).result ∧
      ∃ passed, (WC cfg p bd nx.val field first a.val).exts =
          passed ++ (WC cfg p bd m.val named last b.val).exts ∧
        (∀ e ∈ passed, e.pos < b.val) ∧
        named.val = (match passed.getLast? with | some h => h.pos | none => field.val) := by
  induction way with
  | here => exact ⟨rfl, [], rfl, by simp, rfl⟩
  | @extension nx n m a a' b field named first last kind ext rest ih =>
    obtain ⟨ends, passed, exts, before, field_at⟩ := ih
    obtain ⟨same, e, here, recorded⟩ := walk_past_extension hE kind ext field.val
    have on := (rest.bounds ext.inside).1
    have := ext.next_at
    refine ⟨same.trans ends, e :: passed, by rw [recorded, exts]; rfl, ?_, ?_⟩
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · exact before x mem
    · rw [List.getLast?_cons, field_at]
      cases passed.getLast? with
      | none => exact here.symm
      | some _ => rfl
  | @atomic nx n m a a' b field named first last kind atom rest ih =>
    obtain ⟨ends, passed, exts, before, field_at⟩ := ih
    obtain ⟨same, e, here, recorded⟩ := walk_past_atomic (cfg := cfg) hE atom field.val first
    have next := atom.next_at
    have fits := atom.header_fits
    have on := (rest.bounds (by omega)).1
    rw [kind]
    refine ⟨same.trans ends, e :: passed, by rw [recorded, exts]; rfl, ?_, ?_⟩
    · intro x mem
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · exact before x mem
    · rw [List.getLast?_cons, field_at]
      cases passed.getLast? with
      | none => exact here.symm
      | some _ => rfl

end Ipv6Walk
