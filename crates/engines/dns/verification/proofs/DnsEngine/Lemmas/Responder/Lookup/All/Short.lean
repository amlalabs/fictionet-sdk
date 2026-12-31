import DnsEngine.Lemmas.Responder.Lookup.Full.Kept
import DnsEngine.Lemmas.Responder.Lookup.Full.Way

/-! # There are finitely many names

A name has 255 octets at most, so there are finitely many (`short_finite`). Each name that a query comes to is one of them (`Reaches.short`), and
so the way of a query ends, or comes back to a name where it has been. -/

open DnsResponderRun DnsResponderStore DnsResponderLookupChain

set_option autoImplicit false

namespace DnsResponderFull

/-- A name of at most 255 octets (RFC 1035, section 2.3.4). -/
def Short (n : Dns.Name) : Prop := n.wireLength ≤ 255

theorem lists_finite {α : Type} {items : Set α} (finite : items.Finite) : ∀ most, {l : List α | l.length ≤ most ∧ ∀ x ∈ l, x ∈ items}.Finite
  | 0 => (Set.finite_singleton []).subset fun _ ⟨short, _⟩ => List.length_eq_zero_iff.mp (Nat.le_zero.mp short)
  | most + 1 => ((Set.finite_singleton []).union (finite.image2 List.cons (lists_finite finite most))).subset fun
    | [], _ => .inl rfl
    | x :: l, ⟨short, inside⟩ => .inr ⟨x, inside x (by simp), l, ⟨by simpa using short, fun y mem => inside y (by simp [mem])⟩, rfl⟩

theorem label_le {n : Dns.Name} {label : Dns.Label} (mem : label ∈ n) : label.length ≤ n.wireLength := by
  induction n with
  | nil => cases mem
  | cons first rest ih =>
    show _ ≤ first.length + 1 + Dns.Name.wireLength rest
    rcases List.mem_cons.mp mem with rfl | mem
    · omega
    · have := ih mem; omega

theorem short_finite : {n : Dns.Name | Short n}.Finite := by
  have octets : Finite UInt8 := Finite.of_injective UInt8.toFin fun _ _ same => UInt8.toFin_inj.mp same
  refine (lists_finite (lists_finite Set.finite_univ 255) 255).subset fun n short => ?_
  exact ⟨(Dns.Work.name_length_le_wireLength n).trans short, fun label mem => ⟨(label_le mem).trans short, fun _ _ => trivial⟩⟩

variable {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {n m target : Dns.Name} {z : HeldZone} {x : Dns.RR}

theorem Short.congr (short : Short n) (same : Dns.Name.Equiv n m) : Short m := (wireLength_congr same).symm.trans_le short

/-- An alias leads to a short name: the zone has its target, or a DNAME gives it one that is not too long. -/
theorem alias_short (formed : Formed zones) (isZone : z ∈ zones) (said : InAnswer qn z n x) (type : x.type.val = Dns.RRType.cname)
    (rdata : x.rdata = .cname target) : Short target := by
  have held {r : Dns.RR} (mem : r ∈ z.2.2) (type : r.type.val = Dns.RRType.cname) (rdata : r.rdata = .cname target) : Short target := by
    obtain ⟨_, is, valid⟩ := formed.cname z isZone r mem type
    cases rdata.symm.trans is
    exact valid.2
  cases said with
  | own mem => exact held mem type rdata
  | wildcard mem _ _ _ copy => rw [copy] at type rdata; exact held mem type rdata
  | dname _ isDname => exact absurd (type.symm.trans isDname) (by decide)
  | synthesized _ made =>
    obtain ⟨below, other⟩ := redirected_below made
    obtain ⟨-, -, -, _, _, -, rdata', _, moved, same⟩ := made
    cases rdata.symm.trans rdata'
    rw [dnameSubstitute_below below other] at moved
    split_ifs at moved with fits
    cases moved
    exact Short.congr fits same.symm

theorem Reaches.short (formed : Formed zones) (start : Short qn.qname) (reaches : Reaches zones q qn n) : Short n := by
  obtain ⟨here, way, same⟩ := reaches
  refine Short.congr ?_ same
  rcases way.cases_tail with rfl | ⟨_, -, z, x, speaks, is, rdata⟩
  · exact start
  · exact alias_short formed speaks.isZone is.said is.isCname rdata

end DnsResponderFull
