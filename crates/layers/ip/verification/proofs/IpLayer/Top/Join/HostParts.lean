import Library
import FictionetLayerIp.Groups.Acquiring

/-! # Two parts of IP's host: the path MTUs and what is owed

`Ip::release` answers a refused datagram it holds with an ICMP error
(`v4::refused`, `v6::refused`): it changes the error rate limits
(`limit`, `limit4`), the queue of ICMP messages owed (`icmp`) and the counters
of the IPv4 Identifications they draw (`ident4`), the part `hostOwed` names. `Ip::told` lowers a path MTU (`Ip::path_too_big`): it
changes the IPv4 and IPv6 path-MTU tables and their flags (`pmtu4`,
`has_pmtu4`, `pmtu6`, `has_pmtu6`), the part `hostPaths` names. Both move
the clock (`Host::tick`). `withPaths` and `withOwed` put a part back.

`frame_steps` walks two runs of one translated program side by side, the
left one on a host with a part replaced, the right one followed by putting
that part back, until each step is the same on both sides. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host's path MTUs: the IPv4 table and whether it holds an entry,
the IPv6 table and the same. -/
abbrev hostPaths (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : P4 × Bool × P6 × Bool :=
  (h.pmtu4, h.has_pmtu4, h.pmtu6, h.has_pmtu6)

/-- The host with the path MTUs `p`. -/
abbrev withPaths (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p : P4 × Bool × P6 × Bool) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { h with pmtu4 := p.1, has_pmtu4 := p.2.1, pmtu6 := p.2.2.1, has_pmtu6 := p.2.2.2 }

/-- What the host owes: the ICMPv6 and ICMPv4 error rate limits, the ICMP messages owed, and
the counters of the Identifications they draw. -/
abbrev hostOwed (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 ×
      id4.Identifications × id6.Identifications :=
  (h.limit, h.limit4, h.icmp, h.ident4, h.ident6)

/-- The host owing `o`. -/
abbrev withOwed (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 ×
      id4.Identifications × id6.Identifications) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { h with limit := o.1, limit4 := o.2.1, icmp := o.2.2.1, ident4 := o.2.2.2.1, ident6 := o.2.2.2.2 }

/-- The host owing what `r` owes, its IPv4 error rate limit its own: what
answering an echo request, ending a reassembly or sending an ICMPv6 error
does, since only an IPv4 error for a refused datagram counts in `limit4`. -/
abbrev withOwedSameLimit4 (h r : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  withOwed h (r.limit, h.limit4, r.icmp, r.ident4, r.ident6)

/-- After a call that keeps all but what the host owes, the host is the one before it, owing what it owes now. -/
theorem kept_of_owed {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    {part : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 →
      icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 ×
        id4.Identifications × id6.Identifications}
    (owed : x = Std.bind x (fun r => ok (withOwed h (part r)))) (ran : x = ok h') : h' = withOwed h (hostOwed h') := by
  rw [ran, bind_ok] at owed
  obtain ⟨_, rfl⟩ : ∃ o, h' = withOwed h o := ⟨_, Library.ok_inj owed⟩
  rfl

theorem bind_congr_fun {α β : Type} {x : Result α} {f g : α → Result β}
    (h : ∀ y, f y = g y) : Std.bind x f = Std.bind x g := by
  rw [funext h]

theorem ite_bind {α β : Type} (c : Prop) [Decidable c] (a b : Result α)
    (k : α → Result β) :
    Std.bind (if c then a else b) k = if c then Std.bind a k else Std.bind b k := by
  split <;> rfl

theorem ite_same {α : Type} {c : Prop} [Decidable c] {a b a' b' : Result α}
    (h₁ : c → a = a') (h₂ : ¬ c → b = b') :
    (if c then a else b) = if c then a' else b' := by
  split
  · exact h₁ ‹_›
  · exact h₂ ‹_›

/-- Steps two runs of one program side by side: a reducible `rfl` closes a
step the same on both sides, the `simp` set puts the right side's
continuation into its program (with the extra lemmas given), a bind takes
the same first step on both sides, an `if` the same branch, a call to a
subprogram is closed by that subprogram's lemma (`closing`), and `split`
takes the same arm of a `match`. -/
syntax "frame_steps" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

/-- `frame_steps` where a call to a subprogram, on its own on the left and
followed on the right, is closed by the subprogram's lemma `e`. -/
syntax "frame_steps" &" closing " term : tactic

macro_rules
  | `(tactic| frame_steps) =>
    `(tactic| repeat (first
      | with_reducible rfl
      | (simp only [Std.uncurry, Std.bind_assoc, bind_ok, IpLayerTop.ite_bind])
      | (apply IpLayerTop.bind_congr_fun; intro _)
      | (apply IpLayerTop.ite_same <;> intro _)
      | split
      | rfl))
  | `(tactic| frame_steps [$ls,*]) =>
    `(tactic| repeat (first
      | with_reducible rfl
      | (simp only [Std.uncurry, Std.bind_assoc, bind_ok, IpLayerTop.ite_bind, $ls,*])
      | (apply IpLayerTop.bind_congr_fun; intro _)
      | (apply IpLayerTop.ite_same <;> intro _)
      | split
      | rfl))
  | `(tactic| frame_steps closing $e) =>
    `(tactic| repeat (first
      | with_reducible rfl
      | (simp only [Std.uncurry, Std.bind_assoc, bind_ok, IpLayerTop.ite_bind])
      | (apply IpLayerTop.bind_congr_fun; intro _)
      | (apply IpLayerTop.ite_same <;> intro _)
      | (with_reducible refine Eq.trans ($e) (IpLayerTop.bind_congr_fun fun _ => rfl))
      | split
      | rfl))

end IpLayerTop
