import DnsEngine.Lemmas.Resolver.Cased
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Lemmas.Resolver.Story.Now

/-! # What a lookup spends its work on -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {set : Settings} {opened : Nat} {run : List Event} {h a : Nat} {request : Request}
  {path : Path} {x x' : Held} {ps : List Nat} {e : Event}

/-- A lookup with work left can spend it. -/
theorem Working.few {remaining : Nat} (working : Working set run h a remaining)
    (some_ : 0 < remaining) : ¬ Many set.work run.length (Spends (run ++ [e]) h a) := by
  rintro ⟨places, apart, enough, all⟩
  have := working.spent some_ places apart fun k mem =>
    (Same.append run [e]).symm.spends (all k mem).1 (all k mem).2
  omega

/-- The lookup asked for a connection, or the program for a smaller offer. -/
theorem Going.spends (kept : Kept set run h a request path)
    (going : Going set opened run h a request path x ps)
    (is_ : (∃ server, e = .connect h server ∧ StillAsks set x server) ∧ 0 < x.row.remaining.val ∨
      e = .reduced h)
    (inTime : InTime set run a request e) {left : Usize} {udp_bytes : U16}
    (less : left.val = x.row.remaining.val - 1) :
    Kept set (run ++ [e]) h a request path ∧ Going set opened (run ++ [e]) h a request path
      { x with row := { x.row with remaining := left, udp_bytes } } ps := by
  have known := going.known
  have at_ : (run ++ [e])[run.length]? = some e := by simp
  have sent : ∀ route s, e ≠ .sent h route s := by rcases is_ with ⟨⟨_, rfl, -⟩, -⟩ | rfl <;> simp
  have stays : ¬ Frees h e := by rcases is_ with ⟨⟨_, rfl, -⟩, -⟩ | rfl <;> simp [Frees]
  have unheard : ∀ flight ∈ x.attempts, Unheard x.row.question e flight :=
    fun _ _ s r octets _ got => by rcases is_ with ⟨⟨_, rfl, -⟩, -⟩ | rfl <;> cases got
  have none_ : ∀ p r, ¬ Usable set (run ++ [e]) h a request p run.length r :=
    fun p r use => going.flying.unusable unheard use
  have flying := going.flying.snoc known sent unheard
  have bounds := going.bounds.snoc (e := e) known
  have serving := going.serving.snoc (x' := x) (e := e)
    (fun s mem => ⟨s, mem, rfl, id, .inl⟩) fun p r use => (none_ p r use).elim
  have costs : Costs (run ++ [e]) h a run.length :=
    .inl ⟨known.young, .inr (by rcases is_ with ⟨⟨_, rfl, -⟩, -⟩ | rfl; exacts [.inl ⟨_, at_⟩, .inr at_])⟩
  constructor
  · simpa using kept.snoc (next := []) (fun _ => {
      steps := by simp
      follows := fun p r _ use => (none_ p r use).elim
      avoids := fun route s is_ => absurd is_ (sent route s)
      place := {
        asks := fun route s is_ => absurd (Option.some.inj (at_.symm.trans is_)) (sent route s)
        ends := ⟨inTime.snoc known.young, fun spends => by
          refine going.working.few ?_
          rcases is_ with ⟨-, some_⟩ | rfl
          · exact some_
          · rw [at_] at spends; simp at spends⟩
        fails := fun _ ended => absurd (.inr ⟨_, _, Option.some.inj (at_.symm.trans ended)⟩) stays
        tells := fun _ _ ended =>
          absurd (.inr ⟨_, _, Option.some.inj (at_.symm.trans ended)⟩) stays } }) fun _ => rfl
  · exact {
      state := going.state
      known := known.snoc stays
      asking := going.asking.snoc known
      bounds := ⟨bounds.start, bounds.deadline, bounds.tcpFirst, bounds.needs, bounds.edns⟩
      flying := ⟨flying.order, flying.flights, flying.gone, flying.ways, flying.offers,
        flying.clear, flying.plain⟩
      working := going.working.spend costs less
      serving := ⟨serving.servers, serving.removed⟩
      counted := going.counted.snoc known fun s mem => ⟨s, mem, rfl, rfl, rfl⟩
      next := going.next.snoc sent le_rfl
      tcp := going.tcp.trans (known.overTcp fun _ p host server s r _ first => by
        rcases first.snoc with ⟨low, -⟩ | ⟨-, -, -, -, ⟨octets, got, -⟩, -⟩
        · omega
        · rcases is_ with ⟨⟨_, rfl, -⟩, -⟩ | rfl <;> cases got).symm
      pending := going.pending.snoc (fun server is => by
        rcases is_ with ⟨⟨_, rfl, asks⟩, -⟩ | rfl <;> cases is
        exact asks) fun _ => .inl }

end DnsResolver
