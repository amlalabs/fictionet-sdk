import DnsEngine.Lemmas.Resolver.Puts
import DnsEngine.Lemmas.Resolver.Story.Kept
import DnsEngine.Lemmas.Resolver.Story.Prefix
import DnsEngine.Record.Resolver.Agrees

/-! # The connections of a run with one more event -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {run : List Event} {e : Event} {now now' : U64} {conn new : connections.ConnectionRow}
  {conns conns' : List connections.ConnectionRow}

theorem GoesTo.snoc {server : Dns.Endpoint} {route : Route} (goes : GoesTo run run.length server route)
    (new : ∀ key, route = .tcp key → ∀ other, e ≠ .connected key other) :
    GoesTo (run ++ [e]) (run ++ [e]).length server route := by
  cases route with
  | udp => exact goes
  | tcp key =>
    obtain ⟨c, before, at_, last⟩ := goes
    refine ⟨c, by simp; omega, (List.getElem?_append_left before).trans at_,
      fun m other after _ got => ?_⟩
    rcases snoc_at got with ⟨low, got⟩ | ⟨-, is_⟩
    · exact last m other after low got
    · exact new key rfl other is_

theorem IsOpen.snoc {key : Nat} (open_ : IsOpen run run.length key) (new : e ≠ .closed key) :
    IsOpen (run ++ [e]) (run ++ [e]).length key := by
  obtain ⟨j, server, before, at_, last⟩ := open_
  refine ⟨j, server, by simp; omega, (List.getElem?_append_left before).trans at_,
    fun m after _ got => ?_⟩
  rcases snoc_at got with ⟨low, got⟩ | ⟨-, is_⟩
  · exact last m after low got
  · exact new is_

/-- The program aborts an open connection. -/
theorem Aborted.last {key : Nat} (open_ : IsOpen run run.length key) :
    Aborted (run ++ [Event.aborted key]) (run ++ [Event.aborted key]).length key :=
  ⟨run.length, by simp, by simp, (Same.append run _).isOpen le_rfl open_,
    fun m after before => by simp at before; omega⟩

theorem Aborted.snoc {key : Nat} (aborted : Aborted run run.length key)
    (new : e ≠ .close key ∧ ∀ other, e ≠ .connected key other) :
    Aborted (run ++ [e]) (run ++ [e]).length key := by
  obtain ⟨j, before, at_, open_, last⟩ := aborted
  refine ⟨j, by simp; omega, (List.getElem?_append_left before).trans at_,
    (Same.append run _).isOpen before.le open_, fun m after _ => ⟨fun got => ?_, fun other got => ?_⟩⟩ <;>
    rcases snoc_at got with ⟨low, got⟩ | ⟨-, is_⟩
  · exact (last m after low).1 got
  · exact new.1 is_
  · exact (last m after low).2 other got
  · exact new.2 other is_

theorem LinkOk.free (free : conn.link = .Free) : LinkOk run now conn := by
  constructor <;> simp [free]

theorem LinkOk.closing {key : U64} (link : conn.link = .Closing key)
    (aborted : Aborted run run.length key.val) : LinkOk run now conn := by
  constructor <;> simp [link, aborted]

/-- The connection opens. -/
theorem LinkOk.connected {key : U64} (link : conn.link = .Open key) :
    LinkOk (run ++ [.connected key.val epOf(conn.remote)]) now conn := by
  constructor <;> simp only [link, reduceCtorEq, false_implies, implies_true,
    connections.Link.Open.injEq] <;> rintro _ rfl
  · exact ⟨run.length, by simp, by simp, fun m other after before => by simp at before; omega⟩
  · exact ⟨run.length, epOf(conn.remote), by simp, by simp, fun m after before => by simp at before; omega⟩

/-- The event `e` says nothing of the connection. -/
def Silent (e : Event) (conn : connections.ConnectionRow) : Prop :=
  ∀ key : U64, (conn.link = .Open key → e ≠ .closed key.val ∧ ∀ other, e ≠ .connected key.val other) ∧
    (conn.link = .Closing key → e ≠ .close key.val ∧ ∀ other, e ≠ .connected key.val other)

theorem LinkOk.snoc (ok : LinkOk run now conn) (silent : Silent e conn)
    (late : ∀ deadline, conn.link = .Opening deadline → now'.val < deadline.val) :
    LinkOk (run ++ [e]) now' conn where
  opening := late
  goes key link := (ok.goes key link).snoc fun _ is_ => Route.tcp.inj is_ ▸ ((silent key).1 link).2
  opened key link := (ok.opened key link).snoc ((silent key).1 link).1
  aborted key link := (ok.aborted key link).snoc ((silent key).2 link)

theorem LinksOk.snoc (links : LinksOk run now conns) (silent : ∀ conn ∈ conns, Silent e conn) :
    LinksOk (run ++ [e]) now conns :=
  ⟨links.distinct, fun conn mem =>
    (links.each conn mem).snoc (silent conn mem) (links.each conn mem).opening⟩

/-- An event that opens and closes nothing. -/
theorem LinksOk.passes (links : LinksOk run now conns)
    (silent : ∀ key, e ≠ .close key ∧ e ≠ .closed key ∧ ∀ other, e ≠ .connected key other) :
    LinksOk (run ++ [e]) now conns :=
  links.snoc fun _ _ key => ⟨fun _ => (silent key.val).2, fun _ =>
    ⟨(silent key.val).1, (silent key.val).2.2⟩⟩

theorem LinksOk.puts (links : LinksOk run now conns) (puts : Puts conns conns' conn new)
    (keys : ∀ key, HasKey key new → HasKey key conn ∨ ∀ other ∈ conns, ¬ HasKey key other)
    (ok : LinkOk run now new) : LinksOk run now conns' :=
  ⟨puts.distinct links.distinct keys, fun _ mem =>
    (puts.or_old mem).elim (· ▸ ok) (links.each _)⟩

/-- The place of the connection is free. -/
theorem LinksOk.frees (links : LinksOk run now conns)
    (puts : Puts conns conns' conn { conn with link := .Free }) : LinksOk run now conns' :=
  links.puts puts (by simp [HasKey]) (.free rfl)

/-- Its key is no more. -/
theorem LinksOk.gone (links : LinksOk run now conns)
    (puts : Puts conns conns' conn { conn with link := .Free }) {key : U64} (has : HasKey key conn) :
    ∀ other ∈ conns', ¬ HasKey key other := fun _ mem =>
  (puts.others links.distinct has mem).elim (by rintro rfl; simp [HasKey]) id

end DnsResolver
