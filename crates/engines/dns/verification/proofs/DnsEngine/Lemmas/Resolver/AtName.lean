import DnsEngine.Lemmas.Resolver.OverRows
import DnsEngine.Lemmas.Resolver.QueryMessage
import DnsEngine.Lemmas.Resolver.Spelled
import DnsEngine.Lemmas.Resolver.Way

/-! # What the answers hold at one name

`Message::at_name` against the records of the answer section. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {q : Dns.Question} {answers : List Dns.RR} {v : Dns.Name} {a : Dns.RR}

/-- The question `q`, asked for the name `n`. -/
abbrev askedAt (q : Question) (n : Dns.Name) : Dns.Question :=
  ⟨n, DnsQueryWire.u16Fin q.qtype, DnsQueryWire.u16Fin q.qclass⟩

/-- Beside an alias of `v` is data, or another alias that leads elsewhere. -/
def Odd (q : Dns.Question) (answers : List Dns.RR) (v : Dns.Name) : Prop :=
  ∃ a ∈ answers, ∃ b ∈ answers, Dns.Name.Equiv a.name v ∧ Dns.Name.Equiv b.name v ∧
    Followed q a ∧ (Selected q b ∨
      Followed q b ∧ ¬ ∃ t u, a.rdata = .cname t ∧ b.rdata = .cname u ∧ Dns.Name.Equiv t u)

/-- What an answer of `at_name` says of the records at `v`. -/
def ShowsAt (q : Dns.Question) (answers : List Dns.RR) (v : Dns.Name) : message.AtName → Prop
  | .Data => (∃ a ∈ answers, Dns.Name.Equiv a.name v ∧ Selected q a) ∧ Last q answers v
  | .Alias nm => ∃ t, IsName nm t ∧ Alias q answers v t
  | .Bizarre => Odd q answers v
  | .Nothing => (∀ a ∈ answers, Dns.Name.Equiv a.name v → ¬ Selected q a) ∧ Last q answers v

/-! ## One more record -/

theorem Odd.more (odd : Odd q answers v) : Odd q (answers ++ [a]) v :=
  let ⟨x, isX, y, isY, rest⟩ := odd
  ⟨x, List.mem_append_left _ isX, y, List.mem_append_left _ isY, rest⟩

/-- A record that does not count changes nothing. -/
theorem ShowsAt.skip {found : message.AtName} (shows_ : ShowsAt q answers v found)
    (other : Dns.Name.Equiv a.name v → ¬ Selected q a ∧ ¬ Followed q a) :
    ShowsAt q (answers ++ [a]) v found := by
  cases found with
  | Data =>
    obtain ⟨⟨x, member, holds⟩, last⟩ := shows_
    exact ⟨⟨x, List.mem_append_left _ member, holds⟩,
      List.forall_mem_append.2 ⟨last, by simpa using fun at_ => (other at_).2⟩⟩
  | Alias nm =>
    obtain ⟨t, named, ⟨x, member, link⟩, one, bare⟩ := shows_
    exact ⟨t, named, ⟨x, List.mem_append_left _ member, link⟩,
      List.forall_mem_append.2 ⟨one, by simpa using fun at_ follow => absurd follow (other at_).2⟩,
      List.forall_mem_append.2 ⟨bare, by simpa using fun at_ => (other at_).1⟩⟩
  | Bizarre => exact Odd.more shows_
  | Nothing =>
    exact ⟨List.forall_mem_append.2 ⟨shows_.1, by simpa using fun at_ => (other at_).1⟩,
      List.forall_mem_append.2 ⟨shows_.2, by simpa using fun at_ => (other at_).2⟩⟩

/-- A record that the question asks for. -/
theorem ShowsAt.data {found : message.AtName} (shows_ : ShowsAt q answers v found)
    (at_ : Dns.Name.Equiv a.name v) (selected : Selected q a) :
    ShowsAt q (answers ++ [a]) v (match (generalizing := false) found with
      | .Data => .Data
      | .Alias _ => .Bizarre
      | .Bizarre => .Bizarre
      | .Nothing => .Data) := by
  have last : Last q answers v → Last q (answers ++ [a]) v := fun last =>
    List.forall_mem_append.2 ⟨last, by simpa using fun _ => selected.not_followed⟩
  cases found with
  | Data | Nothing => exact ⟨⟨a, by simp, at_, selected⟩, last shows_.2⟩
  | Alias nm =>
    obtain ⟨t, -, ⟨x, member, atX, follow, -⟩, -, -⟩ := shows_
    exact ⟨x, List.mem_append_left _ member, a, by simp, atX, at_, follow, .inl selected⟩
  | Bizarre => exact Odd.more shows_

/-- The first alias, where there is no data. -/
theorem ShowsAt.first {t : Dns.Name} {nm : names.Name} (shows_ : ShowsAt q answers v .Nothing)
    (at_ : Dns.Name.Equiv a.name v) (follow : Followed q a) (data : a.rdata = .cname t)
    (named : IsName nm t) : ShowsAt q (answers ++ [a]) v (.Alias nm) := by
  obtain ⟨bare, last⟩ := shows_
  refine ⟨t, named, ⟨a, by simp, at_, follow, data⟩, List.forall_mem_append.2 ⟨?_, ?_⟩,
    List.forall_mem_append.2 ⟨bare, by simpa using fun _ sel => sel.not_followed follow⟩⟩
  · exact fun x member atX followX => absurd followX (last x member atX)
  · simpa using fun _ _ => ⟨t, data, rfl⟩

/-- An alias beside data. -/
theorem ShowsAt.late (shows_ : ShowsAt q answers v .Data) (at_ : Dns.Name.Equiv a.name v)
    (follow : Followed q a) : ShowsAt q (answers ++ [a]) v .Bizarre :=
  let ⟨⟨x, member, atX, selected⟩, _⟩ := shows_
  ⟨a, by simp, x, List.mem_append_left _ member, at_, atX, follow, .inl selected⟩

/-- An alias beside another one. -/
theorem Alias.second {first : names.Name} {t u : Dns.Name} (alias_ : Alias q answers v u)
    (named : IsName first u) (at_ : Dns.Name.Equiv a.name v) (follow : Followed q a)
    (data : a.rdata = .cname t) :
    ShowsAt q (answers ++ [a]) v (if Dns.Name.Equiv u t then .Alias first else .Bizarre) := by
  obtain ⟨⟨x, member, atX, followX, dataX⟩, one, bare⟩ := alias_
  split
  · rename_i same
    exact ⟨u, named, ⟨x, List.mem_append_left _ member, atX, followX, dataX⟩,
      List.forall_mem_append.2 ⟨one, by simpa using fun _ _ => ⟨t, data, same.symm⟩⟩,
      List.forall_mem_append.2 ⟨bare, by simpa using fun _ sel => sel.not_followed follow⟩⟩
  · rename_i differ
    refine ⟨x, List.mem_append_left _ member, a, by simp, atX, at_, followX, .inr ⟨follow, ?_⟩⟩
    rintro ⟨u', t', isU, isT, same⟩
    cases dataX.symm.trans isU
    cases data.symm.trans isT
    exact differ same

end DnsResolver
