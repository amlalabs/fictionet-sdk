import DnsName.Top.FromText

/-! # The root is spelled by a single dot. Empty input spells nothing. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open Dns.NameText

set_option autoImplicit false

namespace DnsName.Text.Wrong

def emptyIsRoot : Reader := fun text =>
  if text.val = [] then ok (.Ok names.Name.ROOT) else names.Name.from_text text

def refusesRoot : Reader := fun text =>
  if text.val = [46#u8] then ok (.Err .EmptyLabel) else names.Name.from_text text

private theorem empty_spells_nothing (n : Dns.Name) : ¬ Spells [] n := by
  rintro ⟨⟨labels, dot⟩, allowed, text, _⟩
  match labels with
  | [] => cases dot <;> simp [Spelling.allowed, Spelling.text] at *
  | [] :: _ => simp [Spelling.allowed] at allowed
  | (o :: _) :: [] | (o :: _) :: _ :: _ =>
    cases o <;> simp [Spelling.text, Octet.text, List.intercalate_cons_cons] at text

theorem accepts_empty : ¬ Reads emptyIsRoot := by
  intro h
  let empty : Str := ⟨_, Data.ListN.ListN.fromList [], by scalar_tac⟩
  obtain ⟨reply, run, sound, _⟩ := h empty
  have answer : reply = .Ok names.Name.ROOT := Result.ok_injective run.symm
  obtain ⟨n, spells, _⟩ := sound _ answer
  exact empty_spells_nothing n spells

theorem refuses_dot : ¬ Reads refusesRoot := by
  intro h
  let dot : Str := ⟨_, Data.ListN.ListN.fromList [46#u8], by scalar_tac⟩
  obtain ⟨reply, run, _, complete⟩ := h dot
  have answer : reply = .Err .EmptyLabel := Result.ok_injective run.symm
  obtain ⟨_, accepted, _⟩ := complete [] ⟨⟨[], true⟩, rfl, rfl, rfl⟩
    (by simp [Dns.Name.Valid, Dns.Name.wireLength])
  cases answer.symm.trans accepted

end DnsName.Text.Wrong
