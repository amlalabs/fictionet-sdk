import DnsEngine.Effect.Resolver.Takes
import DnsEngine.Lemmas.Resolver.Story.Other
import DnsEngine.Record.Resolver.Book
import DnsEngine.Top.Resolver.Program
import DnsEngine.Top.Resolver.Servers

/-! # A lookup is asked for -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {r : resolver.Resolver M L S T C R D P} {t : Tables}
  {set : Settings} {run : List Event} {request : Request} {x : Held}

/-- The run so far says nothing of a lookup that the last event asks for. -/
theorem Kept.start (h : Nat) :
    Kept set (run ++ [.asked h request]) h run.length request [] where
  steps := ⟨.nil, nofun⟩
  follows p j r t use := by
    obtain ⟨route, s, first, -⟩ := use.reply
    have := first.inside
    have := first.1
    have := first.2.1
    simp at *
    omega
  avoids p j r use := by
    obtain ⟨route, s, first, -⟩ := use.reply
    have := first.inside
    have := first.1
    have := first.2.1
    simp at *
    omega
  places i live := by
    have none_ : (run ++ [Event.asked h request])[i]? = none :=
      List.getElem?_eq_none (by have := live.1; simp; omega)
    exact ⟨by simp [none_], ⟨by simp [GoesOn, none_], by simp [none_]⟩, by simp [none_],
      by simp [none_]⟩

/-- A lookup starts with all its work, and its queries are still to come. -/
theorem Begun.stands {asked : Lookup} (begun : Begun r t asked x) (fits : Fits set r.settings)
    (time : timeAt run run.length = r.opened.val + r.now.val)
    (asks : Asks t.addresses asked request) :
    Stands set r.opened.val (run ++ [.asked asked.handle.val request]) asked.handle.val run.length
      request x := by
  obtain ⟨none_, servers, deadline, count, row, edns, ends⟩ := begun
  obtain ⟨valid, named, type, class_, serves, isDeadline, needs, tcpFirst⟩ := asks
  have here : timeAt (run ++ [.asked asked.handle.val request]) run.length =
      r.opened.val + r.now.val := ((Same.append run _).timeAt le_rfl).trans time
  have nothing : ∀ k, run.length < k →
      (run ++ [Event.asked asked.handle.val request])[k]? = none := fun k late =>
    List.getElem?_eq_none (by simp; omega)
  have unanswered : ∀ p j route s m, ¬ FirstReply (run ++ [.asked asked.handle.val request])
      asked.handle.val run.length p j route s m := fun p j route s m first => by
    have := first.2.2.1
    rw [nothing p first.1] at this
    cases this
  have start : Path.since [] run.length (run ++ [Event.asked asked.handle.val request]).length =
      run.length := rfl
  refine ⟨[], .start _, .inl ⟨[], {
    state := by rw [row]
    known := ⟨by simp, ⟨by simp, fun k e after before => by simp at before; omega⟩, nofun, nofun⟩
    asking := ⟨valid, by rw [row]; exact named, by rw [row]; exact type.symm,
      by rw [row]; exact class_.symm⟩
    bounds := ⟨by rw [here]; omega, by
        rw [ends, here, fits.work, fits.udpMost, fits.tcpWait, isDeadline]
        congr 1
        omega,
      by rw [row]; exact tcpFirst.symm, by rw [row]; exact needs, fun mode => by
        rw [row] at mode
        exact edns.2 (by rw [show asked.edns = .Required from mode]; nofun)⟩
    flying := {
      order := .nil
      flights := none_ ▸ .nil
      gone := fun p route s after sent => by rw [nothing p after] at sent; cases sent
      ways := by simp [none_]
      offers := by simp [none_]
      clear := fun _ p route s after sent => by rw [nothing p after] at sent; cases sent
      plain := fun _ p s ⟨_, _, _, _, _, _, _, _, _, first, _⟩ => (unanswered _ _ _ _ _ first).elim }
    working := ⟨fun _ places _ all => ?_, ⟨[], .nil, by rw [row, fits.work]; simp, by simp⟩⟩
    serving := ⟨fun server mem => ?_, fun p j r use => ?_⟩
    counted := fun s mem => ?_
    next := fun p route s after sent => by rw [nothing p after] at sent; cases sent
    tcp := ?_
    pending := fun c server after connect => by rw [nothing c after] at connect; cases connect }⟩⟩
  · have : places = [] := List.eq_nil_iff_forall_not_mem.2 fun k mem => by
      obtain ⟨after, spends⟩ := all k mem
      simp [nothing k after] at spends
    rw [this, row, fits.work]
    simp
  · obtain ⟨own, wanted, rfl, address, inside, right⟩ := (serves server).1 mem
    obtain ⟨start, there, found, is_, rfl⟩ := pairs_mem servers wanted
    obtain ⟨_, is', which⟩ := local_rfc t.addresses own
    cases DnsEffect.Lib.ok_inj (is_.symm.trans is')
    cases found with
    | none => exact absurd right (which address inside)
    | some => exact ⟨_, there, rfl, fun removed => by cases removed⟩
  · obtain ⟨_, _, first, -⟩ := use.reply
    exact (unanswered _ _ _ _ _ first).elim
  · obtain ⟨own, -, _, -, rfl⟩ := pairs_mem servers.flip mem
    exact ⟨⟨[], .nil, by simp [startOf, lookup.ServerRow.EMPTY], by simp⟩,
      ⟨[], .nil, by simp [startOf, lookup.ServerRow.EMPTY], by simp⟩⟩
  · rw [row]
    refine ⟨fun first => .inl (tcpFirst.trans first), fun over => ?_⟩
    rcases over with first | ⟨_, _, _, _, _, _, _, _, first, -⟩
    · exact tcpFirst.symm.trans first
    · exact (unanswered _ _ _ _ _ first).elim

end DnsResolver
