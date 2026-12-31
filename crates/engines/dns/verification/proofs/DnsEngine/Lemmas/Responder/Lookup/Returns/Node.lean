import DnsEngine.Lemmas.Responder.Lookup.Returns.AddOnce
import DnsEngine.Lemmas.Responder.Lookup.Returns.Addresses
import DnsEngine.Lemmas.Responder.Lookup.Returns.Cell
import DnsEngine.Lemmas.Responder.Lookup.Returns.Counted
import DnsEngine.Lemmas.Responder.Lookup.Returns.Negative
import DnsEngine.Lemmas.Responder.Lookup.Returns.Searches

/-! # `node` returns

It goes over the record rows once. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupNegative (AInv)
open DnsEffect.Responder.Resolve (Node.At Node.Put Node.Walk cnameWanted node_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- `node` puts a row in the answer, or finds a copy of it there. -/
private theorem put_returns (hlaw : DnsResponderArena.MemoryLawful MI) {answer : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (inv : AInv MI config held .Answer answer s rp) (fresh : Bool) {z i : Usize} {added : Int}
    (counted : Counted (recordRows MI s) (octetsOf MI s) z i.val added answer) (inUse : i.val < s.records_len.val)
    (zone : ∀ inRows : i.val < (recordRows MI s).length, (recordRows MI s)[i.val].zone = z) :
    ∃ r s' rp', Node.Put MI s rp i fresh r s' rp' ∧ (s'.records_len = s.records_len ∧ s'.zones_len = s.zones_len) ∧
      (r = .Ok () → ∃ answer', AInv MI config held .Answer answer' s' rp' ∧
        Counted (recordRows MI s') (octetsOf MI s') z (i.val + 1) (added + 1) answer') := by
  cases fresh with
  | true =>
    obtain ⟨r, _, _, add, kept⟩ := add_row_returns hlaw inv.toInv .Answer le_rfl inUse (addrRow_low _ (by simp [rank])) .Own [] nofun
    cases r with
    | Err => exact ⟨_, _, _, .addFull rfl add, kept_counts kept.moves, nofun⟩
    | Ok d =>
      obtain ⟨moves, -, grown⟩ := DnsResponderLookupExact.add_answer_ainv MI hlaw inv i inUse add
      obtain ⟨inRows, y, isRow, inv', -⟩ := grown d rfl
      obtain ⟨rows, octets, -⟩ := DnsResponderLookupExact.keeps_rows MI moves.keeps
      refine ⟨_, _, _, .add rfl add, kept_counts moves, fun _ => ⟨_, inv', ?_⟩⟩
      rw [rows, octets]
      exact counted.take inv.good (List.prefix_append ..) inRows (zone inRows) isRow ⟨y, by simp, sameRR_refl y⟩
  | false =>
    obtain ⟨r, _, _, once⟩ := add_once_returns hlaw inv.toInv inUse
    obtain ⟨-, moves, grown⟩ := DnsResponderLookupExact.add_once_ainv MI hlaw inv i inUse once
    refine ⟨_, _, _, .once rfl once, kept_counts moves, fun complete => ?_⟩
    obtain ⟨inRows, y, isRow, added⟩ := grown complete
    obtain ⟨rows, octets, -⟩ := DnsResponderLookupExact.keeps_rows MI moves.keeps
    rw [rows, octets]
    rcases added with ⟨inv', copy⟩ | inv'
    · exact ⟨_, inv', counted.take inv.good List.prefix_rfl inRows (zone inRows) isRow copy⟩
    · exact ⟨_, inv', counted.take inv.good (List.prefix_append ..) inRows (zone inRows) isRow ⟨y, by simp, sameRR_refl y⟩⟩

private theorem node_walk_returns (hlaw : DnsResponderArena.MemoryLawful MI) {answer : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (inv : AInv MI config held .Answer answer s rp) {z : Usize} (inUse : z.val < s.zones_len.val)
    (at_ : Usize) (qtype : U16) (fresh : Bool) : ∃ r s' rp', Node.Walk MI z at_ qtype fresh s rp 0#i32 0#usize r s' rp' :=
  DnsEffect.Lib.climb (n := s.records_len.val)
    (motive := fun i => ∀ {answer} {s1 : responder.Server M Z R B O S X} {rp1} {added : I32},
      s1.records_len = s.records_len ∧ s1.zones_len = s.zones_len → AInv MI config held .Answer answer s1 rp1 →
      Counted (recordRows MI s1) (octetsOf MI s1) z i.val added.val answer → ∃ r s' rp', Node.Walk MI z at_ qtype fresh s1 rp1 added i r s' rp')
    (by scalar_tac)
    (fun i past _ s1 rp1 added same inv _ => by
      rw [← same.1] at past
      by_cases none : added = 0#i32
      · subst none
        obtain ⟨_, _, _, negative⟩ := negative_returns hlaw inv.toInv (by simp [rank]) (by rwa [same.2]) responder.write.NOERROR
        exact ⟨_, _, _, .nodata past negative⟩
      · obtain ⟨_, _, _, additional⟩ := additional_returns hlaw inv.toInv
        exact ⟨_, _, _, .answered past none additional⟩)
    (fun i next lt succ rest _ s1 rp1 added same inv counted => by
      rw [← same.1] at lt
      obtain ⟨row, taken, cell⟩ := cell_returns hlaw inv.good z qtype at_ lt
      cases taken with
      | false =>
        obtain ⟨_, _, _, walk⟩ := rest same inv (by rw [succ]; exact counted.pass)
        exact ⟨_, _, _, .pass cell succ walk⟩
      | true =>
      obtain ⟨r, s2, rp2, put, same', kept⟩ := put_returns hlaw inv fresh counted lt (fun inRows => by
        cases cell with
        | taken _ read _ taken =>
          obtain ⟨_, _, read', _⟩ := row_view MI hlaw (inv.good.toW MI none) i lt
          rw [read', ok.injEq] at read
          rw [read]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at taken
          exact taken.1)
      cases r with
      | Err => exact ⟨_, _, _, .full cell put⟩
      | Ok =>
        obtain ⟨_, inv', counted'⟩ := kept rfl
        obtain ⟨low, most⟩ := counted.most
        rw [DnsResponderLookupAnswerNoDup.ainv_len inv] at most
        obtain ⟨added', count⟩ := count_next added low (by have := answers_few inv.toInv; omega)
        obtain ⟨_, _, _, walk⟩ := rest ⟨same'.1.trans same.1, same'.2.trans same.2⟩ inv' (by rw [succ, count]; exact counted')
        exact ⟨_, _, _, .put cell put count succ walk⟩) 0#usize ⟨rfl, rfl⟩ inv ⟨[], List.nodup_nil, rfl, nofun⟩

theorem node_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held .Answer s rp) {z at_ length : Usize} (inUse : z.val < s.zones_len.val) (named : NameIn MI s rp at_ length) :
    ∃ r s' rp', responder.resolve.Server.node MI s rp z at_ length = ok (r, s', rp') := by
  obtain ⟨_, _, view, here, -⟩ := named_here hlaw named
  obtain ⟨_, valid, -, staged⟩ := named
  obtain ⟨_, beside, -⟩ := DnsResponderLookupExact.beside_answers_spec MI hlaw inv.good z at_ rp.qtype _ valid staged
  obtain ⟨chosen, answered⟩ := answered_type_returns hlaw inv.good rp z view here
  obtain ⟨_, rows⟩ := inv.rows
  have walk (qtype : U16) := node_walk_returns hlaw (.ofRows inv.good inv.data ⟨rows.built, rows.allFrom, rows.isOpen, rfl⟩) inUse at_ qtype
    (rp.answers = 0#usize)
  cases wanted : cnameWanted rp.qtype _ with
  | false =>
    cases chosen with
    | Err => exact ⟨_, _, _, (node_effect ..).mpr (.unheld beside (fun is => nomatch wanted.symm.trans is) answered)⟩
    | Ok qtype =>
      obtain ⟨_, _, _, walk⟩ := walk qtype
      exact ⟨_, _, _, (node_effect ..).mpr (.data beside wanted answered walk)⟩
  | true =>
  obtain ⟨cname, first⟩ := first_at_returns hlaw inv.good z (some responder.store.CNAME) here
  cases cname with
  | none =>
    cases chosen with
    | Err => exact ⟨_, _, _, (node_effect ..).mpr (.unheld beside (fun _ => ⟨_, view, first⟩) answered)⟩
    | Ok qtype =>
      obtain ⟨_, _, _, walk⟩ := walk qtype
      exact ⟨_, _, _, (node_effect ..).mpr (.noCname beside wanted view first answered walk)⟩
  | some c =>
  have lt := DnsResponderLookupFrame.first_at_lt MI s z _ at_ _ first
  obtain ⟨r, s1, _, add, kept⟩ := add_row_returns hlaw inv .Answer le_rfl lt (addrRow_low _ (by simp [rank])) .Own [] nofun
  cases r with
  | Err => exact ⟨_, _, _, (node_effect ..).mpr (.cnameFull beside wanted view first add)⟩
  | Ok d =>
    obtain ⟨_, _, read, _⟩ := row_view MI hlaw ((kept.on_ok d rfl).1.good.toW MI none) c (by rwa [(kept_counts kept.moves).1])
    exact ⟨_, _, _, (node_effect ..).mpr (.cname beside wanted view first add read)⟩

end DnsResponderLookupReturns
