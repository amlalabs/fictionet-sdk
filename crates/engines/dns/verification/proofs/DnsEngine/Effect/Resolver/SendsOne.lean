import DnsEngine.Effect.Resolver.Send
import DnsEngine.Lemmas.Resolver.OnlyAt
import DnsEngine.Top.Resolver.Choice

/-! # A query that goes out changes only its own lookup -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- What `record` writes is what `Sent` says. -/
private theorem record_sent {row row' : lookup.LookupRow}
    {servers servers' : Slice lookup.ServerRow} {attempts attempts' : Slice lookup.Attempt}
    {a : lookup.Attempt} {wait : U64} {sends : U32}
    (run : lookup.record row servers attempts a wait sends = ok (row', servers', attempts')) :
    Held.Sent ⟨row, servers.val, attempts.val.take row.attempts.val⟩
      ⟨row', servers'.val, attempts'.val.take row'.attempts.val⟩ sends a wait := by
  obtain ⟨⟨next, until_, row_, more, less, over, was, udp, tcp, round, at_, set_, udp_, tcp_⟩, inside,
    adds⟩ := record_ok run
  obtain ⟨_, round', all⟩ := round_ok servers row.tcp sends
  cases ok_inj (round.symm.trans round')
  simp only [List.mem_filter, and_imp] at all
  refine ⟨?_, ⟨next, until_, row_⟩, less, by rw [set_]; cases over <;> simp,
    fun k s (here : servers.val[k]? = some s) => ?_⟩
  · simp only [adds, more]
    rw [List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self inside]; rfl
  have start : (if over then servers.val.map fresh else servers.val)[k]? =
      some { s with tried := if over then false else s.tried } := by
    cases over <;> simp [here, fresh]
  rw [set_]
  by_cases same : k = a.server.val
  · obtain rfl := Option.some.inj (at_.symm.trans (same ▸ start))
    subst same
    refine ⟨_, _, udp, tcp, List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1, ?_, ?_,
      fun other => absurd rfl other⟩
    · rw [udp_]; cases row.tcp <;> simp
    · rw [tcp_]; cases row.tcp <;> simp
  · refine ⟨_, s.next, s.udp_sends, s.tcp_sends, by rw [List.getElem?_set_ne (Ne.symm same), start],
      by simp [same], by simp [same], fun _ => ?_⟩
    cases over with
    | true => nofun
    | false => exact fun tried => ⟨tried, fun every => nomatch all.2 every⟩

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `send`: the lookup at `slot` sent the query, the draw is used, and all else is as it
was. -/
theorem sends_one (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (rows : RowsFit r t)
    {slot server : Usize} {row : lookup.LookupRow} (at_ : t.lookups.val[slot.val]? = some row)
    {route : fictionet_engine_dns.Route} {draw : Draw} {wait : U64} {out : Output}
    (run : resolver.Resolver.send mem r slot server route draw wait = ok (out, r')) :
    ∃ t' x' question,
      let x : Held := ⟨row, t.serversOf r.settings slot row, t.attemptsOf r.settings slot row⟩
      let a : lookup.Attempt :=
        { route, draw, opt := if row.edns then some row.udp_bytes else none, sent := r.now, server }
      out = .Query row.handle route draw.id question a.opt ∧
      names.Name.with_case row.question.name draw.case = ok question.name ∧
      question = { row.question with «name» := question.name } ∧
      TablesOf mem r' t' ∧ Keeps r r' t t' ∧ r'.now = r.now ∧ r'.draw = none ∧
      t'.connections = t.connections ∧ OnlyAt r.settings t t' slot x' ∧ 
        x.Sent x' r.settings.sends_per_server a wait := by
  obtain ⟨t', row', servers, servers', own, own', cased, tables', r_, t_, rfl, name_, servers_,
    records, lookups, now_, outside, own_, now_', outside'⟩ := send_ok lawful tables at_ run
  have sent := record_sent records
  obtain ⟨⟨_, -, row_, more, -⟩, inside, -⟩ := record_ok records
  have fits := rows slot row at_
  have work : row'.attempts.val ≤ r.settings.work.val := by
    rw [own_, List.length_take] at inside
    omega
  have changed := only_at rows (List.getElem?_eq_some_iff.mp at_).1 lookups
    (fun j out => outside j (by have := fits.servers; omega)) outside'
  have same : t'.serversOf r.settings slot row' = servers'.val := by
    rw [← now_, Tables.serversOf, row_]; rfl
  have same' : t'.attemptsOf r.settings slot row' = own'.val.take row'.attempts.val := by
    rw [← now_', List.take_take, Nat.min_eq_left work]; rfl
  have few : own.val.take row.attempts.val = t.attemptsOf r.settings slot row := by
    rw [own_, List.take_take, Nat.min_eq_left (by have := fits.work; omega)]; rfl
  rw [same, same'] at changed
  rw [servers_, few] at sent
  refine ⟨t', _, { row.question with «name» := cased }, ?_, ?_, rfl, tables', ?_, by rw [r_],
    by rw [r_], by rw [t_], changed, sent⟩
  · rw [row_]
  · rw [row_] at name_; exact name_
  · exact ⟨by rw [r_], by rw [r_], by rw [t_], by rw [t_]⟩

end DnsResolver
