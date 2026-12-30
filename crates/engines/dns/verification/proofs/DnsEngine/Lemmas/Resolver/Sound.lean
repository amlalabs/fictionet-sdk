import DnsEngine.Effect.Resolver.Takes
import DnsEngine.Lemmas.Resolver.Story.Pairs
import DnsEngine.Top.Resolver.Sends
import DnsEngine.Top.Resolver.Servers

/-! # What a lookup asks with

`Sound host set now x`: whatever the lookup `x` sends keeps the rules for `host`, and over TCP it
sends one query after the other. No change of the lookup breaks that. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

/-- Each of these queries had its whole wait before the next one was sent. The wait of the last one
is over at `next`, or already. -/
def Paced (wait now next : Nat) (attempts : List lookup.Attempt) : Prop :=
  attempts.Pairwise (·.sent.val + wait ≤ ·.sent.val) ∧
  ∀ last, attempts.getLast? = some last → last.sent.val ≤ now ∧
    (last.sent.val + wait = next ∨ last.sent.val + wait ≤ now)

section Paced

variable {wait now now' next next' : Nat} {attempts rest : List lookup.Attempt}

theorem Paced.nil : Paced wait now next [] := ⟨.nil, nofun⟩

theorem Paced.clock (paced : Paced wait now next attempts) (later : now ≤ now') :
    Paced wait now' next attempts :=
  ⟨paced.1, fun last at_ => ⟨(paced.2 last at_).1.trans later, (paced.2 last at_).2.imp_right
    (·.trans later)⟩⟩

theorem Paced.sent (paced : Paced wait now next attempts) (due : next ≤ now) {a : lookup.Attempt}
    (at_ : a.sent.val = now) : Paced wait now (now + wait) (attempts ++ [a]) := by
  refine ⟨List.pairwise_append.2 ⟨paced.1, by simp, fun b mem c is_ => ?_⟩, fun last is_ => ?_⟩
  · cases List.mem_singleton.1 is_
    obtain rfl | ⟨front, last, rfl⟩ := attempts.eq_nil_or_concat
    · cases mem
    rw [List.concat_eq_append] at mem paced
    obtain ⟨before, over⟩ := paced.2 last (by simp)
    rcases List.mem_append.1 mem with mem | mem
    · have := (List.pairwise_append.1 paced.1).2.2 b mem last (by simp)
      omega
    · cases List.mem_singleton.1 mem; omega
  · cases Option.some.inj ((List.getLast?_concat ..).symm.trans is_)
    exact ⟨at_.le, .inl (by rw [at_])⟩

/-- Some queries are gone. When the last one is among them, no other one waits. -/
theorem Paced.fewer (paced : Paced wait now next attempts) (sub : rest.Sublist attempts)
    (which : next' = next ∨ rest.Sublist attempts.dropLast) : Paced wait now next' rest := by
  refine ⟨paced.1.sublist sub, fun last at_ => ?_⟩
  obtain rfl | ⟨front, final, rfl⟩ := attempts.eq_nil_or_concat
  · cases List.sublist_nil.1 sub; cases at_
  have mem := List.mem_of_getLast? at_
  rw [List.concat_eq_append] at paced sub which
  obtain ⟨before, over⟩ := paced.2 final (by simp)
  have early (inside : last ∈ front) : last.sent.val ≤ now ∧
      (last.sent.val + wait = next' ∨ last.sent.val + wait ≤ now) := by
    have := (List.pairwise_append.1 paced.1).2.2 last inside final (by simp)
    omega
  rcases which with rfl | sub'
  · rcases List.mem_append.1 (sub.subset mem) with mem | mem
    · exact early mem
    · cases List.mem_singleton.1 mem; exact ⟨before, over⟩
  · exact early (by simpa using sub'.subset mem)

/-- Only the last query can be inside its wait. -/
theorem Paced.waits (paced : Paced wait now next attempts) {a : lookup.Attempt}
    (mem : a ∈ attempts) (waits : now < a.sent.val + wait) : a.sent.val + wait = next := by
  obtain rfl | ⟨front, last, rfl⟩ := attempts.eq_nil_or_concat
  · cases mem
  rw [List.concat_eq_append] at mem paced
  obtain ⟨before, over⟩ := paced.2 last (by simp)
  rcases List.mem_append.1 mem with mem | mem
  · have := (List.pairwise_append.1 paced.1).2.2 a mem last (by simp)
    omega
  · cases List.mem_singleton.1 mem; omega

end Paced

/-- No zone is asked for, no reply may be longer than the host takes, each server that can be
asked is asked from an address of this host, a server that is asked first can be asked and no
query is in flight then, and the queries over TCP are `Paced`. -/
structure Sound (host : Host) (set : resolver.Settings) (now : U64) (x : Held) : Prop where
  type : x.row.question.qtype.val ≠ 252
  offer : x.row.udp_bytes.val ≤ host.receivable
  own : ∀ s ∈ x.servers, s.removed = false → addrOf(s.local) ∈ host.addresses ∧ ∀ port,
    Dns.Endpoint.SameFamily epOf((⟨s.local, port⟩ : fictionet_core.addresses.Endpoint))
      epOf(s.remote)
  prefers : x.row.state = .Live → ∀ place, x.row.preferred = some place →
    ∃ s, x.servers[place.val]? = some s ∧ askable x.row.tcp set.sends_per_server s = true
  fresh : x.row.state = .Live → x.row.preferred ≠ none → x.attempts = []
  paced : x.row.state = .Live → x.row.tcp = true →
    Paced set.tcp_wait_ms.val now.val x.row.next.val x.attempts

variable {host : Host} {set : resolver.Settings} {x x' : Held} {now now' : U64}

/-- The type stays, no offer grows and no server comes back. -/
theorem Sound.next (sound : Sound host set now x)
    (type : x'.row.question.qtype = x.row.question.qtype)
    (offer : x'.row.udp_bytes.val ≤ x.row.udp_bytes.val)
    (servers : ∀ s' ∈ x'.servers, ∃ s ∈ x.servers, s'.remote = s.remote ∧ s'.local = s.local ∧
      (s.removed = true → s'.removed = true))
    (prefers : x'.row.state = .Live → ∀ place, x'.row.preferred = some place →
      ∃ s, x'.servers[place.val]? = some s ∧ askable x'.row.tcp set.sends_per_server s = true)
    (fresh : x'.row.state = .Live → x'.row.preferred ≠ none → x'.attempts = [])
    (paced : x'.row.state = .Live → x'.row.tcp = true →
      Paced set.tcp_wait_ms.val now.val x'.row.next.val x'.attempts) :
    Sound host set now x' := by
  refine ⟨type ▸ sound.type, offer.trans sound.offer, fun s' mem goes => ?_, prefers, fresh, paced⟩
  obtain ⟨s, mem, remote, own, removed⟩ := servers s' mem
  rw [remote, own]
  exact sound.own s mem (by by_contra no; simp [removed (by simpa using no)] at goes)

theorem Sound.aged (sound : Sound host set now x) (later : now.val ≤ now'.val)
    (aged : x.Aged now' x') : Sound host set now' x' := by
  obtain ⟨over, -, rfl⟩ := aged
  cases over
  · exact { sound with paced := fun live tcp => (sound.paced live tcp).clock later }
  · exact ⟨sound.type, sound.offer, sound.own, nofun, nofun, nofun⟩

theorem Sound.later (sound : Sound host set now x) (later : x.Later x') : Sound host set now x' := by
  obtain ⟨_, -, same, rfl⟩ := later
  exact ⟨sound.type, sound.offer, sound.own, sound.prefers, sound.fresh,
    fun live tcp => same tcp ▸ sound.paced live tcp⟩

theorem Sound.forgot {key : U64} (sound : Sound host set now x) (forgot : x.Forgot now x' key) :
    Sound host set now x' := by
  obtain ⟨_, next, rfl, next_⟩ := forgot
  refine ⟨sound.type, sound.offer, sound.own, sound.prefers,
    fun live some_ => by simp [sound.fresh live some_], fun live tcp =>
      (sound.paced live tcp).fewer List.filter_sublist ?_⟩
  split at next_
  · rename_i on
    refine .inr ?_
    obtain none_ | is_ := eq_or_ne x.attempts []
    · simp [none_]
    obtain ⟨front, last, is_⟩ := (x.attempts.eq_nil_or_concat).resolve_left is_
    rw [List.concat_eq_append] at is_
    simp only [is_, List.getLast?_concat, Option.any_some] at on
    simp [is_, on]
  · exact .inl (congrArg _ next_)

theorem Sound.spends (sound : Sound host set now x) {left : Usize} {udp_bytes : U16}
    (less : udp_bytes.val ≤ x.row.udp_bytes.val) :
    Sound host set now { x with row := { x.row with remaining := left, udp_bytes } } :=
  ⟨sound.type, less.trans sound.offer, sound.own, sound.prefers, sound.fresh, sound.paced⟩

theorem Sound.sent {flight : lookup.Attempt} {wait : U64} (sound : Sound host set now x)
    (sent : x.Sent x' set.sends_per_server flight wait) (live : x.row.state = .Live)
    (due : x.row.next.val ≤ now.val) (at_ : flight.sent = now)
    (long : x.row.tcp = true → wait = set.tcp_wait_ms) : Sound host set now x' := by
  obtain ⟨attempts, ⟨next, next_, row⟩, -, size, rows⟩ := sent
  refine sound.next (by rw [row]) (by rw [row]) (fun s' mem => ?_)
    (fun _ place is_ => by rw [row] at is_; cases is_) (fun _ some_ => by rw [row] at some_; exact absurd rfl some_)
    fun _ tcp => ?_
  swap
  · rw [row] at tcp ⊢
    rw [attempts, show next.val = now.val + set.tcp_wait_ms.val by rw [next_, at_, long tcp]]
    exact (sound.paced live tcp).sent due (by rw [at_])
  obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_, _, _, _, at_, -⟩ := rows k _ (List.getElem?_eq_getElem (size ▸ inside))
  rw [List.getElem?_eq_getElem inside, Option.some.injEq] at at_
  exact ⟨_, List.getElem_mem _, by rw [at_], by rw [at_], by rw [at_]; exact id⟩

theorem Sound.replied {flight : lookup.Attempt} {place : Usize} {m : Dns.Message}
    {msg : message.Message} {taken : Taken} (sound : Sound host set now x) (live : x.row.state = .Live)
    (count : x.row.attempts.val = x.attempts.length)
    (replied : x.Replied now set.sends_per_server flight place m msg taken x') :
    Sound host set now x' := by
  have same : ∀ s ∈ x.servers, ∃ s' ∈ x.servers, s.remote = s'.remote ∧ s.local = s'.local ∧
      (s'.removed = true → s.removed = true) := fun s mem => ⟨s, mem, rfl, rfl, id⟩
  have over {state : lookup.State} (over : state ≠ .Live) : Sound host set now (x.become state) :=
    ⟨sound.type, sound.offer, sound.own, fun live => absurd live over, fun live => absurd live over,
      fun live => absurd live over⟩
  cases replied with
  | overTcp _ _ _ _ _ _ _ prefers =>
    exact sound.next rfl le_rfl same (fun _ => prefers) (fun _ _ => rfl) fun _ _ => .nil
  | cut | noEdns => exact over nofun
  | withoutEdns _ servers _ _ _ _ _ alike =>
    refine sound.next rfl le_rfl (fun s' mem => ?_) nofun (fun _ _ => rfl) fun _ _ => .nil
    obtain ⟨s, mem, is_⟩ := List.mem_map.1 (alike ▸ List.mem_map_of_mem
      (f := fun s : lookup.ServerRow => (s.remote, s.local, s.removed, s.udp_sends, s.tcp_sends)) mem)
    simp only [Prod.mk.injEq] at is_
    exact ⟨s, mem, is_.1.symm, is_.2.1.symm, fun gone => is_.2.2.1.symm.trans gone⟩
  | fault _ _ s _ _ _ from_ servers goes =>
    have servers : ∀ s' ∈ x'.servers, ∃ s ∈ x.servers, s'.remote = s.remote ∧
        s'.local = s.local ∧ (s.removed = true → s'.removed = true) := fun s' mem => by
      rcases List.mem_or_eq_of_mem_set (servers ▸ mem) with old | rfl
      · exact same s' old
      · exact ⟨s, List.mem_of_getElem? from_, rfl, rfl, fun _ => rfl⟩
    rcases goes with ⟨-, -, row, -⟩ | ⟨-, -, _, _, -, row, attempts⟩
    · exact sound.next (by rw [row]) (by rw [row]) servers (by rw [row]; nofun) (by rw [row]; nofun)
        (by rw [row]; nofun)
    refine sound.next (by rw [row]) (by rw [row]) servers (by rw [row]; nofun) (by simp [row])
      fun _ tcp => ?_
    rw [row] at tcp ⊢
    rw [attempts]
    refine (sound.paced live tcp).fewer (List.eraseIdx_sublist ..) ?_
    dsimp only
    split <;> rename_i final
    · rw [List.dropLast_eq_eraseIdx (i := place.val) (by omega)]
      exact .inr (.refl _)
    · exact .inl rfl
  | found _ _ found _ _ _ _ goes =>
    cases found with
    | Bizarre => exact goes.elim
    | LeadsTo =>
      obtain ⟨-, rfl⟩ := goes
      refine sound.next rfl le_rfl (fun s' mem => ?_) nofun (fun _ _ => rfl) fun _ _ => .nil
      obtain ⟨s, there, rfl⟩ := List.mem_map.1 (show s' ∈ x.servers.map (renewed now) from mem)
      exact ⟨s, there, rfl, rfl, id⟩
    | Data | NameError | NoData | Loop => obtain ⟨-, rfl⟩ := goes; exact over nofun

theorem Begun.sound {M L S T C R D P : Type} {r : resolver.Resolver M L S T C R D P} {t : Tables}
    {asked : Lookup} (begun : Begun r t asked x) (askable : Askable r.settings asked)
    (receivable : host.receivable = r.settings.udp_reply_bytes.val)
    (addresses : host.addresses = t.addresses.val.map fun own => addrOf(own)) :
    Sound host r.settings r.now x := by
  obtain ⟨none_, servers, _, _, row, -⟩ := begun
  refine ⟨fun axfr => ?_, by rw [row, receivable], fun s mem goes => ?_, by rw [row]; nofun,
    fun _ _ => none_, fun _ _ => none_ ▸ .nil⟩
  · rw [row] at axfr
    exact askable.1 0#u16 [] none .udp ⟨_, List.mem_singleton_self _, axfr⟩ rfl
  · obtain ⟨own, -, found, is_, rfl⟩ := pairs_mem servers.flip mem
    obtain ⟨_, is', which⟩ := local_rfc t.addresses own
    cases DnsEffect.Lib.ok_inj (is_.symm.trans is')
    cases found with
    | none => cases goes
    | some => exact ⟨by rw [addresses]; exact List.mem_map_of_mem which.1, which.2.1⟩

end DnsResolver
