import DnsEngine.Effect.Resolver.Takes
import DnsEngine.Lemmas.Resolver.Story.Pairs
import DnsEngine.Top.Resolver.Sends
import DnsEngine.Top.Resolver.Servers

/-! # What a lookup asks with

`Sound host sends x`: whatever the lookup `x` sends keeps the rules for `host`. No change of
the lookup breaks that. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

/-- No zone is asked for, no reply may be longer than the host takes, each server that can be
asked is asked from an address of this host, and a server that is asked first can be asked. -/
structure Sound (host : Host) (sends : U32) (x : Held) : Prop where
  type : x.row.question.qtype.val ≠ 252
  offer : x.row.udp_bytes.val ≤ host.receivable
  own : ∀ s ∈ x.servers, s.removed = false → addrOf(s.local) ∈ host.addresses ∧ ∀ port,
    Dns.Endpoint.SameFamily epOf((⟨s.local, port⟩ : fictionet_core.addresses.Endpoint))
      epOf(s.remote)
  prefers : x.row.state = .Live → ∀ place, x.row.preferred = some place →
    ∃ s, x.servers[place.val]? = some s ∧ askable x.row.tcp sends s = true

variable {host : Host} {sends : U32} {x x' : Held} {now : U64}

/-- The type stays, no offer grows and no server comes back. -/
theorem Sound.next (sound : Sound host sends x)
    (type : x'.row.question.qtype = x.row.question.qtype)
    (offer : x'.row.udp_bytes.val ≤ x.row.udp_bytes.val)
    (servers : ∀ s' ∈ x'.servers, ∃ s ∈ x.servers, s'.remote = s.remote ∧ s'.local = s.local ∧
      (s.removed = true → s'.removed = true))
    (prefers : x'.row.state = .Live → ∀ place, x'.row.preferred = some place →
      ∃ s, x'.servers[place.val]? = some s ∧ askable x'.row.tcp sends s = true) :
    Sound host sends x' := by
  refine ⟨type ▸ sound.type, offer.trans sound.offer, fun s' mem goes => ?_, prefers⟩
  obtain ⟨s, mem, remote, own, removed⟩ := servers s' mem
  rw [remote, own]
  exact sound.own s mem (by by_contra no; simp [removed (by simpa using no)] at goes)

theorem Sound.aged (sound : Sound host sends x) (aged : x.Aged now x') :
    Sound host sends x' := by
  obtain ⟨over, -, rfl⟩ := aged
  cases over
  · exact sound
  · exact ⟨sound.type, sound.offer, sound.own, nofun⟩

theorem Sound.later (sound : Sound host sends x) (later : x.Later x') : Sound host sends x' := by
  obtain ⟨_, -, rfl⟩ := later
  exact ⟨sound.type, sound.offer, sound.own, sound.prefers⟩

theorem Sound.forgot {key : U64} (sound : Sound host sends x) (forgot : x.Forgot now x' key) :
    Sound host sends x' := by
  obtain ⟨_, _, rfl, -⟩ := forgot
  exact ⟨sound.type, sound.offer, sound.own, sound.prefers⟩

theorem Sound.spends (sound : Sound host sends x) {left : Usize} {udp_bytes : U16}
    (less : udp_bytes.val ≤ x.row.udp_bytes.val) :
    Sound host sends { x with row := { x.row with remaining := left, udp_bytes } } :=
  ⟨sound.type, less.trans sound.offer, sound.own, sound.prefers⟩

theorem Sound.sent {flight : lookup.Attempt} {wait : U64} (sound : Sound host sends x)
    (sent : x.Sent x' flight wait) : Sound host sends x' := by
  obtain ⟨-, ⟨next, -, row⟩, -, size, rows⟩ := sent
  refine sound.next (by rw [row]) (by rw [row]) (fun s' mem => ?_)
    fun _ place is_ => by rw [row] at is_; cases is_
  obtain ⟨k, inside, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨_, _, _, _, at_, -⟩ := rows k _ (List.getElem?_eq_getElem (size ▸ inside))
  rw [List.getElem?_eq_getElem inside, Option.some.injEq] at at_
  exact ⟨_, List.getElem_mem _, by rw [at_], by rw [at_], by rw [at_]; exact id⟩

theorem Sound.replied {flight : lookup.Attempt} {place : Usize} {m : Dns.Message}
    {msg : message.Message} {taken : Taken} (sound : Sound host sends x)
    (replied : x.Replied now sends flight place m msg taken x') : Sound host sends x' := by
  have same : ∀ s ∈ x.servers, ∃ s' ∈ x.servers, s.remote = s'.remote ∧ s.local = s'.local ∧
      (s'.removed = true → s.removed = true) := fun s mem => ⟨s, mem, rfl, rfl, id⟩
  have over {state : lookup.State} (over : state ≠ .Live) : Sound host sends (x.become state) :=
    ⟨sound.type, sound.offer, sound.own, fun live => absurd live over⟩
  cases replied with
  | overTcp _ _ _ _ _ _ _ prefers =>
    exact sound.next rfl le_rfl same fun _ => prefers
  | cut | noEdns => exact over nofun
  | withoutEdns _ servers _ _ _ _ _ alike =>
    refine sound.next rfl le_rfl (fun s' mem => ?_) nofun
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
    rcases goes with ⟨-, -, row, -⟩ | ⟨-, -, _, _, -, row, -⟩ <;>
      exact sound.next (by rw [row]) (by rw [row]) servers (by rw [row]; nofun)
  | found _ _ found _ _ _ _ goes =>
    cases found with
    | Bizarre => exact goes.elim
    | LeadsTo =>
      obtain ⟨-, rfl⟩ := goes
      refine sound.next rfl le_rfl (fun s' mem => ?_) nofun
      obtain ⟨s, there, rfl⟩ := List.mem_map.1 (show s' ∈ x.servers.map (renewed now) from mem)
      exact ⟨s, there, rfl, rfl, id⟩
    | Data | NameError | NoData | Loop => obtain ⟨-, rfl⟩ := goes; exact over nofun

theorem Begun.sound {M L S T C R D P : Type} {r : resolver.Resolver M L S T C R D P} {t : Tables}
    {asked : Lookup} (begun : Begun r t asked x) (askable : Askable r.settings asked)
    (receivable : host.receivable = r.settings.udp_reply_bytes.val)
    (addresses : host.addresses = t.addresses.val.map fun own => addrOf(own)) :
    Sound host sends x := by
  obtain ⟨-, servers, _, _, row, -⟩ := begun
  refine ⟨fun axfr => ?_, by rw [row, receivable], fun s mem goes => ?_, by rw [row]; nofun⟩
  · rw [row] at axfr
    exact askable.1 0#u16 [] none .udp ⟨_, List.mem_singleton_self _, axfr⟩ rfl
  · obtain ⟨own, -, found, is_, rfl⟩ := pairs_mem servers.flip mem
    obtain ⟨_, is', which⟩ := local_rfc t.addresses own
    cases DnsEffect.Lib.ok_inj (is_.symm.trans is')
    cases found with
    | none => cases goes
    | some => exact ⟨by rw [addresses]; exact List.mem_map_of_mem which.1, which.2.1⟩

end DnsResolver
