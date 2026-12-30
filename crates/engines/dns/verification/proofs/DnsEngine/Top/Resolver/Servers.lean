import Dns.Facts.ProtoSpec
import DnsEngine.Effect.Lib.Search
import DnsEngine.Lemmas.Resolver.Endpoint

/-! # The servers a lookup may name, and the address its queries go from -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

private theorem before_ok (servers : Slice Server) (at_ : Usize)
    (inside : at_.val < servers.val.length) (sound : Bool) (i : Usize) :
    ∃ r, resolver.servers_sound_loop0_loop0 servers sound at_ i = ok r ∧
      (r = true ↔ sound = true ∧ ∀ j, i.val ≤ j → (h : j < at_.val) →
        servers.val[j].remote ≠ servers.val[at_.val].remote) := by
  unfold resolver.servers_sound_loop0_loop0
  by_cases below : i.val < at_.val
  · obtain ⟨next, step, after⟩ := Loop.loopIndex_next i at_ below
    obtain ⟨r, rest, iff⟩ := before_ok servers at_ inside
      (sound && !decide (servers.val[i.val].remote = servers.val[at_.val].remote)) next
    refine ⟨r, ?_, ?_⟩
    · simpa [show i < at_ from below, index_eq servers i (by omega), index_eq servers at_ inside,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        AddressSame.endpoint_eq, step] using rest
    rw [iff, after]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc,
      and_congr_right_iff]
    refine fun _ => ⟨fun ⟨here, on⟩ j from_ lt => ?_, fun all =>
      ⟨all _ (le_refl _) below, fun j from_ lt => all j (by omega) lt⟩⟩
    by_cases same : j = i.val
    · exact same ▸ here
    · exact on j (by omega) lt
  · exact ⟨sound, by simp [show ¬ i < at_ from below],
      ⟨fun h => ⟨h, fun j _ _ => by omega⟩, And.left⟩⟩
termination_by at_.val - i.val
decreasing_by omega

private theorem each_ok (servers : Slice Server) (sound : Bool) (i : Usize) :
    ∃ r, resolver.servers_sound_loop0 servers sound i = ok r ∧
      (r = true ↔ sound = true ∧ ∀ j, i.val ≤ j → (h : j < servers.val.length) →
        servers.val[j].remote.port ≠ 0#u16 ∧
          ∀ k, (h' : k < j) → servers.val[k].remote ≠ servers.val[j].remote) := by
  unfold resolver.servers_sound_loop0
  by_cases below : i.val < servers.val.length
  · obtain ⟨next, step, after⟩ := Loop.loopIndex_next i (Slice.len servers) (by simpa using below)
    obtain ⟨one, before, iff_one⟩ := before_ok servers i below
      (sound && servers.val[i.val].remote.port != 0#u16) 0#usize
    obtain ⟨r, rest, iff⟩ := each_ok servers one next
    refine ⟨r, ?_, ?_⟩
    · simpa [show i < Slice.len servers by simpa using below, index_eq servers i below, before,
        step] using rest
    rw [iff, iff_one, after]
    simp only [Bool.and_eq_true, bne_iff_ne, and_assoc, and_congr_right_iff]
    refine fun _ => ⟨fun ⟨port, apart, on⟩ j from_ lt => ?_, fun all =>
      ⟨(all _ (le_refl _) below).1, fun k _ lt => (all _ (le_refl _) below).2 k lt,
        fun j from_ lt => all j (by omega) lt⟩⟩
    by_cases same : j = i.val
    · subst same
      exact ⟨port, fun k lt => apart k (by simp) lt⟩
    · exact on j (by omega) lt
  · exact ⟨sound, by simp [show ¬ i < Slice.len servers by simpa using below],
      ⟨fun h => ⟨h, fun j _ _ => by omega⟩, And.left⟩⟩
termination_by servers.val.length - i.val
decreasing_by omega

/-- A lookup is taken in only with servers a query can go to: at least one, no more
than there is room for, each with an address and a port other than 0
(`Endpoint.Valid`), and none twice. -/
theorem servers_rfc (servers : Slice Server) (most : Usize) :
    ∃ r, resolver.servers_sound servers most = ok r ∧
      (r = true ↔ servers.val ≠ [] ∧ servers.val.length ≤ most.val ∧
        (∀ s ∈ servers.val, Dns.Endpoint.Valid epOf(s.remote)) ∧
        (servers.val.map fun s => epOf(s.remote)).Nodup) := by
  obtain ⟨r, sound, iff⟩ := each_ok servers true 0#usize
  have valid : ∀ e : Endpoint, Dns.Endpoint.Valid epOf(e) ↔ e.port ≠ 0#u16 := by
    intro e
    simp only [Dns.Endpoint.Valid, DnsEngineConfig.address_length]
    refine ⟨fun h zero => by simp [zero] at h, fun h => ⟨by split <;> simp, ?_⟩⟩
    exact Nat.pos_of_ne_zero fun zero => h (UScalar.eq_of_val_eq zero)
  have apart : (servers.val.map fun s => epOf(s.remote)).Nodup ↔
      ∀ j, (h : j < servers.val.length) → ∀ k, (h' : k < j) →
        servers.val[k].remote ≠ servers.val[j].remote := by
    simp only [List.Nodup, List.pairwise_iff_getElem, List.length_map, List.getElem_map, ne_eq,
      DnsEngineConfig.endpoint_inj]
    exact ⟨fun h j lt k below => h k j (by omega) lt below,
      fun h k j _ lt below => h j lt k below⟩
  have rows : r = true ↔ (∀ s ∈ servers.val, Dns.Endpoint.Valid epOf(s.remote)) ∧
      (servers.val.map fun s => epOf(s.remote)).Nodup := by
    rw [iff, apart, List.forall_mem_iff_forall_getElem]
    simp only [valid]
    exact ⟨fun ⟨_, h⟩ => ⟨fun j lt => (h j (by simp) lt).1, fun j lt => (h j (by simp) lt).2⟩,
      fun h => ⟨trivial, fun j _ lt => ⟨h.1 j lt, h.2 j lt⟩⟩⟩
  by_cases bad : servers.val = [] ∨ most.val < servers.val.length
  · refine ⟨false, ?_, iff_of_false Bool.false_ne_true fun ⟨some_, room, _⟩ => ?_⟩
    · rcases bad with none_ | many
      · simp [resolver.servers_sound, core.slice.Slice.is_empty, none_]
      · simp [resolver.servers_sound, core.slice.Slice.is_empty,
          show Slice.len servers > most by simpa using many]
    · rcases bad with none_ | many
      · exact some_ none_
      · omega
  · rw [not_or, not_lt] at bad
    refine ⟨r, ?_, rows.trans ⟨fun h => ⟨bad.1, bad.2, h⟩, fun h => h.2.2⟩⟩
    simpa [resolver.servers_sound, core.slice.Slice.is_empty, bad.1,
      show ¬ Slice.len servers > most by simpa using bad.2] using sound

/-- A query goes from the first address of this host that has the server's family
(`Endpoint.SameFamily`, RFC 791 3.1, RFC 8200 3) and is the one the program named
for the server, if it named one. Without such an address the server cannot be asked. -/
theorem local_rfc (addresses : Slice Address) (server : Server) :
    let fits := fun own : Address =>
      (∀ port, Dns.Endpoint.SameFamily epOf((⟨own, port⟩ : Endpoint)) epOf(server.remote)) ∧
        ∀ wanted, server.local = some wanted → addrOf(own) = addrOf(wanted)
    ∃ r, resolver.local_for addresses server = ok r ∧
      match r with
      | some own => own ∈ addresses.val ∧ fits own
      | none => ∀ own ∈ addresses.val, ¬ fits own := by
  intro fits
  have reads : ∀ own : Address, fits own ↔
      EndpointsProofs.isV4 own = EndpointsProofs.isV4 server.remote.address ∧
        ∀ wanted, server.local = some wanted → wanted = own := by
    intro own
    refine and_congr ⟨fun h => ?_, fun h port => ?_⟩ ?_
    · exact (DnsEngineConfig.same_family_iff ⟨own, 0#u16⟩ _).mp (h _)
    · exact (DnsEngineConfig.same_family_iff ⟨own, port⟩ _).mpr h
    · simp only [DnsEngineConfig.address_inj, eq_comm]
  obtain ⟨r, answer, found⟩ := search (n := Slice.len addresses)
    (fits := fun j => ∃ own, addresses.val[j]? = some own ∧ fits own)
    (hit := fun i => addresses.val[i.val]?) (miss := none)
    (loop := resolver.local_for_loop addresses server) (turn := fun i below => by
      have below : i.val < addresses.val.length := by simpa using below
      have here : (∃ own, addresses.val[i.val]? = some own ∧ fits own) ↔
          fits addresses.val[i.val] := by simp [List.getElem?_eq_getElem below]
      rw [here, reads]
      rw [resolver.local_for_loop.eq_def]
      obtain ⟨remote, wanted⟩ := server
      by_cases family : EndpointsProofs.isV4 addresses.val[i.val] = EndpointsProofs.isV4 remote.address <;>
        cases wanted <;>
        simp [show i < Slice.len addresses by simpa using below, index_eq addresses i below,
          EndpointsProofs.is_v4_spec, AddressSame.address_eq, List.getElem?_eq_getElem below, family]
      exact (em _).imp (fun h => ⟨h, by simp [h]⟩) fun h => ⟨h, by simp [h]⟩) (stop := fun i past => by
      unfold resolver.local_for_loop
      simp [show ¬ i < Slice.len addresses by simpa using past]) 0#usize
  refine ⟨r, answer, ?_⟩
  rcases found with ⟨k, _, _, ⟨own, at_, fit⟩, _, rfl⟩ | ⟨none_, rfl⟩
  · simp only [at_]
    exact ⟨List.mem_of_getElem? at_, fit⟩
  · intro own mem fit
    obtain ⟨j, lt, is⟩ := List.getElem_of_mem mem
    exact none_ j (by simp) (by simpa using lt) ⟨own, by simp [lt, is], fit⟩

end DnsResolver
