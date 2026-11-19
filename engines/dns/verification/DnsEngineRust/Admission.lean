import DnsEngineRust.Lookups

/-! # Lookup admission

`lookup_step`: the translated `Dns.lookup` is `Transition.lookup` or one of
its alternatives (`duplicateHandle`, `busyLookup`, `badLookup`,
`expiredLookup`), whichever the spec state allows. The engine's validity
test decides `Lookup.Valid` (`lookup_valid_spec`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## Servers: valid and distinct -/

/-- The servers of `l` are valid, and none repeats one of `pre` or an
earlier one of `l`. -/
def okFrom (pre : List Dns.Endpoint) : List Dns.Endpoint → Bool
  | [] => true
  | e :: rest => (decide (0 < e.port.val) && !decide (e ∈ pre)) && okFrom (pre ++ [e]) rest

theorem okFrom_iff : ∀ (l pre : List Dns.Endpoint), okFrom pre l = true ↔
    (∀ e ∈ l, 0 < e.port.val) ∧ l.Nodup ∧ ∀ e ∈ l, e ∉ pre := by
  intro l
  induction l with
  | nil => intro pre; simp [okFrom]
  | cons e rest ih =>
    intro pre
    rw [okFrom, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true',
      decide_eq_false_iff_not, ih]
    constructor
    · rintro ⟨⟨hp, hn⟩, hall, hnd, hout⟩
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hp
        · exact hall x hx
      · intro hm
        exact hout e hm (List.mem_append_right _ (List.mem_singleton_self e))
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hn
        · exact fun hp' => hout x hx (List.mem_append_left _ hp')
    · rintro ⟨hall, hnd, hout⟩
      obtain ⟨hnm, hnd⟩ := List.nodup_cons.mp hnd
      refine ⟨⟨hall e (List.mem_cons_self), hout e (List.mem_cons_self)⟩,
        fun x hx => hall x (List.mem_cons_of_mem _ hx), hnd, ?_⟩
      intro x hx hpre
      rcases List.mem_append.mp hpre with hp | hp
      · exact hout x (List.mem_cons_of_mem _ hx) hp
      · rw [List.mem_singleton.mp hp] at hx
        exact hnm hx

theorem sameEndpoint_test (e row : Endpoint) :
    table.SameEndpoint.Insts.Fictionet_engine_dnsTableTestEndpoint.test e row =
      ok (decide (epView row = epView e)) := same_spec row e

theorem servers_valid_loop_spec (servers : Array Endpoint S) (count : Usize)
    (hc : count.val ≤ S.val) :
    ∀ (n : Nat) (at' : Usize), count.val - at'.val = n → at'.val ≤ count.val →
      lookup.servers_valid_loop servers count at' =
        ok (okFrom ((servers.val.map epView).take at'.val)
          (((servers.val.map epView).take count.val).drop at'.val)) := by
  intro n
  induction n with
  | zero =>
    intro at' hn hle
    have hnot : ¬ at' < count := by scalar_tac
    rw [lookup.servers_valid_loop]
    have : ((servers.val.map epView).take count.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp [hnot, this, okFrom]
  | succ n ih =>
    intro at' hn hle
    have hlt : at' < count := by scalar_tac
    have hS : at' < S := by scalar_tac
    have hSv : at'.val < S.val := by scalar_tac
    obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
    have hl : at'.val < ((servers.val.map epView).take count.val).length := by simp; omega
    have hlm : at'.val < (servers.val.map epView).length := by simp; omega
    set e := servers.val[at'.val]'(by rw [array_length]; exact hSv) with he
    have hany := any_spec table.SameEndpoint.Insts.Fictionet_engine_dnsTableTestEndpoint e
      (fun row => decide (epView row = epView e)) (sameEndpoint_test e) servers at' (by omega)
    have hmem : ((servers.val.take at'.val).any (fun row => decide (epView row = epView e))) =
        decide (epView e ∈ (servers.val.map epView).take at'.val) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, ← List.map_take, List.mem_map]
      constructor
      · rintro ⟨x, hx, hxe⟩
        exact ⟨x, hx, of_decide_eq_true hxe⟩
      · rintro ⟨x, hx, hxe⟩
        exact ⟨x, hx, decide_eq_true hxe⟩
    have hhead : ((servers.val.map epView).take count.val)[at'.val]'hl = epView e := by
      simp [he]
    have hnext : (servers.val.map epView).take at1.val =
        (servers.val.map epView).take at'.val ++ [epView e] := by
      rw [hv, List.take_add_one, List.getElem?_eq_getElem hlm]
      simp [he]
    rw [lookup.servers_valid_loop]
    simp only [hlt, hS, ↓reduceIte, index_ok servers at' hSv, bind_ok, Endpoint.valid]
    rw [List.drop_eq_getElem_cons hl, hhead]
    simp only [← he, okFrom]
    have hport : (epView e).port.val = e.port.val := rfl
    by_cases hp : e.port > 0#u16
    · have hpv : 0 < e.port.val := by scalar_tac
      simp only [hp, ↓reduceIte, hany, bind_ok, hmem, hport, hpv, decide_true, Bool.true_and]
      by_cases hin : epView e ∈ (servers.val.map epView).take at'.val
      · simp [hin]
      · simp only [hin, decide_false, ↓reduceIte, Bool.not_false, hadd, bind_ok, Bool.true_and]
        rw [ih at1 (by omega) (by omega), hnext, hv]
        rfl
    · have hpv : ¬ 0 < e.port.val := by scalar_tac
      simp [hp, hpv, hport]

instance : DecidablePred DnsEngine.Endpoint.Valid := fun e => by
  unfold DnsEngine.Endpoint.Valid
  infer_instance

/-- `Lookup.Valid`, but for the handle. -/
def ValidCore (l : DnsEngine.Lookup) : Prop :=
  Dns.Name.Valid l.question.qname ∧ l.servers ≠ [] ∧ l.servers.Nodup ∧
    (∀ e ∈ l.servers, DnsEngine.Endpoint.Valid e) ∧
    l.question.qtype.val ≠ 251 ∧ l.question.qtype.val ≠ 252

theorem take_servers (l : Lookup S) :
    l.servers.val.take l.server_count.val =
      l.servers.val.take (if l.server_count < S then l.server_count.val else S.val) := by
  by_cases h : l.server_count < S
  · simp [h]
  · have : S.val ≤ l.server_count.val := by scalar_tac
    simp only [h, ↓reduceIte]
    rw [List.take_of_length_le (by rw [array_length]; exact this),
      List.take_of_length_le (by rw [array_length])]

instance (l : DnsEngine.Lookup) : Decidable (ValidCore l) := by
  unfold ValidCore
  infer_instance

theorem lookup_valid_spec (l : Lookup S) :
    ∃ b, lookup.valid l = ok b ∧ (b = true ↔ ValidCore (lookupView l)) := by
  have hq : ∀ x : U16, (x = 251#u16) ↔ ((fin16 x).val = 251) := fun x =>
    ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  have hq2 : ∀ x : U16, (x = 252#u16) ↔ ((fin16 x).val = 252) := fun x =>
    ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  unfold lookup.valid
  rw [valid_spec]
  simp only [bind_ok]
  by_cases hn : Dns.Name.Valid (nameView l.question.name)
  · simp only [hn, decide_true, ↓reduceIte]
    by_cases ht : l.question.qtype = 251#u16 ∨ l.question.qtype = 252#u16
    · have hb : ((l.question.qtype = 251#u16) || (l.question.qtype = 252#u16)) = true := by
        simpa using ht
      refine ⟨false, by simp [hb], by simp, fun hv => ?_⟩
      rcases ht with e | e
      · exact (hv.2.2.2.2.1 ((hq _).mp e)).elim
      · exact (hv.2.2.2.2.2 ((hq2 _).mp e)).elim
    · have hb : ((l.question.qtype = 251#u16) || (l.question.qtype = 252#u16)) = false := by
        simpa using ht
      simp only [hb, Bool.false_eq_true, ↓reduceIte, lookup.server_count]
      have hcount : ∃ c : Usize, (if l.server_count < S then ok l.server_count else ok S) = ok c ∧
          c.val = (if l.server_count < S then l.server_count.val else S.val) ∧ c.val ≤ S.val := by
        by_cases h : l.server_count < S
        · exact ⟨l.server_count, by simp [h], by simp [h], by scalar_tac⟩
        · exact ⟨S, by simp [h], by simp [h], le_refl _⟩
      obtain ⟨c, hc, hcv, hcS⟩ := hcount
      rw [hc]
      simp only [bind_ok]
      have hservers : (lookupView l).servers = (l.servers.val.map epView).take c.val := by
        simp only [lookupView]
        rw [take_servers, hcv, List.map_take]
      by_cases hz : c = 0#usize
      · have hz' : c.val = 0 := by rw [hz]; rfl
        refine ⟨false, by simp [hz], by simp, fun hv => (hv.2.1 ?_).elim⟩
        rw [hservers, hz', List.take_zero]
      · have hz' : c.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq e)
        simp only [hz, ↓reduceIte, lookup.servers_valid]
        rw [servers_valid_loop_spec l.servers c hcS (c.val - 0) 0#usize (by simp) (by simp)]
        refine ⟨_, rfl, ?_⟩
        simp only [show (0#usize).val = 0 from rfl, List.take_zero, List.drop_zero]
        rw [okFrom_iff]
        unfold ValidCore
        rw [hservers]
        have hne : (l.servers.val.map epView).take c.val ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_take, List.length_map, array_length, List.length_nil] at this
          omega
        have hvalid : (∀ e ∈ (l.servers.val.map epView).take c.val, 0 < e.port.val) ↔
            (∀ e ∈ (l.servers.val.map epView).take c.val, DnsEngine.Endpoint.Valid e) := by
          rw [← List.map_take]
          constructor
          · intro h e he
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
            exact (epView_valid x).mpr (h _ he)
          · intro h e he
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
            exact (epView_valid x).mp (h _ he)
        rw [hvalid]
        have h1 : (lookupView l).question.qtype.val ≠ 251 := fun e => ht (Or.inl ((hq _).mpr e))
        have h2 : (lookupView l).question.qtype.val ≠ 252 := fun e => ht (Or.inr ((hq2 _).mpr e))
        constructor
        · rintro ⟨hall, hnd, _⟩
          exact ⟨hn, hne, hnd, hall, h1, h2⟩
        · rintro ⟨_, _, hnd, hall, _⟩
          exact ⟨hall, hnd, fun _ _ h => by simp at h⟩
  · exact ⟨false, by simp [hn], by simp, fun hv => (hn hv.1).elim⟩

theorem lookup_valid_iff (s : DnsEngine.State) (l : DnsEngine.Lookup)
    (fresh : ∀ p ∈ s.lookups, p.request.handle ≠ l.handle) :
    DnsEngine.Lookup.Valid s l ↔ ValidCore l := by
  unfold DnsEngine.Lookup.Valid ValidCore
  tauto

/-! ## Handles -/

theorem handle_in_use_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (k : U64) :
    Dns.handle_in_use st k = ok (decide (∃ p ∈ s.lookups, p.request.handle = k.val)) := by
  have hany := any_slots_spec (Pending.Insts.CoreMarkerCopy S A)
    (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) k
    (fun row => decide (row.request.handle = k)) (fun _ => rfl) st.lookups h.lookupsOk
  unfold Dns.handle_in_use
  rw [hany]
  congr 1
  rw [Bool.eq_iff_iff, h.lookups]
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨pendView p, ⟨p, hp, rfl⟩, by simp [pendView, lookupView, he]⟩
  · rintro ⟨q, ⟨p, hp, rfl⟩, he⟩
    exact ⟨p, hp, UScalar.eq_of_val_eq (by simpa [pendView, lookupView] using he)⟩

/-! ## A new lookup -/

/-- The lookup `beginLookup` adds. -/
def fresh (l : DnsEngine.Lookup) (now w : Nat) (udp : Fin (2^16)) : DnsEngine.Pending :=
  { request := l, current := l.question, next := now, remaining := w, tcp := l.tcpFirst,
    edns := l.edns != .off, udpSize := udp }

/-- `lookup::begin` fills a row in place: whatever the row held before,
the lookup it now holds is `beginLookup`'s, with empty tables and zero
send counters. -/
theorem begin_spec (row : Pending S A) (l : Lookup S) (now : U64) (w : U32) (udp : U16) :
    ∃ p, lookup.begin row l now w udp = ok p ∧ p.attempt_count.val = 0 ∧ p.remaining = w ∧
      p.sent_count.val = 0 ∧ p.round_count.val = 0 ∧ p.request = l ∧
      p.udp_sends = Array.repeat S 0#u32 ∧ p.tcp_sends = Array.repeat S 0#u32 ∧ p.preferred = none ∧
      pendView p = fresh (lookupView l) now.val w.val (fin16 udp) := by
  unfold lookup.begin
  cases hm : l.edns <;>
    refine ⟨_, by simp [hm]; rfl, rfl, rfl, rfl, rfl, by cases l; simp_all, rfl, rfl, rfl, ?_⟩ <;>
    simp [pendView, currentView, fresh, lookupView, removedView, ednsView, hm] <;>
    rfl

end DnsEngineRust
