import DhcpEngine.Lemmas.Server.TableD
import DhcpEngine.Lemmas.Server.Choice

/-! # The offer a SELECTING DHCPREQUEST answers (RFC 2131 section 3.1 step 4)

`answered_spec`: `Server::answered` (`engines/dhcp/src/server/acknowledge.rs`)
returns, for a SELECTING request, a held offer row of the requested address,
the client's key on the request's pool, and the request's 'xid'; for the
other forms, none. `conflicts_spec`: `table::conflicts a b` answers `false`
only when no code has two values in `a` and `b` (RFC 2131 section 3.1
step 4: the DHCPACK's parameters "SHOULD NOT conflict" with the
DHCPOFFER's). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerTableD

namespace DhcpServerAnswered

variable {M B O D J : Type}

/-- Row `o` is the offer of address `a` to `key` on pool row `pool` for
'xid' `xid` (`table::is_offer`). -/
def offerB (pool : Usize) (key : server.Key) (a xid : U32) (o : server.Offer) : Bool :=
  decide (o.pool = pool) && decide (o.address = a) && decide (o.xid = xid) &&
    decide (keyOf o.key = keyOf key)

theorem is_offer_spec (o : server.Offer) (pool : Usize) (key : server.Key) (a xid : U32)
    (ho : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_offer o pool key a xid = ok (offerB pool key a xid o) := by
  unfold server.table.is_offer offerB
  by_cases hp : o.pool = pool
  · by_cases ha : o.address = a
    · by_cases hx : o.xid = xid
      · simp [hp, ha, hx, same_key_spec _ _ ho hk]
      · simp [hp, ha, hx]
    · simp [hp, ha]
  · simp [hp]

theorem offer_row_loop_spec (rows : Slice server.Offer) (len : Usize) (pool : Usize)
    (key : server.Key) (a xid : U32) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∀ n (i : Usize), len.val - i.val = n → i.val ≤ len.val →
      ∃ r, server.table.offer_row_loop rows len pool key a xid i = ok r ∧
        ∀ j, r = some j → ∃ h : j.val < rows.val.length, j.val < len.val ∧
          offerB pool key a xid (rows.val[j.val]'h) = true := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    refine ⟨none, ?_, fun j hj => by cases hj⟩
    rw [server.table.offer_row_loop]
    have : ¬ (i < len) := by show ¬ (i.val < len.val); omega
    simp only [this, ↓reduceIte]
  | succ n ih =>
    intro i hn hi
    have hlt : i.val < len.val := by omega
    have hilt : i < len := hlt
    have hrl : i.val < rows.val.length := by omega
    obtain ⟨o, ho, hov⟩ := Library.ok_of_spec (Slice.index_usize_spec rows i hrl)
    have hok : o.key.length.val ≤ 255 := by
      rw [hov]
      exact hrows _ (getElem_mem_take _ _ _ hlt hrl)
    rw [server.table.offer_row_loop]
    simp only [hilt, ↓reduceIte, ho, bind_ok, is_offer_spec o pool key a xid hok hk]
    cases hc : offerB pool key a xid o with
    | true =>
      refine ⟨some i, by simp, fun j hj => ?_⟩
      cases hj
      exact ⟨hrl, hlt, by rw [← hov]; exact hc⟩
    | false =>
      obtain ⟨i2, hi2, hi2v⟩ := add_one i len hlt
      obtain ⟨r, hr, hrv⟩ := ih i2 (by omega) (by omega)
      exact ⟨r, by simp [hi2, hr], hrv⟩

/-- `answered`: for a SELECTING request, a held offer of the requested
address to the client on its pool, for the request's 'xid'; none for the
other forms. -/
theorem answered_spec (inst : server.Memory M B O D J)
    (config : server.config.Config) (laws : Laws inst) (s : server.Server M B O D J)
    (hI : Inv inst config s) (pool : Usize) (key : server.Key) (hk : key.length.val ≤ 255)
    (kind : server.receive.RequestKind) (xid : U32) :
    ∃ res, server.acknowledge.Server.answered inst s pool key kind xid = ok res ∧
      ∀ o, res = some o → o ∈ offersOf inst s ∧ o.pool = pool ∧ keyOf o.key = keyOf key ∧
        o.xid = xid ∧ ∃ q a, kind = .Selecting q a ∧ o.address = a := by
  unfold server.acknowledge.Server.answered
  cases kind with
  | Rebooting a => exact ⟨none, rfl, fun o ho => by cases ho⟩
  | Extending a => exact ⟨none, rfl, fun o ho => by cases ho⟩
  | Selecting q a =>
    obtain ⟨so, back, href, ⟨_, _⟩⟩ := laws.offers s.arenas.offers
    have hview : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers = so.val := by
      simp [viewOf, href]
    have hlen : s.offers_len.val ≤ so.val.length := by rw [← hview]; exact hI.olen
    have hrows : ∀ o ∈ so.val.take s.offers_len.val, o.key.length.val ≤ 255 := by
      intro o ho
      apply (hI.offers o _).key
      simp only [offersOf, hview]
      exact ho
    obtain ⟨r, hr, hrv⟩ := offer_row_loop_spec so s.offers_len pool key a xid hlen hrows hk _
      0#usize rfl (by simp)
    simp only [href, bind_ok]
    rw [server.table.offer_row, hr, bind_ok]
    cases r with
    | none => exact ⟨none, rfl, fun o ho => by cases ho⟩
    | some j =>
      obtain ⟨hj, hjl, hb⟩ := hrv j rfl
      obtain ⟨o1, ho1, ho1v⟩ := Library.ok_of_spec (Slice.index_usize_spec so j hj)
      simp only [ho1, bind_ok]
      refine ⟨some o1, rfl, fun o ho => ?_⟩
      cases ho
      have hb' : offerB pool key a xid o1 = true := by rw [ho1v]; exact hb
      simp only [offerB, Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨⟨⟨hp, ha⟩, hx⟩, hkey⟩ := hb'
      refine ⟨?_, hp, hkey, ⟨hx, q, a, ⟨rfl, ha⟩⟩⟩
      simp only [offersOf, hview]
      rw [ho1v]
      exact getElem_mem_take _ _ _ hjl hj

/-! ## Conflicting parameters -/

/-- The octets entry `e` of `a` gives its code. -/
def entryOf (a : server.Params) (e : server.Stored) : Dhcp.Bytes :=
  octs ((a.octets.val.drop e.start.val).take e.length.val)

theorem entry_conflicts_spec (a : server.Params) (e : server.Stored) (b : server.Params)
    (he : e.start.val + e.length.val ≤ 308) (hb : b.count.val ≤ 154)
    (hbw : ∀ x ∈ b.entries.val.take b.count.val, x.start.val + x.length.val ≤ 308) :
    ∃ r, server.table.entry_conflicts a e b = ok r ∧
      (r = false → ∀ w, paramsOf b (oct e.code) = some w → entryOf a e = w) := by
  unfold server.table.entry_conflicts server.table.param_of
  rw [DhcpServerPicks.param_of_loop_spec b e.code hb _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  have hcongr : (b.entries.val.take b.count.val).find? (fun x => oct x.code == oct e.code) =
      (b.entries.val.take b.count.val).find? (fun x => x.code == e.code) :=
    DhcpServerChoice.find?_congr _ _ _ (fun x _ => DhcpServerPicks.oct_beq x.code e.code)
  cases hf : (b.entries.val.take b.count.val).find? (fun x => x.code == e.code) with
  | none =>
    simp only [Option.map_none, bind_ok]
    refine ⟨false, rfl, fun _ w hw => ?_⟩
    unfold paramsOf at hw
    rw [hcongr, hf] at hw
    cases hw
  | some x =>
    have hx := hbw x (DhcpServerChoice.find?_mem _ _ x hf)
    have hmax := DhcpEncode.usize_max_ge_2_32
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec (Usize.add_spec
      (x := UScalar.cast .Usize e.start) (y := UScalar.cast .Usize e.length) (by
        rw [DhcpServerChoice.cast16_val, DhcpServerChoice.cast8_val]; omega))
    rw [DhcpServerChoice.cast16_val, DhcpServerChoice.cast8_val] at hi1v
    obtain ⟨mine, hmine, hminev⟩ := Library.ok_of_spec
      (Array.index_SliceIndexRangeUsizeSlice.step a.octets
        { start := UScalar.cast .Usize e.start, «end» := i1 }
        (by change (UScalar.cast .Usize e.start).val ≤ i1.val
            rw [DhcpServerChoice.cast16_val]; omega)
        (by change i1.val ≤ (308#usize).val; simp; omega))
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec (Usize.add_spec
      (x := UScalar.cast .Usize x.start) (y := UScalar.cast .Usize x.length) (by
        rw [DhcpServerChoice.cast16_val, DhcpServerChoice.cast8_val]; omega))
    rw [DhcpServerChoice.cast16_val, DhcpServerChoice.cast8_val] at hi2v
    obtain ⟨sb, hsb, hsbv⟩ := Library.ok_of_spec
      (Array.index_SliceIndexRangeUsizeSlice.step b.octets
        { start := UScalar.cast .Usize x.start, «end» := i2 }
        (by change (UScalar.cast .Usize x.start).val ≤ i2.val
            rw [DhcpServerChoice.cast16_val]; omega)
        (by change i2.val ≤ (308#usize).val; simp; omega))
    have hmine' := hmine
    have hsb' := hsb
    simp only [Array.index_SliceIndexRangeUsizeSlice] at hmine' hsb'
    simp [lift, hi1, hmine', hi2, hsb', DhcpServerPicks.same_octets_spec]
    by_cases heq : mine.val = sb.val
    swap
    · exact Or.inr heq
    refine Or.inl ⟨heq, fun w hw => ?_⟩
    unfold paramsOf at hw
    rw [hcongr, hf, Option.map_some, Option.some.injEq] at hw
    rw [← hw, entryOf]
    congr 1
    rw [hminev.1, hsbv.1] at heq
    simp only [List.slice, DhcpServerChoice.cast16_val, hi1v, hi2v] at heq
    simpa using heq

theorem conflicts_loop_spec (a b : server.Params) (ha : a.count.val ≤ 154)
    (haw : ∀ x ∈ a.entries.val.take a.count.val, x.start.val + x.length.val ≤ 308)
    (hb : b.count.val ≤ 154)
    (hbw : ∀ x ∈ b.entries.val.take b.count.val, x.start.val + x.length.val ≤ 308) :
    ∀ n (i : Usize), a.count.val - i.val = n → i.val ≤ a.count.val →
      ∃ r, server.table.conflicts_loop a b i = ok r ∧
        (r = false → ∀ k (hk : k < a.entries.val.length), i.val ≤ k → k < a.count.val →
          ∀ w, paramsOf b (oct (a.entries.val[k]'hk).code) = some w →
            entryOf a (a.entries.val[k]'hk) = w) := by
  have hel : a.entries.val.length = 154 := by simp
  intro n
  induction n with
  | zero =>
    intro i hn hi
    refine ⟨false, ?_, fun _ k hk hik hka => by omega⟩
    rw [server.table.conflicts_loop]
    have : ¬ (i < a.count) := by show ¬ (i.val < a.count.val); omega
    simp only [this, ↓reduceIte]
  | succ n ih =>
    intro i hn hi
    have hlt : i.val < a.count.val := by omega
    have hilt : i < a.count := hlt
    rw [server.table.conflicts_loop]
    simp only [hilt, ↓reduceIte, DhcpEncode.array_idx a.entries i (by simp; omega), bind_ok]
    have hiw := haw a.entries.val[i.val]
      (getElem_mem_take _ _ _ hlt (by rw [hel]; omega))
    obtain ⟨r1, hr1, hr1v⟩ := entry_conflicts_spec a a.entries.val[i.val] b hiw hb hbw
    rw [hr1, bind_ok]
    cases r1 with
    | true => exact ⟨true, rfl, fun h => by cases h⟩
    | false =>
      obtain ⟨i2, hi2, hi2v⟩ := DhcpServerTableD.add_one i a.count hlt
      obtain ⟨r, hr, hrv⟩ := ih i2 (by omega) (by omega)
      refine ⟨r, by simp [hi2, hr], fun hrf k hk hik hka w hw => ?_⟩
      by_cases hki : k = i.val
      · subst hki
        exact hr1v rfl w hw
      · exact hrv hrf k hk (by omega) hka w hw

/-- `conflicts a b`: `false` only when every code both give has one value. -/
theorem conflicts_spec (a b : server.Params) (ha : a.count.val ≤ 154)
    (haw : ∀ x ∈ a.entries.val.take a.count.val, x.start.val + x.length.val ≤ 308)
    (hb : b.count.val ≤ 154)
    (hbw : ∀ x ∈ b.entries.val.take b.count.val, x.start.val + x.length.val ≤ 308) :
    ∃ r, server.table.conflicts a b = ok r ∧
      (r = false → ∀ c v w, paramsOf a c = some v → paramsOf b c = some w → v = w) := by
  obtain ⟨r, hr, hrv⟩ := conflicts_loop_spec a b ha haw hb hbw _ 0#usize rfl (by simp)
  refine ⟨r, hr, fun hrf c v w hv hw => ?_⟩
  unfold paramsOf at hv
  obtain ⟨x, hx, hxv⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hx)
  have hkc : k < a.count.val := by rw [List.length_take] at hk; omega
  have hkl : k < a.entries.val.length := by rw [List.length_take] at hk; omega
  have hxk : (a.entries.val.take a.count.val)[k] = a.entries.val[k] := by simp
  have hcode : oct x.code = c := by simpa using List.find?_some hx
  rw [← hkx, hxk] at hxv hcode
  rw [← hcode] at hw
  rw [← hxv]
  exact hrv hrf k hkl (by simp) hkc w hw

end DhcpServerAnswered
