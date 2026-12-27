import DhcpEngine.Lemmas.Server.TableD
import DhcpEngine.Effect.Server.Acknowledge.Answered
import DhcpEngine.Lemmas.Server.Choice
import DhcpEngine.Effect.Server.Table.OfferRow
import DhcpEngine.Effect.Server.Table.Conflicts

/-! # The offer a SELECTING DHCPREQUEST answers (RFC 2131 section 3.1 step 4)

`answered_spec`: `Server::answered` (`crates/engines/dhcp/src/server/acknowledge.rs`)
returns, for a SELECTING request, a held offer row of the requested address,
the client's key on the request's pool, and the request's 'xid'; for the
other forms, none. `conflicts_spec`: `table::conflicts a b` answers `false`
only when no code has two values in `a` and `b` (RFC 2131 section 3.1
step 4: the DHCPACK's parameters "SHOULD NOT conflict" with the
DHCPOFFER's), T1 and T2 of two leases apart. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerTableD

namespace DhcpServerAnswered

variable {M B O D Pl J : Type}

/-- Row `o` is the offer of address `a` to `key` on pool row `pool` for
'xid' `xid` (`table::is_offer`). -/
def offerB (pool : Usize) (key : server.Key) (a xid : U32) (o : server.Offer) : Bool :=
  decide (o.pool = pool) && decide (o.address = a) && decide (o.xid = xid) &&
    decide (keyOf o.key = keyOf key)

/-- `offer_row` finds, if any, a row of the first `len` holding the offer. -/
theorem offer_row_spec (rows : Slice server.Offer) (len : Usize) (pool : Usize)
    (key : server.Key) (a xid : U32) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∃ r, server.table.offer_row rows len pool key a xid = ok r ∧
      ∀ j, r = some j → ∃ h : j.val < rows.val.length, j.val < len.val ∧
        offerB pool key a xid (rows.val[j.val]'h) = true := by
  obtain ⟨r, hr, hf⟩ := DhcpServerEffect.offer_row_ok rows len pool key a xid hlen hrows hk
  refine ⟨r, hr, fun j hj => ?_⟩
  subst hj
  obtain ⟨hk', -, hit, -⟩ := hf.take_some hlen
  exact ⟨by omega, hk', hit⟩

/-- `answered`: for a SELECTING request, a held offer of the requested
address to the client on its pool, for the request's 'xid'; none for the
other forms. -/
theorem answered_spec (inst : server.Memory M B O D Pl J)
    (config : server.config.Config) (laws : Laws inst) (s : server.Server M B O D Pl J)
    (hI : Inv inst config s) (pool : Usize) (key : server.Key) (hk : key.length.val ≤ 255)
    (kind : server.receive.RequestKind) (xid : U32) :
    ∃ res, server.acknowledge.Server.answered inst s pool key kind xid = ok res ∧
      ∀ o, res = some o → o ∈ offersOf inst s ∧ o.pool = pool ∧ keyOf o.key = keyOf key ∧
        o.xid = xid ∧ ∃ q a, kind = .Selecting q a ∧ o.address = a := by
  cases kind with
  | Rebooting a =>
    exact ⟨none, DhcpServerAck.answered_other inst s pool key _ xid (fun _ _ h => by cases h),
      fun o ho => by cases ho⟩
  | Extending a =>
    exact ⟨none, DhcpServerAck.answered_other inst s pool key _ xid (fun _ _ h => by cases h),
      fun o ho => by cases ho⟩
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
    obtain ⟨r, hr, hrv⟩ := offer_row_spec so s.offers_len pool key a xid hlen hrows hk
    cases r with
    | none =>
      exact ⟨none, DhcpServerAck.answered_none inst s pool key q a xid so href hr,
        fun o ho => by cases ho⟩
    | some j =>
      obtain ⟨hj, hjl, hb⟩ := hrv j rfl
      obtain ⟨o1, ho1, ho1v⟩ := Library.ok_of_spec (Slice.index_usize_spec so j hj)
      refine ⟨some o1, by
        rw [DhcpServerAck.answered_some inst s pool key q a xid so j href hr hj, ← ho1v], fun o ho => ?_⟩
      cases ho
      have hb' : offerB pool key a xid o1 = true := by rw [ho1v]; exact hb
      simp only [offerB, Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨⟨⟨hp, ha⟩, hx⟩, hkey⟩ := hb'
      refine ⟨?_, hp, hkey, ⟨hx, q, a, ⟨rfl, ha⟩⟩⟩
      simp only [offersOf, hview]
      rw [ho1v]
      exact getElem_mem_take _ _ _ hjl hj

/-! ## Conflicting parameters -/

/-- Durations the spec reads as one are each at most the other. -/
theorem same_lease {a b : Duration} (h : durOf a = durOf b) :
    (DhcpEffect.durLe a b && DhcpEffect.durLe b a) = true := by
  cases a <;> cases b <;> simp_all [durOf, DhcpEffect.durLe]

/-- `conflicts a b`: `false` only when every code both give has one value,
but for T1 and T2 of two leases. -/
theorem conflicts_spec (a b : server.Params) (sameLease : Bool) (ha : a.count.val ≤ 154)
    (haw : ∀ x ∈ a.entries.val.take a.count.val, x.start.val + x.length.val ≤ 308)
    (hb : b.count.val ≤ 154)
    (hbw : ∀ x ∈ b.entries.val.take b.count.val, x.start.val + x.length.val ≤ 308) :
    ∃ r, server.table.conflicts a b sameLease = ok r ∧
      (r = false → ∀ c v w, (c = 58 ∨ c = 59 → sameLease = true) →
        paramsOf a c = some v → paramsOf b c = some w → v = w) := by
  refine ⟨_, DhcpServerEffect.conflicts_eq a b sameLease ha haw hb hbw,
    fun hrf c v w hsame hv hw => ?_⟩
  unfold paramsOf at hv hw
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hw
  have hxm := List.mem_of_find?_eq_some hx
  have hcx : oct x.code = c := by simpa using List.find?_some hx
  have hno := List.any_eq_false.1 hrf x hxm
  have hcongr : (b.entries.val.take b.count.val).find? (fun e => oct e.code == c) =
      DhcpServerEffect.storedOf b x.code := by
    unfold DhcpServerEffect.storedOf
    exact DhcpServerChoice.find?_congr _ _ _ (fun e _ => by
      rw [← hcx, DhcpServerPicks.oct_beq])
  rw [hcongr] at hy
  have ht : ¬ ((x.code = 58#u8 ∨ x.code = 59#u8) ∧ sameLease = false) := by
    rintro ⟨ht, hs⟩
    rw [hsame (ht.imp (fun h => by rw [← hcx, h]; rfl) (fun h => by rw [← hcx, h]; rfl))] at hs
    cases hs
  have hno' : DhcpServerEffect.storedOctets a x = DhcpServerEffect.storedOctets b y := by
    simpa [DhcpServerEffect.entryConflicts, ite_eq_right ht, hy] using hno
  simp only [DhcpServerEffect.storedOctets] at hno'
  rw [hno']

end DhcpServerAnswered
