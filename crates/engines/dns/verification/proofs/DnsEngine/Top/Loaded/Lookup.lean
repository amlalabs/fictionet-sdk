import DnsEngine.Top.Loaded.Walk
import DnsEngine.Lemmas.Responder.Lookup.Chain.Visited
import DnsEngine.Effect.Responder.Resolve.AnsweredType

/-! # The lookup finds the addresses that were loaded

`follow` looks up the question's name: the closest zone, no cut above the name, no alias, and then the records of the name. For a name with
addresses that no NS record delegates, the reply gets the addresses that were loaded and nothing else (`follow_answers`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupExact

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {most : Nat} {zone : responder.store.Zone} {handle : Usize}
  {loads : List records.Record} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {n : Dns.Name} {at_ : Usize}

/-- The lookup starts: the reply has no record yet, and asks for the addresses of the staged name `n`, which has some. -/
structure Asking (MI : responder.Memory M Z R B O S X) (most : Nat) (zone : responder.store.Zone) (handle : Usize)
    (loads : List records.Record) (n : Dns.Name) (at_ : Usize) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) :
    Prop where
  held : Holds MI most zone handle loads s
  inet : zone.class = 1#u16
  valid : n.Valid
  named : StagedName MI s rp at_ n
  qtype : rp.qtype.val = Dns.RRType.a
  qclass : rp.qclass = 1#u16
  empty : Built MI s rp (onlyAnswer [])
  staged : rp.staged.val ≤ 255
  known : addressesAt n loads ≠ []
  room : (addressesAt n loads).length ≤ most
  undelegated : ¬ Delegated zone loads n

/-- What the lookup leaves: the addresses in the answer, and the head of the reply as in `head`. -/
structure Answered (MI : responder.Memory M Z R B O S X) (loads : List records.Record) (n : Dns.Name) (head : responder.write.Reply)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full) (s' : responder.Server M Z R B O S X)
    (rp' : responder.write.Reply) : Prop where
  done : res = .Ok .Done
  built : Built MI s' rp' (onlyAnswer (addressesAt n loads))
  head : SameHead head rp'

/-- The zone holds an address of the name. -/
theorem Asking.address (asking : Asking MI most zone handle loads n at_ s rp) :
    ∃ x ∈ zoneRRs MI s 0, x.type.val = Dns.RRType.a ∧ Dns.Name.Equiv x.name n := by
  obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ asking.known
  rw [← asking.held.addresses asking.inet n] at mem
  obtain ⟨mem, isAddress⟩ := List.mem_filter.mp mem
  exact ⟨x, mem, of_decide_eq_true isAddress⟩

/-- The name is in the zone that was loaded. -/
theorem Asking.closest (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp) {st best}
    (look : DnsEffect.Responder.Resolve.OneName.Look MI s rp at_ true st best) : ∃ b : Usize, best = some b ∧ b.val = 0 := by
  obtain ⟨_, good⟩ := asking.held.good
  obtain ⟨x, mem, -, isName⟩ := asking.address
  cases look with
  | mk _ _ view best' =>
    obtain ⟨rest, at_name⟩ := drop_of_at (asking.named _ view)
    obtain ⟨b, isBest, first⟩ := DnsResponderLookupNegative.best_zone_eq MI hlaw good _ at_ n rest asking.valid at_name rp.qclass 0
      asking.held.here (fin16_inj (by rw [← clOf_eq MI s asking.held.here, asking.held.cls, asking.inet, asking.qclass]))
      (by
        rw [← orgOf_eq MI s asking.held.here, asking.held.origin]
        exact below_congr isName (eqv_refl _) (asking.held.in_zone mem).2)
      (fun q isRow other => absurd isRow (by rw [asking.held.one]; omega))
    exact ⟨b, by simpa using best'.symm.trans isBest, first⟩

/-- No cut of the zone is above the name. -/
theorem Asking.no_cut (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp) {st zone' cut}
    (look : DnsEffect.Responder.Resolve.OneName.Zoned MI s rp at_ true st zone' cut) : zone'.val = 0 ∧ cut = none := by
  obtain ⟨_, good⟩ := asking.held.good
  cases look with
  | mk look ds cut' =>
    obtain ⟨_, ⟨⟩, first⟩ := asking.closest hlaw look
    obtain rfl := (DnsResponderLookupChain.ds_zone_cases MI s _ _ _ _ ds).resolve_right fun ⟨isDs, _⟩ => by
      have := asking.qtype; rw [isDs, DS_val] at this; cases this
    refine ⟨first, Option.eq_none_iff_forall_ne_some.mpr fun c isCut => ?_⟩
    obtain ⟨_, _, view, _⟩ := look
    obtain ⟨rest, at_name⟩ := drop_of_at (asking.named _ view)
    have within := asking.held.here
    obtain ⟨⟨_, y, cand⟩, _⟩ := cut_of_spec MI hlaw (good.toW MI none) _
      (by rw [first, ← zoneRows_length MI (good.toW MI none)]; exact within) _ at_ n rest asking.valid at_name _ (by rw [first]; exact within)
      (DnsResponderLookupNegative.origin_at MI good _ _) _ cut' c isCut
    have mem : y ∈ zoneRRs MI s 0 := (DnsResponderStore.mem_zoneRRs MI s 0 y).mpr ⟨_, _, by rw [cand.zone_eq, first], cand.rr⟩
    have isNs : y.type.val = Dns.RRType.ns := by rw [(rrOf_fields cand.rr).1, fin16_val, cand.kind_ns, NS_val]; rfl
    have notOrigin := cand.ne_origin
    simp only [first] at notOrigin
    rw [← orgOf_eq MI s within, asking.held.origin] at notOrigin
    rcases asking.held.servers y mem isNs with atOrigin | ⟨record, isLoaded, nameServer, owner⟩
    · exact notOrigin (atOrigin ▸ eqv_refl _)
    · exact asking.undelegated ⟨record, isLoaded, nameServer, owner ▸ notOrigin, owner ▸ cand.above_name⟩

/-- `node` finds no alias at the name and puts its addresses in the answer. -/
theorem node_answers (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp) {z len res}
    (first : z.val = 0) (run : responder.resolve.Server.node MI s rp z at_ len = ok (res, s', rp')) :
    Answered MI loads n rp res s' rp' := by
  obtain ⟨_, good⟩ := id asking.held.good
  have not_alias : ∀ {st c}, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      responder.store.Server.first_at MI s z st at_ (some responder.store.CNAME) = ok (some c) → False := by
    intro st c view found
    obtain ⟨rest, at_name⟩ := drop_of_at (asking.named _ view)
    obtain ⟨inRows, y, atName⟩ := first_at_some MI hlaw good z st at_ _ n rest asking.valid at_name c found
    obtain ⟨x, mem, isA, isName⟩ := asking.address
    have aliasMem : y ∈ zoneRRs MI s 0 := (DnsResponderStore.mem_zoneRRs MI s 0 y).mpr ⟨_, inRows, by rw [atName.zone_eq, first], atName.rr_eq⟩
    have isAlias : y.type.val = Dns.RRType.cname := by rw [(rrOf_fields atName.rr_eq).1, fin16_val, atName.kind_eq _ rfl, CNAME_val]; rfl
    have alone := (good.zones _ (zoneOf_mem MI s 0 asking.held.here)).cname_exclusive y aliasMem isAlias x mem
      (eqv_trans isName (eqv_symm atName.name_equiv)) ((asking.held.in_zone mem).1.trans (asking.held.in_zone aliasMem).1.symm)
    rw [isA] at alone
    simp [Dns.RRType.a, Dns.RRType.cname] at alone
  have walked : ∀ {w}, responder.resolve.Server.answered_type MI s rp z at_ = ok w →
      DnsEffect.Responder.Resolve.Node.Walk MI z at_ w (rp.answers = 0#usize) s rp 0#i32 0#usize res s' rp' →
      Answered MI loads n rp res s' rp' := by
    intro w answered walk
    have all : addressesFrom MI s n 0 = addressesAt n loads := asking.held.addresses asking.inet n
    have notAny : rp.qtype ≠ responder.resolve.ANY := fun any => by
      have := asking.qtype; rw [any, DnsResponderLookupNegative.ANY_val] at this; cases this
    have fresh : rp.answers = 0#usize := by
      obtain ⟨_, _, built⟩ := asking.empty
      exact UScalar.eq_of_val_eq built.answers_len.symm
    have isType : w = rp.qtype := by
      cases (DnsEffect.Responder.Resolve.answered_type_effect MI s rp z at_ w).mp answered with
      | keep => rfl
      | empty isAny | first isAny => exact absurd isAny notAny
    simp only [fresh, decide_true] at walk
    obtain ⟨done, built, head⟩ := walk_answers hlaw asking.valid asking.inet first (isType ▸ asking.qtype) walk [] {
      held := asking.held, named := asking.named, built := asking.empty, addresses := by simp, counted := rfl
      staged := asking.staged, room := by simpa [all] using asking.room } (by simpa [all] using asking.known)
    exact ⟨done, by simpa [all] using built, head⟩
  cases (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len res s' rp').mp run with
  | cname _ _ view found | cnameFull _ _ view found => exact (not_alias view found).elim
  | noCname _ _ _ _ answered walk | data _ _ answered walk => exact walked answered walk

/-- `one_name` answers a name that has addresses. -/
theorem one_name_answers (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp) {len ask res}
    (run : responder.resolve.Server.one_name MI s rp at_ len true ask = ok (res, s', rp')) :
    Answered MI loads n { rp with aa := true } res s' rp' := by
  obtain ⟨_, good⟩ := asking.held.good
  have exists_ : ∀ {st z}, DnsEffect.Responder.Resolve.OneName.Zoned MI s rp at_ true st z none →
      responder.store.Server.exists_at MI s z st at_ = ok false → False := by
    intro st z zoned absent
    obtain ⟨first, -⟩ := asking.no_cut hlaw zoned
    obtain ⟨⟨_, _, view, _⟩, _, _⟩ := zoned
    obtain ⟨rest, at_name⟩ := drop_of_at (asking.named _ view)
    obtain ⟨x, mem, -, isName⟩ := asking.address
    obtain ⟨j, inRows, ofZone, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s 0 x).mp mem
    exact DnsResponderLookupChain.exists_at_false MI hlaw good z st at_ n rest asking.valid at_name absent j inRows x rr
      (UScalar.eq_of_val_eq (ofZone.trans first.symm)) isName
  cases (DnsEffect.Responder.Resolve.one_name_effect MI s rp at_ len true ask res s' rp').mp run with
  | loop _ isLoop => cases isLoop
  | outsideFirst look => obtain ⟨_, none_, _⟩ := asking.closest hlaw look; cases none_
  | outsideLater _ notFirst => cases notFirst
  | node zoned _ node =>
    exact node_answers hlaw (rp := { rp with aa := true }) { asking with empty := asking.empty.withHead rfl rfl rfl rfl rfl rfl } (asking.no_cut hlaw zoned).1 node
  | nodata zoned absent | absent zoned absent | dname zoned absent => exact (exists_ zoned absent).elim
  | dsAtCut zoned | referral zoned => cases (asking.no_cut hlaw zoned).2

/-- `follow` ends with the first name. -/
theorem follow_answers (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n 0#usize s rp) {ask res}
    (run : responder.resolve.Server.follow MI s rp ask = ok (res, s', rp')) :
    Answered MI loads n { rp with aa := true } res s' rp' := by
  cases (DnsEffect.Responder.Resolve.follow_effect MI s rp ask res s' rp').mp run with
  | mk _ turns walk =>
    cases walk with
    | next _ one | missing _ one | full _ one => cases (one_name_answers hlaw asking one).done
    | done _ one => exact one_name_answers hlaw asking one
    | out past => simp only [UScalar.ofNatCore_val_eq] at past; omega

end DnsLoaded
