import DnsEngine.Top.Loaded.Walk
import DnsEngine.Lemmas.Responder.Lookup.Chain.Visited
import DnsEngine.Lemmas.Responder.Lookup.Returns.CutOf
import DnsEngine.Effect.Responder.Resolve.AnsweredType
import DnsEngine.Effect.Responder.Resolve.BesideAnswers
import DnsEngine.Effect.Responder.Resolve.Followed

/-! # The lookup finds the addresses that were loaded

`follow` looks up the question's name: the closest zone, no cut above the name, no alias, and then the records of the name. For a name with
addresses that no NS record delegates it returns, and the reply gets the addresses that were loaded and nothing else (`follow_answers`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupExact

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {most : Nat} {zone : responder.store.Zone} {handle : Usize}
  {loads : List records.Record} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {st : Slice U8} {n : Dns.Name} {at_ : Usize}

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

/-- The zone holds an address of the name. -/
theorem Asking.address (asking : Asking MI most zone handle loads n at_ s rp) :
    ∃ x ∈ zoneRRs MI s 0, x.type.val = Dns.RRType.a ∧ Dns.Name.Equiv x.name n := by
  obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ asking.known
  rw [← asking.held.addresses asking.inet n] at mem
  obtain ⟨mem, isAddress⟩ := List.mem_filter.mp mem
  exact ⟨x, mem, of_decide_eq_true isAddress⟩

/-- The question is for no other TYPE than A. -/
theorem Asking.no_other (asking : Asking MI most zone handle loads n at_ s rp) {kind : U16} (other : kind.val ≠ Dns.RRType.a) :
    rp.qtype ≠ kind :=
  fun same => other (same ▸ asking.qtype)

/-- The reply has no record yet. -/
theorem Asking.no_answers (asking : Asking MI most zone handle loads n at_ s rp) : rp.answers = 0#usize := by
  obtain ⟨_, _, built⟩ := asking.empty
  exact UScalar.eq_of_val_eq built.answers_len.symm

/-- The name is in the zone that was loaded. -/
theorem Asking.closest (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) :
    ∃ b : Usize, responder.store.Server.best_zone MI s st at_ rp.qclass = ok (some b) ∧ b.val = 0 := by
  obtain ⟨_, good⟩ := asking.held.good
  obtain ⟨x, mem, -, isName⟩ := asking.address
  obtain ⟨rest, at_name⟩ := drop_of_at (asking.named _ view)
  exact DnsResponderLookupNegative.best_zone_eq MI hlaw good _ at_ n rest asking.valid at_name rp.qclass 0
    asking.held.here (fin16_inj (by rw [← clOf_eq MI s asking.held.here, asking.held.cls, asking.inet, asking.qclass]))
    (by
      rw [← orgOf_eq MI s asking.held.here, asking.held.origin]
      exact below_congr isName (eqv_refl _) (asking.held.in_zone mem).2)
    (fun q isRow other => absurd isRow (by rw [asking.held.one]; omega))

/-- No cut of the zone is above the name. -/
theorem Asking.no_cut (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {z : Usize} (first : z.val = 0) :
    responder.store.Server.cut_of MI s z st at_ = ok none := by
  obtain ⟨_, good⟩ := asking.held.good
  obtain ⟨rest, at_name⟩ := drop_of_at (asking.named _ view)
  have within := asking.held.here
  have inUse : z.val < s.zones_len.val := by rw [first, ← zoneRows_length MI (good.toW MI none)]; exact within
  obtain ⟨cut, isCut⟩ := DnsResponderLookupReturns.cut_of_returns hlaw (good.toW MI none) inUse asking.valid at_name
  refine isCut.trans (congrArg ok (Option.eq_none_iff_forall_ne_some.mpr fun c found => ?_))
  obtain ⟨⟨_, y, cand⟩, _⟩ := cut_of_spec MI hlaw (good.toW MI none) _ inUse _ at_ n rest asking.valid at_name _ (by rw [first]; exact within)
    (DnsResponderLookupNegative.origin_at MI (good.toW MI none) _ _) _ isCut c found
  have mem : y ∈ zoneRRs MI s 0 := (DnsResponderStore.mem_zoneRRs MI s 0 y).mpr ⟨_, _, by rw [cand.zone_eq, first], cand.rr⟩
  have isNs : y.type.val = Dns.RRType.ns := by rw [(rrOf_fields cand.rr).1, fin16_val, cand.kind_ns, NS_val]; rfl
  have notOrigin := cand.ne_origin
  simp only [first] at notOrigin
  rw [← orgOf_eq MI s within, asking.held.origin] at notOrigin
  rcases asking.held.servers y mem isNs with atOrigin | ⟨record, isLoaded, nameServer, owner⟩
  · exact notOrigin (atOrigin ▸ eqv_refl _)
  · exact asking.undelegated ⟨record, isLoaded, nameServer, owner ▸ notOrigin, owner ▸ cand.above_name⟩

/-- The name is no alias. -/
theorem Asking.no_alias (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {z : Usize} (first : z.val = 0) :
    responder.store.Server.first_at MI s z st at_ (some responder.store.CNAME) = ok none := by
  obtain ⟨_, good⟩ := asking.held.good
  obtain ⟨rest, at_name⟩ := drop_of_at (asking.named _ view)
  obtain ⟨found, isFound, -⟩ := first_at_spec MI hlaw (good.toW MI none) z st at_ (some responder.store.CNAME) n rest asking.valid at_name
  refine isFound.trans (congrArg ok (Option.eq_none_iff_forall_ne_some.mpr fun c isAlias => ?_))
  obtain ⟨inRows, y, atName⟩ := first_at_some MI hlaw good z st at_ _ n rest asking.valid at_name c (isAlias ▸ isFound)
  obtain ⟨x, mem, isA, isName⟩ := asking.address
  have aliasMem : y ∈ zoneRRs MI s 0 := (DnsResponderStore.mem_zoneRRs MI s 0 y).mpr ⟨_, inRows, by rw [atName.zone_eq, first], atName.rr_eq⟩
  have isAlias : y.type.val = Dns.RRType.cname := by rw [(rrOf_fields atName.rr_eq).1, fin16_val, atName.kind_eq _ rfl, CNAME_val]; rfl
  have alone := (good.zones _ (zoneOf_mem MI s 0 asking.held.here)).cname_exclusive y aliasMem isAlias x mem
    (eqv_trans isName (eqv_symm atName.name_equiv)) ((asking.held.in_zone mem).1.trans (asking.held.in_zone aliasMem).1.symm)
  rw [isA] at alone
  simp [Dns.RRType.a, Dns.RRType.cname] at alone

/-- `node` finds no alias at the name and puts its addresses in the answer. -/
theorem node_answers (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {z : Usize} (first : z.val = 0) (len : Usize) :
    ∃ s' rp', responder.resolve.Server.node MI s rp z at_ len = ok (.Ok .Done, s', rp') ∧ Answered MI (addressesAt n loads) rp s' rp' := by
  have notCname := asking.no_other (kind := responder.store.CNAME) (by rw [CNAME_val]; decide)
  have notAny := asking.no_other (kind := responder.resolve.ANY) (by rw [DnsResponderLookupNegative.ANY_val]; decide)
  have all : addressesFrom MI s n 0 = addressesAt n loads := asking.held.addresses asking.inet n
  obtain ⟨_, _, walk, answered⟩ := walk_answers hlaw (z := z) asking.valid asking.inet first asking.qtype _ (added := 0#i32) (i := 0#usize)
    (answer := []) rfl {
      held := asking.held, named := asking.named, built := asking.empty, addresses := by simp, counted := rfl
      staged := asking.staged, room := by simpa [all] using asking.room } (by simpa [all] using asking.known)
  have beside : responder.resolve.Server.beside_answers MI s z at_ rp.qtype = ok false :=
    (DnsEffect.Responder.Resolve.beside_answers_effect ..).mpr (.notBeside (by
      rw [DnsEffect.Responder.Store.beside_cname_eq, UScalar.eq_of_val_eq (j := 1#u16) asking.qtype]
      simp [DnsEffect.Responder.Store.besideCnameB, DnsEffect.Responder.Store.NXT_eq]))
  refine ⟨_, _, (DnsEffect.Responder.Resolve.node_effect ..).mpr (.noCname beside (by simp [DnsEffect.Responder.Resolve.cnameWanted, notCname, notAny]) view (asking.no_alias hlaw view first)
    ((DnsEffect.Responder.Resolve.answered_type_effect ..).mpr (.keep (.inl notAny))) ?_), by simpa [all] using answered⟩
  simpa only [asking.no_answers, decide_true] using walk

/-- `one_name` answers a name that has addresses. -/
theorem one_name_answers (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n at_ s rp) (len : Usize)
    (ask : responder.Ask) : ∃ s' rp', responder.resolve.Server.one_name MI s rp at_ len true ask = ok (.Ok .Done, s', rp') ∧
      Answered MI (addressesAt n loads) { rp with aa := true } s' rp' := by
  obtain ⟨_, good⟩ := asking.held.good
  obtain ⟨st, view⟩ := ref_ok hlaw.stage s.arenas.stage
  obtain ⟨z, isBest, first⟩ := asking.closest hlaw view
  have followed : responder.resolve.Server.followed MI s rp at_ = ok false :=
    (DnsEffect.Responder.Resolve.followed_effect ..).mpr (.mk view (.done (by rw [asking.no_answers])))
  have ds : responder.resolve.Server.ds_zone MI s z rp.qtype at_ = ok z :=
    (DnsEffect.Responder.Resolve.ds_zone_effect ..).mpr (.notDs (asking.no_other (by rw [DS_val]; decide)))
  have here : responder.store.Server.exists_at MI s z st at_ = ok true := by
    obtain ⟨rest, at_name⟩ := drop_of_at (asking.named _ view)
    obtain ⟨found, isFound, -⟩ := first_at_spec MI hlaw (good.toW MI none) z st at_ none n rest asking.valid at_name
    have answer := DnsEffect.Responder.Store.exists_at_eq MI s z st at_ isFound
    refine answer.trans (congrArg ok (Bool.eq_true_of_not_eq_false fun absent => ?_))
    obtain ⟨x, mem, -, isName⟩ := asking.address
    obtain ⟨j, inRows, ofZone, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s 0 x).mp mem
    exact DnsResponderLookupChain.exists_at_false MI hlaw good z st at_ n rest asking.valid at_name (absent ▸ answer) j inRows x rr
      (UScalar.eq_of_val_eq (ofZone.trans first.symm)) isName
  obtain ⟨_, _, node, answered⟩ := node_answers hlaw (rp := { rp with aa := true })
    { asking with empty := asking.empty.withHead rfl rfl rfl rfl rfl rfl } view first len
  exact ⟨_, _, (DnsEffect.Responder.Resolve.one_name_effect ..).mpr
    (.node (.mk (.mk followed rfl view isBest) ds (asking.no_cut hlaw view first)) here node), answered⟩

/-- `follow` ends with the first name. -/
theorem follow_answers (hlaw : DnsResponderArena.MemoryLawful MI) (asking : Asking MI most zone handle loads n 0#usize s rp)
    (ask : responder.Ask) : ∃ s' rp', responder.resolve.Server.follow MI s rp ask = ok (.Ok .Done, s', rp') ∧
      Answered MI (addressesAt n loads) { rp with aa := true } s' rp' := by
  obtain ⟨_, good⟩ := asking.held.good
  obtain ⟨sections, _, ready⟩ := good.sizes.arenas
  have few := ready.sections_le
  have most := ready.stage_max
  obtain ⟨turns, isTurns⟩ := DnsNameWire.usize_at (sections.length + 1) (by omega)
  obtain ⟨_, _, one, answered⟩ := one_name_answers hlaw asking rp.qname_len ask
  exact ⟨_, _, (DnsEffect.Responder.Resolve.follow_effect ..).mpr
    (.mk ready.sections_ref isTurns (.done (by rw [isTurns]; exact Nat.succ_pos _) one)), answered⟩

end DnsLoaded
