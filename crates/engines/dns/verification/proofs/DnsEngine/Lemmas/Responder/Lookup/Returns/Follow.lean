import DnsEngine.Lemmas.Responder.Lookup.Returns.Absent
import DnsEngine.Lemmas.Responder.Lookup.Returns.CutOf
import DnsEngine.Lemmas.Responder.Lookup.Returns.Dname
import DnsEngine.Lemmas.Responder.Lookup.Returns.Node
import DnsEngine.Lemmas.Responder.Lookup.Returns.Referral

/-! # The lookup returns

`follow` answers one name after another, at most one more than the sections have rows. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsEffect.Responder.Resolve (OneName.Look OneName.Zoned loopB aaOf Follow.Walk one_name_effect follow_effect)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

private theorem look_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} (good : StoreGood MI config s)
    (rp : responder.write.Reply) (at_ : Usize) {st : Slice U8} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {first followed : Bool} (isFollowed : responder.resolve.Server.followed MI s rp at_ = ok followed)
    (noLoop : loopB first followed = false) : ∃ best, OneName.Look MI s rp at_ first st best := by
  obtain ⟨_, _, ready⟩ := good.sizes.arenas
  have most := ready.stage_max
  have same := ready.stage_ref
  rw [view, ok.injEq] at same; subst same
  obtain ⟨best, isBest⟩ := best_zone_returns hlaw good rp.qclass (x := st) (by omega) at_
  exact ⟨best, .mk isFollowed noLoop view isBest⟩

theorem one_name_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held .Answer s rp) {at_ length : Usize} (named : NameIn MI s rp at_ length) (first : Bool) (ask : responder.Ask) :
    ∃ r s' rp', responder.resolve.Server.one_name MI s rp at_ length first ask = ok (r, s', rp') := by
  have inv' := inv.head rp.rcode (aaOf first rp) rp.blocked
  have named' := named.head rp.rcode (aaOf first rp) rp.blocked
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨followed, isFollowed⟩ := followed_returns rows.built at_
  cases loop : loopB first followed with
  | true => exact ⟨_, _, _, (one_name_effect ..).mpr (.loop isFollowed loop)⟩
  | false =>
  obtain ⟨n, isNamed⟩ := id named
  obtain ⟨st, view⟩ := ref_ok hlaw.stage s.arenas.stage
  have here : NameHere st at_ n := .staged isNamed.1 (isNamed.2.2 st view)
  obtain ⟨best, look⟩ := look_returns hlaw inv.good rp at_ view isFollowed loop
  cases best with
  | none =>
    cases first with
    | true =>
      obtain ⟨_, _, outside⟩ := outside_returns hlaw inv.good rp view here
      exact ⟨_, _, _, (one_name_effect ..).mpr (.outsideFirst look rfl outside)⟩
    | false => exact ⟨_, _, _, (one_name_effect ..).mpr (.outsideLater look rfl)⟩
  | some best =>
  have bestInUse : best.val < s.zones_len.val := match look with
    | .mk _ _ _ isBest => best_zone_lt MI hlaw inv.good _ _ _ _ isBest
  obtain ⟨z, ds⟩ := ds_zone_returns hlaw inv.good rp.qtype bestInUse view here
  have inUse := ds_zone_lt MI best bestInUse rp.qtype at_ z ds
  obtain ⟨cut, cutOf⟩ := cut_of_returns hlaw (inv.good.toW MI none) inUse here.valid here.starts.choose_spec
  have zoned : OneName.Zoned MI s rp at_ first st z cut := .mk look ds cutOf
  cases cut with
  | some cut =>
    have cutInUse := DnsResponderLookupTail.cut_lt MI cutOf
    obtain ⟨atCut, isAtCut⟩ := at_cut_returns hlaw inv.good cutInUse at_
    cases isDs : (rp.qtype = responder.store.DS) && atCut with
    | true =>
      obtain ⟨_, _, _, node⟩ := node_returns hlaw inv' inUse named'
      exact ⟨_, _, _, (one_name_effect ..).mpr (.dsAtCut zoned isAtCut isDs node)⟩
    | false =>
      obtain ⟨_, _, _, referral⟩ := referral_returns hlaw inv (by simp [rank]) z cutInUse
      exact ⟨_, _, _, (one_name_effect ..).mpr (.referral zoned isAtCut isDs referral)⟩
  | none =>
  obtain ⟨data, isData⟩ := exists_at_returns hlaw inv.good z here
  cases data with
  | true =>
    obtain ⟨_, _, _, node⟩ := node_returns hlaw inv' inUse named'
    exact ⟨_, _, _, (one_name_effect ..).mpr (.node zoned isData node)⟩
  | false =>
  obtain ⟨found, exists_⟩ := name_exists_returns hlaw inv.good z here
  cases found with
  | true =>
    obtain ⟨_, _, _, negative⟩ := negative_returns hlaw inv' (by simp [rank]) inUse responder.write.NOERROR
    exact ⟨_, _, _, (one_name_effect ..).mpr (.nodata zoned isData exists_ negative)⟩
  | false =>
  obtain ⟨d, isAbove⟩ := dname_above_returns hlaw inv.good z here
  cases d with
  | none =>
    obtain ⟨_, _, _, absent⟩ := absent_returns hlaw inv' inUse named' ask
    exact ⟨_, _, _, (one_name_effect ..).mpr (.absent zoned isData exists_ isAbove absent)⟩
  | some d =>
    obtain ⟨_, _, above⟩ := dname_above_some MI hlaw inv.good z st at_ n _ here.valid here.starts.choose_spec d isAbove
    obtain ⟨_, _, _, dname⟩ := dname_returns hlaw inv' isNamed above
    exact ⟨_, _, _, (one_name_effect ..).mpr (.dname zoned isData exists_ isAbove dname)⟩

/-- `follow` returns for a reply whose question's name is staged first. -/
theorem follow_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (inv : Inv MI config held .Answer s rp) (named : NameIn MI s rp 0#usize rp.qname_len) (ask : responder.Ask) :
    ∃ r s' rp', responder.resolve.Server.follow MI s rp ask = ok (r, s', rp') := by
  obtain ⟨sections, _, ready⟩ := inv.good.sizes.arenas
  have few := ready.sections_le
  obtain ⟨turns, isTurns⟩ := DnsNameWire.usize_at (sections.length + 1) (by scalar_tac)
  have ⟨_, _, _, walk⟩ := DnsEffect.Lib.climb (n := turns.val)
    (motive := fun turn => ∀ {s1 rp1 at_ length first}, Inv MI config held .Answer s1 rp1 → NameIn MI s1 rp1 at_ length →
      ∃ r s' rp', Follow.Walk MI ask turns s1 rp1 at_ length first turn r s' rp') (by scalar_tac)
    (fun _ past _ _ _ _ _ _ _ => ⟨_, _, _, .out past⟩)
    (fun _ _ lt succ rest _ _ at_ length first inv named => by
      obtain ⟨r, _, _, one⟩ := one_name_returns hlaw inv named first ask
      match r with
      | .Err () => exact ⟨_, _, _, .full lt one⟩
      | .Ok .Done => exact ⟨_, _, _, .done lt one⟩
      | .Ok (.Missing _ _) => exact ⟨_, _, _, .missing lt one⟩
      | .Ok (.Next _ _) =>
        obtain ⟨inv', named'⟩ := (one_name_inv MI hlaw inv at_ length named first ask one).next _ _ rfl
        obtain ⟨_, _, _, walk⟩ := rest inv' named'
        exact ⟨_, _, _, .next lt one succ walk⟩) 0#usize (first := true) inv named
  exact ⟨_, _, _, (follow_effect ..).mpr (.mk ready.sections_ref isTurns walk)⟩

/-- `follow` returns from the reply that echoes the question. -/
theorem follows (hlaw : DnsResponderArena.MemoryLawful MI) : DnsResponderLookup.FollowReturns MI (DnsResponderStore.StoreGood MI) := by
  intro _ _ ask _ _ _ _ opt asked any good valid written length sameLength atFront
  obtain ⟨good, empty, named⟩ := DnsResponderLookupDone.lookup_start MI good valid written length sameLength atFront opt asked any
  exact follow_returns hlaw (DnsResponderLookupNegative.AInv.start good empty).toInv named ask

end DnsResponderLookupReturns
