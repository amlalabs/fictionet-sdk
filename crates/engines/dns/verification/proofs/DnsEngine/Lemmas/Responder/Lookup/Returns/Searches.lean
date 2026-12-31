import DnsEngine.Effect.Lib.Climb
import DnsEngine.Effect.Responder.Resolve.AnsweredType
import DnsEngine.Effect.Responder.Resolve.AtCut
import DnsEngine.Effect.Responder.Store.ExistsAt
import DnsEngine.Lemmas.Responder.Lookup.Returns.CutOf
import DnsEngine.Lemmas.Responder.Lookup.Returns.Names
import DnsEngine.Lemmas.Responder.Lookup.Tail.Base

/-! # The searches in the store return

Each search goes over the zones, the records or the blocked names once, and compares valid names. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsEffect.Responder.Store (Fold BestZone.Step BestZone.better BestZone.Acc)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {s : responder.Server M Z R B O S X}
  {x : Slice U8} {a : Usize} {n : Dns.Name}

theorem first_at_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (z : Usize) (kind : Option U16)
    (here : NameHere x a n) : ∃ found, responder.store.Server.first_at MI s z x a kind = ok found :=
  (first_at_spec MI hlaw (good.toW MI none) z x a kind n _ here.valid here.starts.choose_spec).imp fun _ => And.left

theorem exists_at_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (z : Usize) (here : NameHere x a n) :
    ∃ found, responder.store.Server.exists_at MI s z x a = ok found :=
  have ⟨_, first⟩ := first_at_returns hlaw good z none here
  ⟨_, (DnsEffect.Responder.Store.exists_at_effect ..).mpr ⟨_, first, rfl⟩⟩

theorem name_exists_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (z : Usize) (here : NameHere x a n) :
    ∃ found, responder.store.Server.name_exists MI s z x a = ok found :=
  (DnsResponderLookupExact.name_exists_spec MI hlaw (good.toW MI none) z x a n _ here.valid here.starts.choose_spec).imp fun _ => And.left

theorem dname_above_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (z : Usize) (here : NameHere x a n) :
    ∃ found, responder.store.Server.dname_above MI s z x a = ok found :=
  (dname_above_spec MI hlaw (good.toW MI none) z x a n _ here.valid here.starts.choose_spec).imp fun _ => And.left

theorem is_blocked_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (here : NameHere x a n) :
    ∃ blocked, responder.store.Server.is_blocked MI s x a = ok blocked :=
  (is_blocked_spec MI hlaw (good.toW MI none) x a n _ here.valid here.starts.choose_spec).imp fun _ => And.left

/-- The origin of a zone in use is in the store's octets. -/
theorem origin_here (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {z : Usize} (inUse : z.val < s.zones_len.val) :
    ∃ zone oc origin, responder.store.Server.zone MI s z = ok zone ∧ responder.store.Server.octets MI s = ok oc ∧
      NameHere oc zone.origin origin := by
  obtain ⟨inZones, zone⟩ := zone_view MI hlaw (good.toW MI none) z inUse
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  obtain ⟨origin, at_⟩ := (good.zoneRowsOk z.val inZones).origin
  exact ⟨_, oc, origin, zone, octets, .stored same at_⟩

theorem best_zone_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (cls : U16) (room : x.length + 256 ≤ Usize.max) (a : Usize) :
    ∃ best, responder.store.Server.best_zone MI s x a cls = ok best := by
  obtain ⟨best, walk⟩ := Fold.returns (step := BestZone.Step MI s x a cls) (out := BestZone.Acc.best)
    (n := s.zones_len.val) (by scalar_tac) (fun i acc lt => by
      obtain ⟨zone, oc, origin, read, octets, there⟩ := origin_here hlaw good lt
      by_cases same : zone.class = cls
      swap
      · exact ⟨_, .otherClass read same⟩
      obtain ⟨labels, isLabels, -⟩ := labels_returns there
      obtain ⟨below, isBelow⟩ := DnsEngineNames.below_returns room a isLabels
      cases below with
      | false => exact ⟨_, .notBelow read same octets isBelow⟩
      | true =>
      cases better : BestZone.better acc labels with
      | false => exact ⟨_, .worse read same octets isBelow isLabels better⟩
      | true => exact ⟨_, .better read same octets isBelow isLabels better⟩) s.zones_len.val 0#usize ⟨none, 0#usize⟩ (by simp)
  exact ⟨best, (DnsEffect.Responder.Store.best_zone_effect ..).mpr walk⟩

/-- `at_cut` returns for a record in use. -/
theorem at_cut_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {cut : Usize} (inUse : cut.val < s.records_len.val)
    (a : Usize) : ∃ same, responder.resolve.Server.at_cut MI s cut a = ok same := by
  obtain ⟨_, view⟩ := ref_ok hlaw.stage s.arenas.stage
  obtain ⟨_, _, read, _⟩ := row_view MI hlaw (good.toW MI none) cut inUse
  obtain ⟨_, octets, -⟩ := octets_ok MI hlaw s
  rw [DnsEffect.Responder.Resolve.at_cut_eq MI s cut a view, DnsEffect.Responder.Store.owned_by_eq MI s cut _ a read octets]
  exact DnsEngineNames.same_name_returns ..

/-- `ds_zone` returns for a zone in use. It looks at each zone once. -/
theorem ds_zone_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {best : Usize} (qtype : U16)
    (inUse : best.val < s.zones_len.val) (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x)
    (here : NameHere x a n) : ∃ z, responder.resolve.Server.ds_zone MI s best qtype a = ok z := by
  by_cases ds : qtype = responder.store.DS
  swap
  · exact ⟨_, (DnsEffect.Responder.Resolve.ds_zone_effect ..).mpr (.notDs ds)⟩
  obtain ⟨child, oc, _, zone, octets, -⟩ := origin_here hlaw good inUse
  obtain ⟨same, origin⟩ := DnsEngineNames.same_name_returns oc x child.origin a
  cases same with
  | false => exact ⟨_, (DnsEffect.Responder.Resolve.ds_zone_effect ..).mpr (.notOrigin ds view zone octets origin)⟩
  | true =>
  have walk := DnsEffect.Lib.climb (n := s.zones_len.val)
    (motive := fun outer => ∃ z, DnsEffect.Responder.Resolve.DsZone.Walk MI s best a x child.class outer z) (by scalar_tac)
    (fun _ past => ⟨_, .done past⟩) (fun outer next lt succ ⟨z, rest⟩ => by
      by_cases self : outer = best
      · exact ⟨z, .self lt self succ rest⟩
      suffices ∃ delegates, DnsEffect.Responder.Resolve.DsZone.Delegates MI s a x child.class outer delegates by
        obtain ⟨delegates, del⟩ := this
        cases delegates with
        | false => exact ⟨z, .other lt self del succ rest⟩
        | true => exact ⟨_, .found lt self del⟩
      obtain ⟨row, _, _, zone, -, -⟩ := origin_here hlaw good lt
      by_cases same : row.class = child.class
      swap
      · exact ⟨_, .otherClass zone same⟩
      obtain ⟨cut, cutOf⟩ := cut_of_returns hlaw (good.toW MI none) lt here.valid here.starts.choose_spec
      cases cut with
      | none => exact ⟨_, .noCut zone same cutOf⟩
      | some cut =>
        exact (at_cut_returns hlaw good (DnsResponderLookupTail.cut_lt MI cutOf) a).imp fun _ => .cut zone same cutOf) 0#usize
  exact walk.imp fun _ walk => (DnsEffect.Responder.Resolve.ds_zone_effect ..).mpr (.walked ds view zone octets origin walk)

theorem answered_type_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (rp : responder.write.Reply)
    (z : Usize) (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x) (here : NameHere x a n) :
    ∃ chosen, responder.resolve.Server.answered_type MI s rp z a = ok chosen := by
  by_cases any : rp.qtype = responder.resolve.ANY
  swap
  · exact ⟨_, (DnsEffect.Responder.Resolve.answered_type_effect ..).mpr (.keep (.inl any))⟩
  cases first : rp.any with
  | All => exact ⟨_, (DnsEffect.Responder.Resolve.answered_type_effect ..).mpr (.keep (.inr first))⟩
  | One kind =>
  obtain ⟨found, scan⟩ := first_at_returns hlaw good z kind here
  cases found with
  | none =>
    cases kind with
    | none => exact ⟨_, (DnsEffect.Responder.Resolve.answered_type_effect ..).mpr (.empty any first view scan)⟩
    | some => exact ⟨_, (DnsEffect.Responder.Resolve.answered_type_effect ..).mpr (.unheld any first view scan)⟩
  | some i =>
    obtain ⟨_, _, read, -⟩ := row_view MI hlaw (good.toW MI none) i (DnsResponderLookupFrame.first_at_lt MI s z x a kind scan)
    exact ⟨_, (DnsEffect.Responder.Resolve.answered_type_effect ..).mpr (.held any first view scan read)⟩

/-- `outside` returns, whether the name is blocked or not. -/
theorem outside_returns (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) (rp : responder.write.Reply)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok x) (here : NameHere x a n) :
    ∃ s' rp', responder.resolve.Server.outside MI s rp a = ok (s', rp') := by
  obtain ⟨blocked, isBlocked⟩ := is_blocked_returns hlaw good here
  cases blocked with
  | false => exact ⟨_, _, (DnsEffect.Responder.Resolve.outside_effect ..).mpr ⟨rfl, .refused view isBlocked⟩⟩
  | true => exact ⟨_, _, (DnsEffect.Responder.Resolve.outside_effect ..).mpr ⟨rfl, .blocked view isBlocked⟩⟩

end DnsResponderLookupReturns
