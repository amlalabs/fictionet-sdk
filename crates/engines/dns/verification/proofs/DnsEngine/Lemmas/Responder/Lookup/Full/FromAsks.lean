import DnsEngine.Lemmas.Responder.Lookup.Full.Asks
import DnsEngine.Lemmas.Responder.Lookup.Full.StarOwed

/-! # The rows of a name hold what it asks for

`Asks` speaks of the zones, and `NameOwed` of the rows that the server goes through. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupExact DnsResponderLookupNegative DnsResponderLookupSets

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {demand : Demand}
  {s : responder.Server M Z R B O S X} {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {any : responder.write.AnyAnswer}
  {z : Usize} {n source : Dns.Name} {put : Dns.RR → Dns.RR} {qtype wanted : U16}

/-- A zone holds no RR of a TYPE that stands for others. -/
theorem selects_held (good : StoreGood MI config s) {held y : Dns.RR} (mem : held ∈ zoneRRs MI s z.val) (type : held.type.val = wanted.val)
    (selects : Dns.QuestionSelectsType wanted.val y.type.val) : y.type.val = wanted.val := by
  obtain ⟨j, inUse, -, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ held).mp mem
  obtain ⟨_, ok_⟩ := good.rows _ (List.getElem_mem inUse)
  have := ok_.kind.not_qtype
  rw [← fin16_val ((recordRows MI s)[j]).kind, ← (rrOf_fields rr).1, type] at this
  simp only [Dns.QuestionSelectsType, Dns.RRType.any, Dns.RRType.mailb, Dns.RRType.maila] at selects
  omega

/-- The SOA of a zone that is silent about the name `n` is demanded of the rows. -/
theorem Asks.soaOwed {inUse : z.val < (zoneRows MI s).length} (asks : Asks demand zones (UsableNow MI s) q qn any n)
    (speaks : SpeaksFor zones q qn (zoneOf MI s z.val (zoneRows MI s)[z.val]) n)
    (silent : Silent qn (zoneOf MI s z.val (zoneRows MI s)[z.val]) n) : SoaOwed MI demand s z.val :=
  fun y held type owner => asks.soa _ speaks silent y held type (orgOf_eq MI s inUse ▸ owner)

/-- What the name `n` asks for is demanded of the rows of its source. -/
theorem Asks.owed (good : StoreGood MI config s) {inUse : z.val < (zoneRows MI s).length} (asks : Asks demand zones (UsableNow MI s) q qn any n)
    (speaks : SpeaksFor zones q qn (zoneOf MI s z.val (zoneRows MI s)[z.val]) n)
    (src : Source qn (zoneOf MI s z.val (zoneRows MI s)[z.val]) n source put) (same : qtype.val = qn.qtype.val) :
    NameOwed MI demand s qtype any z source put := by
  have isZone : z.val < s.zones_len.val := zoneRows_length MI (good.toW MI none) ▸ inUse
  have isCname : qtype = responder.store.CNAME ↔ qn.qtype.val = Dns.RRType.cname := by
    rw [← same]; exact ⟨fun is => by rw [is, CNAME_val]; rfl, fun is => UScalar.eq_of_val_eq (by rw [is, CNAME_val]; rfl)⟩
  have isAny : qtype = responder.resolve.ANY ↔ qn.qtype.val = Dns.RRType.any := by
    rw [← same]
    exact ⟨fun is => by rw [is, DnsResponderLookupNegative.ANY_val]; rfl,
      fun is => UScalar.eq_of_val_eq (by rw [is, DnsResponderLookupNegative.ANY_val]; rfl)⟩
  have follows {y : Dns.RR} (led : Leads MI s qtype z source y) : Followed qn (zoneOf MI s z.val (zoneRows MI s)[z.val]) n (put y) := {
    said := src.told y led.held led.owner (.inr led.isCname)
    isCname := by rw [src.type]; exact led.isCname
    notCname := mt isCname.mpr led.notCname
    notAny := mt isAny.mpr led.notAny
    alone := fun x said owner is => by
      obtain ⟨r, mem, atSource, type, -⟩ := src.back x said owner
      have type : r.type.val = qtype.val := by rw [← type, is, same]
      rcases beside_cname good isZone led.held led.isCname led.owner mem atSource with beside | alsoCname
      · exact led.alone (beside_iff.mpr ⟨type ▸ beside, r, mem, atSource, type⟩)
      · exact led.notCname (isCname.mpr (same ▸ type ▸ alsoCname)) }
  -- a CNAME that is followed is one of the rows
  have leads {y : Dns.RR} (mem : y ∈ zoneRRs MI s z.val) (owner : Dns.Name.Equiv y.name source) (type : y.type.val = Dns.RRType.cname)
      (notCname : qn.qtype.val ≠ Dns.RRType.cname) (notAny : qn.qtype.val ≠ Dns.RRType.any)
      (alone : ∀ r ∈ zoneRRs MI s z.val, Dns.Name.Equiv r.name source → r.type.val ≠ qn.qtype.val) : Leads MI s qtype z source y :=
    ⟨mt isCname.mp notCname, mt isAny.mp notAny, fun beside => by
      obtain ⟨-, r, mem, atSource, type⟩ := beside_iff.mp beside
      exact alone r mem atSource (type.trans same), mem, owner, type⟩
  refine ⟨fun y led => asks.answer _ speaks _ (.alias (follows led)), fun notLed w answered y mem ⟨owner, selects⟩ => ?_,
    fun notLed w answered none_ => asks.soaOwed speaks ⟨fun x said owner => ?_, src.noDname⟩, asks.addresses,
    fun tried any kind one => ?_⟩
  · have selected := same ▸ answered.sel_imp selects
    refine asks.answer _ speaks _ (.row (src.told y mem owner (.inl selected)) (src.owner y owner) (fun x is => ?_) (by rw [src.type]; exact selected)
      fun kind asksAny chosen ⟨x, said, atName, type⟩ => ?_)
    · obtain ⟨r, mem, atSource, type, -⟩ := src.back x is.said (followed_owner is)
      exact notLed r (leads mem atSource (type ▸ is.isCname) is.notCname is.notAny fun r mem atSource type =>
        is.alone (put r) (src.told r mem atSource (.inl (.inl type.symm))) (src.owner r atSource) (Fin.ext (by rw [src.type, type])))
    · obtain ⟨r, mem', atSource, is, -⟩ := src.back x said atName
      rw [src.type]
      cases answered with
      | keep keep => exact absurd (keep.resolve_left (not_not.mpr (isAny.mpr asksAny))) (by rw [chosen]; nofun)
      | empty _ none_ => exact absurd atSource (none_ r mem')
      | held _ one mem'' _ type'' kindIs =>
        cases chosen.symm.trans one
        exact kindIs kind rfl ▸ selects_held good mem'' type'' selects
  · obtain ⟨r, mem, atSource, -, wants, -⟩ := src.back x said owner
    -- the row is of the QTYPE, and then of the TYPE that is answered
    have none_ {r : Dns.RR} (mem : r ∈ zoneRRs MI s z.val) (atSource : Dns.Name.Equiv r.name source)
        (selects : Dns.QuestionSelectsType qn.qtype.val r.type.val) : False := by
      cases answered with
      | keep | empty => exact none_ r mem ⟨atSource, same ▸ selects⟩
      | held _ _ mem atSource type => exact none_ _ mem ⟨atSource, .inl type.symm⟩
    rcases wants with selects | type
    · exact none_ mem atSource selects
    · exact notLed r (leads mem atSource type (fun is => none_ mem atSource (.inl (is.trans type.symm)))
      (fun is => none_ mem atSource (.inr (.inl is)))
        fun r mem atSource type => none_ mem atSource (.inl type.symm))
  · obtain ⟨x, said, owner, type⟩ := asks.tried tried kind (isAny.mp any) one _ speaks
    obtain ⟨r, mem, atSource, same, -⟩ := src.back x said owner
    exact ⟨r, mem, atSource, same ▸ type⟩

end DnsResponderFull
