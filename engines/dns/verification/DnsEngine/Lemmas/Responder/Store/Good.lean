import DnsEngine.Lemmas.Responder.Store.Block
import DnsEngine.Lemmas.Responder.Store.AddRecord2
import DnsEngine.Lemmas.Responder.Store.AddZone3
import DnsEngine.Effect.Responder.New
import DnsEngine.Effect.Responder.StageFixed
import DnsEngine.Effect.Responder.Names.NameMax

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

/-! ## The store calls of a run -/

/-- Every store call of a run (`add_zone`, `add_record`, `block`) keeps the
invariant. -/
theorem called_good {MI : responder.Memory M Z R B O S X}
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (c : Call) (a : Returned)
    (hc : Called MI s c a s') (hu : ∀ l r addrs q o k, c ≠ .udp l r addrs q o k)
    (ht : ∀ k st o b a', c ≠ .tcp k st o b a') : StoreGood MI config s' := by
  match c with
  | .udp .. => exact absurd rfl (hu _ _ _ _ _ _)
  | .tcp .. => exact absurd rfl (ht _ _ _ _ _)
  | .addZone (origin := o) (cls := cl) (soaTtl := t) (soa := so) (ns := ns) =>
    cases a <;> simp only [Called] at hc
    exact add_zone_good MI hlaw hg o cl t so ns _ hc
  | .addRecord zone rec =>
    cases a <;> simp only [Called] at hc
    exact add_record_good MI hlaw hg zone rec _ hc
  | .block nm =>
    cases a <;> simp only [Called] at hc
    exact block_good MI hlaw hg nm _ hc

/-- `DnsResponderLift.AnswerContracts.store` for `StoreGood`. -/
theorem store_good {MI : responder.Memory M Z R B O S X} :
    DnsResponderArena.MemoryLawful MI → ∀ config s c a s',
      StoreGood MI config s →
      (∀ l r addrs q o k, c ≠ .udp l r addrs q o k) → (∀ k st o b a', c ≠ .tcp k st o b a') →
      Called MI s c a s' → StoreGood MI config s' :=
  fun hlaw _ _ c a _ hg hu ht hc => called_good hlaw hg c a hc hu ht







































/-! ## The constructor -/

/-- `Server::new` establishes the invariant: it checks the sizes, and a new
server has no zone, record or blocked row. -/
theorem new_good (MI : responder.Memory M Z R B O S X)
    (config : responder.Config) (arenas : responder.Arenas M Z R B O S X)
    (s : responder.Server M Z R B O S X)
    (h : responder.Server.new MI config arenas = ok (some s)) : StoreGood MI config s := by
  match (DnsEffect.Responder.new_effect MI config arenas (some s)).mp h with
  | .made (stage := stage) (big := big) (sized := sized) (viewStage := viewStage) (checked := checked)
      (room := room) (fields := fields) .. =>
  match sized with
  | .sized (octets := octets) (sections := sections) (fixed := fixed) (viewOctets := viewOctets)
      (viewSections := viewSections) (least := least) (most := most) (stageFixed := stageFixed) (sum := sum) =>
  have hz0 := fields.zones_len; have hr0 := fields.records_len; have hb0 := fields.blocked_len
  have ho := fields.octets_len; have hc := fields.config; have ha := fields.arenas
  obtain ⟨fits, hfitRun, hfits⟩ := DnsResponderNewBound.stage_fits_spec (Slice.len stage)
  rw [checked, ok.injEq] at hfitRun
  have hhead : stage.length + 65600 ≤ Usize.max := by
    simpa [Slice.len_val] using hfits.mp hfitRun.symm
  have hfix := (DnsEffect.Responder.STAGE_FIXED_effect fixed).mp stageFixed
  rw [DnsEffect.Responder.Names.NAME_MAX_val] at hfix sum
  have hlen : (octetsOf MI s).length = octets.length := by
    simp only [octetsOf, wireOf, List.length_map, ha]
    rw [listOf_ok _ _ _ viewOctets]
  refine {
    sizes := {
      sameConfig := hc, payload := ?_,
      zones := by rw [hz0]; simp, records := by rw [hr0]; simp, blocked := by rw [hb0]; simp,
      octets := by rw [ho]; simp,
      arenas := ⟨sections, stage, {
        sections_ref := by rw [ha]; exact viewSections, stage_ref := by rw [ha]; exact viewStage,
        sections_ge := least, sections_le := most, stage_room := ?_, stage_max := hhead }⟩ },
    rows := ?_, zoneRowsOk := ?_, zones := ?_, ttls := ?_, origins := ?_,
    blocked := ?_, rrsets := ?_, nested := ?_, owned := ?_, nodup := ?_ }
  · simp only [UScalar.lt_equiv, not_lt] at big; scalar_tac
  · rw [hlen]; omega
  · intro r hr'; simp [recordRows, hr0] at hr'
  · intro z hz; simp [DnsResponderRun.zoneRows, hz0] at hz
  · intro zd hzd; simp [dataOf, DnsResponderRun.zoneRows, hz0] at hzd
  · intro a ha'; simp [dataOf, recordRows, hr0] at ha'
  · intro i j hi; simp [DnsResponderRun.zoneRows, hz0] at hi
  · intro b hb'; simp [blockedRows, hb0] at hb'
  · intro i j hi; simp [DnsResponderRun.zoneRows, hz0] at hi
  · intro i j hi; simp [DnsResponderRun.zoneRows, hz0] at hi
  · unfold DnsResponderStoreShare.OwnedV
    intro i j hi; simp [DnsResponderRun.zoneRows, hz0] at hi
  · intro z hz; simp [DnsResponderRun.zoneRows, hz0] at hz

end DnsResponderStore

#print axioms DnsResponderStore.new_good
#print axioms DnsResponderStore.block_good
#print axioms DnsResponderStore.add_record_good
#print axioms DnsResponderStore.add_zone_good
#print axioms DnsResponderStore.called_good
#print axioms DnsResponderStore.store_good
#print axioms DnsResponderStore.StoreGood.frame
