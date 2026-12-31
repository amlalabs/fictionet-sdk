import DnsEngine.Lemmas.Responder.Store.Block
import DnsEngine.Lemmas.Responder.Store.AddRecord2
import DnsEngine.Lemmas.Responder.Store.AddZone3
import DnsEngine.Effect.Responder.BuildIn

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun
open fictionet_core.addresses

namespace DnsResponderStore

variable {M Z R B O S X : Type}

/-! ## The store calls of a run -/

/-- Every store call of a run (`add_zone`, `add_record`, `block`) keeps the
invariant. -/
theorem called_good {MI : responder.Memory M Z R B O S X}
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (c : Call) (a : Returned)
    (hc : Called MI s c a s') {addresses : Slice Address} (hf : CallFits addresses c)
    (hu : ∀ l r addrs q o k, c ≠ .udp l r addrs q o k)
    (ht : ∀ k st o b a', c ≠ .tcp k st o b a') : StoreGood MI config s' := by
  match c with
  | .udp .. => exact absurd rfl (hu _ _ _ _ _ _)
  | .tcp .. => exact absurd rfl (ht _ _ _ _ _)
  | .addZone zone =>
    cases a <;> simp only [Called] at hc
    exact have ⟨_, named⟩ := hf; (add_zone_out MI hlaw hg named hc).good
  | .addRecord zone rec =>
    cases a <;> simp only [Called] at hc
    exact add_record_good MI hlaw hg zone rec hf _ hc
  | .block nm =>
    cases a <;> simp only [Called] at hc
    exact block_good MI hlaw hg nm hf _ hc

/-- `DnsResponderLift.AnswerContracts.store` for `StoreGood`. -/
theorem store_good {MI : responder.Memory M Z R B O S X} :
    DnsResponderArena.MemoryLawful MI → ∀ config addresses s c a s',
      StoreGood MI config s → CallFits addresses c →
      (∀ l r addrs q o k, c ≠ .udp l r addrs q o k) → (∀ k st o b a', c ≠ .tcp k st o b a') →
      Called MI s c a s' → StoreGood MI config s' :=
  fun hlaw _ _ _ c a _ hg hf hu ht hc => called_good hlaw hg c a hc hf hu ht

/-! ## The builder -/

/-- `build_in` establishes the invariant: it compares the lengths, and a new
server has no zone, record or blocked row. -/
theorem built_good (MI : responder.Memory M Z R B O S X) {A : Type}
    (builder : responder.builder.Builder A) (arenas : responder.Arenas M Z R B O S X)
    (s : responder.Server M Z R B O S X)
    (run : responder.builder.Builder.build_in MI builder arenas = ok (.Ok s)) :
    StoreGood MI builder.config s := by
  obtain ⟨payload, laid, viewOctets, viewStage, viewSections, octetsLength, stageLength,
    sectionsLength, -, -, -, fields⟩ := DnsEffect.Responder.built MI builder arenas s run
  have hz0 := fields.zones_len; have hr0 := fields.records_len; have hb0 := fields.blocked_len
  have ho := fields.octets_len; have ha := fields.arenas
  have := laid.records_least; have := laid.records_most; have := laid.octets
  have := laid.stage; have := laid.sections; have := laid.headroom
  have hlen : (octetsOf MI s).length = builder.limits.octets.val := by
    simp only [octetsOf, wireOf, List.length_map, ha]
    rw [listOf_ok _ _ _ viewOctets]
    grind
  refine {
    sizes := {
      sameConfig := fields.config, payload,
      zones := by rw [hz0]; simp, records := by rw [hr0]; simp, blocked := by rw [hb0]; simp,
      octets := by rw [ho]; simp,
      arenas := ⟨_, _, {
        sections_ref := by rw [ha]; exact viewSections, stage_ref := by rw [ha]; exact viewStage,
        sections_ge := by omega, sections_le := by omega, stage_room := by omega, stage_max := by omega }⟩ },
    rows := ?_, zoneRowsOk := ?_, zones := ?_, ttls := ?_, origins := ?_,
    blocked := ?_, rrsets := ?_, nested := ?_, owned := ?_, apart := ?_, nodup := ?_, marked := ?_ }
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
  · intro a ha'; simp [recordRows, hr0] at ha'
  · intro z hz; simp [DnsResponderRun.zoneRows, hz0] at hz
  · intro r hr'; simp [recordRows, hr0] at hr'

end DnsResponderStore

