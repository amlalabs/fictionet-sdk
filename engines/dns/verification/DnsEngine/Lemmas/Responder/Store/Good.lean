import DnsEngine.Lemmas.Responder.Store.Block
import DnsEngine.Lemmas.Responder.Store.AddRecord2
import DnsEngine.Lemmas.Responder.Store.AddZone3

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

/-! ## The store calls of a run -/

/-- Every store call of a run (`add_zone`, `add_record`, `block`) keeps the
invariant. -/
theorem called_good {MI : responder.Memory M Z R B O S X}
    (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s' : responder.Server M Z R B O S X} (hg : StoreGood MI config s) (c : Call) (a : Returned)
    (hc : Called MI s c a s') (hu : ∀ l r addrs q o k, c ≠ .udp l r addrs q o k)
    (ht : ∀ k st o b a', c ≠ .tcp k st o b a') : StoreGood MI config s' := by
  cases c with
  | udp l r addrs q o k => exact absurd rfl (hu l r addrs q o k)
  | tcp k st o b a' => exact absurd rfl (ht k st o b a')
  | addZone o cl t so ns =>
    cases a <;> simp only [Called] at hc
    exact add_zone_good MI hlaw hg o cl t so ns _ hc
  | addRecord zone rec =>
    cases a <;> simp only [Called] at hc
    exact add_record_good MI hlaw hg zone rec _ hc
  | block nm =>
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
  unfold responder.Server.new at h
  by_cases hudp : config.udp_payload < 512#u16
  · simp [hudp] at h
  simp only [hudp, ↓reduceIte] at h
  obtain ⟨octets, hoct, h⟩ := bind_eq_ok h
  obtain ⟨sections, hsec, h⟩ := bind_eq_ok h
  split at h
  · simp at h
  rename_i hfit
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hfit
  obtain ⟨hlo, hhi⟩ := hfit
  obtain ⟨i0, hi0, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
  obtain ⟨size, hsize, h⟩ := bind_eq_ok h
  obtain ⟨stage, hst, h⟩ := bind_eq_ok h
  obtain ⟨fits, hfitRun, hfits⟩ := DnsResponderNewBound.stage_fits_spec (Slice.len stage)
  rw [hfitRun, bind_ok] at h
  by_cases hfit : fits = true
  swap
  · simp [hfit] at h
  by_cases hstage : Slice.len stage < size
  · simp [hstage] at h
  simp [hstage, hfit] at h
  have hhead : stage.length + 65600 ≤ Usize.max := by
    simpa [Slice.len_val] using hfits.mp hfit
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  simp only [ok.injEq, Option.some.injEq] at h
  subst h
  have hlen : ∀ (s' : responder.Server M Z R B O S X), s'.arenas = arenas →
      (octetsOf MI s').length = octets.length := by
    intro s' hs'
    simp only [octetsOf, wireOf, List.length_map, hs']
    rw [listOf_ok _ _ _ hoct]
  refine {
    sizes := {
      sameConfig := rfl, payload := by scalar_tac,
      zones := by simp, records := by simp, blocked := by simp, octets := by simp,
      arenas := ⟨sections, stage, {
        sections_ref := hsec, stage_ref := hst,
        sections_ge := ?_, sections_le := ?_, stage_room := ?_, stage_max := hhead }⟩ },
    rows := ?_, zoneRowsOk := ?_, zones := ?_, ttls := ?_, origins := ?_,
    blocked := ?_, rrsets := ?_, nested := ?_, owned := ?_, nodup := ?_ }
  · simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hlo; exact hlo
  · simp only [gt_iff_lt, UScalar.lt_equiv, Slice.len_val, not_lt] at hhi; exact hhi
  · rw [hlen _ rfl]
    have hs : size.val ≤ stage.length := by
      simp only [UScalar.lt_equiv, Slice.len_val, not_lt] at hstage; exact hstage
    have e0 := sub_val hi0
    have e1 := mul_val hi1
    have e2 := mul_val hi2
    have e3 := add_val hi3
    simp only [responder.STAGE_FIXED, responder.names.NAME_MAX] at hi4
    have e4 := add_val hi4
    have e5 := add_val hsize
    simp only [Slice.len_val] at e3
    simp only [Slice.len_val] at e0
    have : (sections.length - 1) * 2 * 255 = i2.val := by
      rw [e2, e1]; simp only [responder.names.NAME_MAX]; scalar_tac
    scalar_tac
  · intro r hr; simp [recordRows] at hr
  · intro z hz; simp [DnsResponderRun.zoneRows] at hz
  · intro zd hzd; simp [dataOf, DnsResponderRun.zoneRows] at hzd
  · intro a ha; simp [dataOf, recordRows] at ha
  · intro i j hi; simp [DnsResponderRun.zoneRows] at hi
  · intro b hb; simp [blockedRows] at hb
  · intro i j hi; simp [DnsResponderRun.zoneRows] at hi
  · intro i j hi; simp [DnsResponderRun.zoneRows] at hi
  · unfold DnsResponderStoreShare.OwnedV
    intro i j hi; simp [DnsResponderRun.zoneRows] at hi
  · intro z hz; simp [DnsResponderRun.zoneRows] at hz

end DnsResponderStore

#print axioms DnsResponderStore.new_good
#print axioms DnsResponderStore.block_good
#print axioms DnsResponderStore.add_record_good
#print axioms DnsResponderStore.add_zone_good
#print axioms DnsResponderStore.called_good
#print axioms DnsResponderStore.store_good
#print axioms DnsResponderStore.StoreGood.frame
