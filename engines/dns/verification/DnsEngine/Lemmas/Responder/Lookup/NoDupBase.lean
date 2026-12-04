import DnsEngine.Lemmas.Responder.Store.SameData

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupSets

namespace DnsResponderLookupNoDup

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

variable {M Z R B O S X : Type}

/-- No two copies of one RR in `l`. -/
abbrev ND (l : List Dns.RR) : Prop := l.Pairwise (fun a b => ¬ Dns.SameRR a b)

theorem nd_snoc {l : List Dns.RR} {y : Dns.RR} (h : ND l) (hy : ∀ x ∈ l, ¬ Dns.SameRR x y) : ND (l ++ [y]) :=
  List.pairwise_append.mpr ⟨h, List.pairwise_singleton _ _, fun a ha b hb => by
    rw [List.mem_singleton] at hb; subst hb; exact hy a ha⟩

theorem nd_mid {l r : List Dns.RR} {y : Dns.RR} (h : ND (l ++ r)) (hy : ∀ x ∈ l ++ r, ¬ Dns.SameRR x y) :
    ND (l ++ [y] ++ r) := by
  have p : List.Perm (l ++ [y] ++ r) ((l ++ r) ++ [y]) := by
    rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left l List.perm_append_comm
  exact (p.pairwise_iff (fun h h' => h (sameRR_symm h'))).mpr (nd_snoc h hy)

theorem nd_single (y : Dns.RR) : ND [y] := List.pairwise_singleton _ _

/-- Two rows of one zone hold different RRs (`StoreGood.nodup`). -/
theorem nodup_rows (MI : responder.Memory M Z R B O S X) {config : responder.Config}
    {s : responder.Server M Z R B O S X} (hg : DnsResponderStore.StoreGood MI config s) {j k : Nat} (hjk : j < k)
    (hk : k < (recordRows MI s).length) {x y : Dns.RR}
    (hz : ((recordRows MI s)[j]'(by omega)).zone = ((recordRows MI s)[k]'hk).zone)
    (hx : rrOf (octetsOf MI s) ((recordRows MI s)[j]'(by omega)) = some x)
    (hy : rrOf (octetsOf MI s) ((recordRows MI s)[k]'hk) = some y) : ¬ Dns.SameRR x y := by
  obtain ⟨y', hy'⟩ := hg.rows _ (List.getElem_mem hk)
  have hzl : ((recordRows MI s)[k]'hk).zone.val < (zoneRows MI s).length := by
    have h1 := hy'.zone
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h1
    simp at h1
  have H := hg.nodup _ hzl
  unfold zoneRRs at H
  rw [List.pairwise_filterMap, List.pairwise_filter, List.pairwise_iff_getElem] at H
  exact H j k (by omega) hk hjk (by simp [hz]) (by simp) x hx y hy


end DnsResponderLookupNoDup
