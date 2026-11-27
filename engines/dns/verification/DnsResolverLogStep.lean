import DnsResolverLogTick

/-! # `Inv2` through the caller's inputs, and the events a call shows

`begin_inv2`: a new lookup with a free handle and a valid request; its servers
are distinct (`lookup::valid`). The events: a lookup begun, an output taken
with `Drain` (at the clock), a reply taken (at the clock, from the server the
route names). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Classical

/-! ## Valid requests have distinct servers -/

theorem servers_valid_loop_distinct {S : Usize} (servers : Array Endpoint S) (count : Usize)
    (hc : count.val ≤ S.val) :
    ∀ (k : Nat) (at_ : Usize), at_.val + k = count.val →
      lookup.servers_valid_loop servers count at_ = ok true →
      ∀ i j (hi : i < S.val) (hj : j < S.val), i < j → at_.val ≤ j → j < count.val →
        epOf (servers.val[i]'(by rw [servers.property]; exact hi)) ≠
          epOf (servers.val[j]'(by rw [servers.property]; exact hj)) := by
  intro k
  induction k with
  | zero => intro at_ hk _ i j hi hj hij h1 h2; omega
  | succ k ih =>
    intro at_ hk hv i j hi hj hij h1 h2
    have hlt : at_ < count := by scalar_tac
    have hltS : at_ < S := by scalar_tac
    have hl : at_.val < servers.val.length := by rw [servers.property]; scalar_tac
    have hidx : Array.index_usize servers at_ = ok (servers.val[at_.val]'hl) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
    unfold lookup.servers_valid_loop at hv
    simp only [hlt, hltS, ↓reduceIte, hidx, bind_ok, bind_tc_ok] at hv
    obtain ⟨bv, -, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
    split at hv
    · obtain ⟨b1, hb1, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
      split at hv
      · rw [ok_eq_ok] at hv; cases hv
      · rename_i hnb
        obtain ⟨at1, hat1, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
        have hat1v : at1.val = at_.val + 1 := by
          have := UScalar.add_equiv at_ 1#usize
          rw [hat1] at this; simp at this; omega
        by_cases hja : j = at_.val
        · subst hja
          intro heq
          obtain ⟨r, hr, hiff⟩ := DnsEngineConfig.table_any_loop_spec
            table.SameEndpoint.Insts.Fictionet_engine_dnsTableTestEndpoint servers at_
            (servers.val[at_.val]'hl)
            (fun x => epOf x = epOf (servers.val[at_.val]'hl))
            (fun x => DnsEngineTakeReplyServer.endpoint_same_iff x _) (by scalar_tac)
            at_.val 0#usize (by simp)
          have : b1 = r := by
            unfold table.any at hb1; rw [hb1] at hr; exact (ok_eq_ok.mp hr).symm ▸ rfl
          subst this
          have := hiff.mpr ⟨i, hi, by simp, hij, heq⟩
          rw [this] at hnb; exact hnb rfl
        · exact ih at1 (by omega) hv i j hi hj hij (by omega) h2
    · rw [ok_eq_ok] at hv; cases hv

/-- `lookup::valid` admits only requests with distinct servers. -/
theorem valid_servers {S : Usize} (req : Lookup S) (hv : lookup.valid req = ok true) :
    ServersOk req := by
  intro i j hi hj hic hjc he
  unfold lookup.valid at hv
  obtain ⟨b, -, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
  split at hv
  · split at hv
    · rw [ok_eq_ok] at hv; cases hv
    · obtain ⟨c, hc, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
      split at hv
      · rw [ok_eq_ok] at hv; cases hv
      · have hcc := server_count_cnt _ _ hc
        unfold lookup.servers_valid at hv
        have hcS : c.val ≤ S.val := by rw [hcc]; unfold cntOf; omega
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact servers_valid_loop_distinct req.servers c hcS c.val 0#usize (by simp) hv i j hi hj h
            (by simp) (by rw [hcc]; exact hjc) he
        · exact servers_valid_loop_distinct req.servers c hcS c.val 0#usize (by simp) hv j i hj hi h
            (by simp) (by rw [hcc]; exact hic) he.symm
  · rw [ok_eq_ok] at hv; cases hv

end DnsResolverLog
