import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Reassemble.ReasmFreeWfExc
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.V6.Arrive.V6GatherCarriedResult
import IpLayer.Lemmas.V6.Arrive.V6GatherKeepZero
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.V6.Send.HostSameCore

/-! The IPv6 gather calls after opening a slot, including abandonment on overlap. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

/-- Abandoning an overlapping IPv6 fragment preserves the carried reassembly facts. -/
theorem v6_gather_abandoned_overlap
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (c : Config) (e4 : List Cidr4)
      (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (s_o : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q_o : State) (live : Prop)
      (now : U64) (t : ℕ) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet)
      (at_f : Usize) (eff : U64) (key : reasm.Key) (k : Key)
      (key_kind : k = Key.v6 (source6 (wire p.val)) (destination6 (wire p.val)) (fragId (wire p.val) at_f.val))
      (heff_val : eff.val = t) (heff_lt : eff.val < U64.max)
      (hcanon : KeyCanonical key) (hkey_eq : keyOf key = k)
      (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : State) (qrRest : List (Key × Reassembly))
      (hrest : qrRest = q.reasm.filter (fun e => decide (e.1 ≠ k)))
      (hinv : IpInv mem c e4 e6 g4 g6 s q)
      (heff_ge : s.host.now.val ≤ eff.val)
      (hunfq : ∀ e ∈ q.reasm, ¬∃ n z, Finished e.2 n z)
      (fin :
        (∃ a s',
            v6.gather mem s_o now cast p h at_f = ok (a, s') ∧
              IpLayerV6.FragBody6 mem c e4 e6 g4 g6 t eff cast p at_f
                (↑h.field) s q a s' (IpLayerV6.ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
                (IpLayerV6.V6HeldCarried mem c e4 e6 g4 g6 live)) →
          ∃ a s', IpLayerV6.V6GatherCarriedPost mem c e4 e6 g4 g6 s_o q_o live now t cast p h at_f a s')
      (atIdx : Usize) (r0 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (hcnt0 : r0.count = s.reasm.count)
      (hdm0 : r0.data_max = s.reasm.data_max) (hhold0 : r0.holding = s.reasm.holding) (hat_lt0 : atIdx.val < r0.count.val)
      (qr0 : List (Key × Reassembly)) (hrinv0 : ReasmInv mem (hostOf c e4 e6 g4 g6) r0 qr0)
      (hqr0_cases :
        (qr0 = q.reasm ∧ ∃ entry, (keyOf key, entry) ∈ q.reasm ∧ entry.abandoned = false) ∨
          (∀ entry : Reassembly, (keyOf key, entry) ∉ q.reasm) ∧
            qr0 = q.reasm ++ [(keyOf key,
              { first := eff.val, fragments := [], last := none, zero := none, abandoned := false })])
      (ss0 : Slice reasm.Slot) (bs0 : Slice U8)
      (hss0 : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss0)
      (hbs0 : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r0.memory = ok bs0) (hvl0 : atIdx.val < ss0.val.length)
      (q_base : Reassembly)
      (hkey0 : (ss0.val[atIdx.val]'hvl0).key = key)
      (hmem0 : (keyOf key, q_base) ∈ qr0)
      (hmatch0 :
        SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 atIdx.val (ss0.val[atIdx.val]'hvl0)
          (keyOf key) q_base)
      (g : Fragment)
      (hinv6_rest : ReasmV6Carried (hostOf c e4 e6 g4 g6) live qrRest)
      (r_next : Reassembly) (hnext_abandoned : r_next = { q_base with abandoned := true })
      (hstep1 : (¬∃ n z, Finished r_next n z) →
        Step (hostOf c e4 e6 g4 g6) ipChoices q
          (Ev.frag6 t (wire p.val) (cast != .Unicast) at_f.val h.field.val)
          { q with reasm := qrRest ++ [(k, r_next)] })
      (hqbase_zok :
        ∀ (z : Host.Zero), q_base.zero = some z → IpLayerV6.V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z)
      (hqbase_live : live → ∀ (z : Host.Zero), q_base.zero = some z → IpLayerV6.V6ZeroOk (hostOf c e4 e6 g4 g6) z)
      (hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish)
      (hqbase_key :
        ∀ (z : Host.Zero),
          q_base.zero = some z →
            ∀ (source destination : List UInt8) (ident : ℕ),
              k = Key.v6 source destination ident → destination6 z.header = destination)
      (hmk_rinv :
        ∀ (r_cur : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) (ssc : Slice reasm.Slot) (bsc : Slice U8),
          ReasmWf mem r_cur →
            r_cur.count = r0.count →
              r_cur.data_max = r0.data_max →
                r_cur.earliest = r0.earliest →
                  mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_cur.slots = ok ssc →
                    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_cur.memory = ok bsc →
                      ∀ (hsscl : ssc.length = ss0.length),
                        bsc.length = bs0.length →
                          (∀ (i : ℕ) (hi : i < ssc.val.length), i ≠ atIdx.val →
                            ssc.val[i]'hi = ss0.val[i]'(Nat.lt_of_lt_of_eq hi hsscl)) →
                            (∀ (h_1 : atIdx.val < ssc.val.length),
                                (ssc.val[atIdx.val]'h_1).phase.isActive = true ∧
                                  (ssc.val[atIdx.val]'h_1).deadline = (ss0.val[atIdx.val]'hvl0).deadline ∧
                                    (ssc.val[atIdx.val]'h_1).key = key ∧
                                      SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bsc atIdx.val (ssc.val[atIdx.val]'h_1)
                                        k r_next) →
                              (∀ (j : ℕ),
                                  j ≠ atIdx.val →
                                    ∀ (pos : ℕ),
                                      slotBase r0.data_max.val j ≤ pos →
                                        pos < slotBase r0.data_max.val (j + 1) → (↑bsc)[pos]? = (↑bs0)[pos]?) →
                                ReasmInv mem (hostOf c e4 e6 g4 g6) r_cur (qrRest ++ [(k, r_next)]))
      (overlap_run : ∀ r, reasm.Reassembly.abandon mem r0 atIdx = ok r →
        v6.gather mem s_o now cast p h at_f =
          ok (.Done, { host := { s.host with now := eff }, reasm := r }))
      (hgath_fn0 :
        ∀ (ss : Slice reasm.Slot),
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ss →
            ∀ (h : atIdx.val < ss.val.length), (ss.val[atIdx.val]'h).phase = reasm.Phase.Gathering)
      (hov : ∃ h0 ∈ q_base.fragments, Overlap g h0) :
      ∃ a s', IpLayerV6.V6GatherCarriedPost mem c e4 e6 g4 g6 s_o q_o live now t cast p h at_f a s' := by
  let q1 : Whole.State := { q with reasm := qrRest ++ [(k, r_next)] }
  let host_eff := { s.host with now := eff }
  have hbase_present : (k, q_base) ∈ q.reasm := by
    rcases hqr0_cases with ⟨rfl, _⟩ | ⟨hnot_in, hqr0_eq⟩
    · rwa [hkey_eq] at hmem0
    · exfalso
      obtain ⟨_, member, _⟩ := hov
      rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
      rcases hmem0 with member | newEntry
      · exact hnot_in q_base member
      · rw [(Prod.mk.inj newEntry).2] at member
        cases member
  have hsound_next : IpLayerRuns.Sound r_next := by
    rw [hnext_abandoned]
    have original := hinv.sound k q_base hbase_present
    exact { ecn := original.ecn, within_known_end := original.within_known_end
            within_final_fragment := original.within_final_fragment }
  have hnfin_next : ¬ ∃ n z', Finished r_next n z' := by
    rw [hnext_abandoned]
    intro ⟨n, z', hfin⟩
    exact hunfq (k, q_base) hbase_present ⟨n, z', hfin⟩
  have hact0 : ∀ ssx, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r0.slots = ok ssx →
      ∀ (h : atIdx.val < ssx.val.length), (ssx.val[atIdx.val]'h).phase.isActive = true := by
    intro ssx hssx h0; rw [hgath_fn0 ssx hssx h0]; rfl
  obtain ⟨r4, habandon_post⟩ :=
    reasm_abandon_wf_spec mem r0 atIdx hrinv0.wf hat_lt0 hact0
  have hab := habandon_post.ok_eq
  have hwf4 := habandon_post.wf
  have hcnt4 := habandon_post.count_eq
  have hdm4 := habandon_post.data_max_eq
  have hhold4 := habandon_post.holding_eq
  have hearl4 := habandon_post.earliest_eq
  have hmem4 := habandon_post.memory_eq
  have hss4_rel := habandon_post.slots_after
  obtain ⟨ss4, bs4, hsl4⟩ := hwf4.memSlices
  have hss4 := hsl4.slots_ref
  have hbs4 := hsl4.memory_ref
  have hbs4_eq : bs4 = bs0 := by rw [hmem4, hbs0, Result.ok.injEq] at hbs4; exact hbs4.symm
  subst bs4
  obtain ⟨hss4_len, hss4_at⟩ := hss4_rel ss0 ss4 hss0 hss4
  have hss4_set := hss4_at hvl0
  have hvl4 : atIdx.val < ss4.val.length := by change atIdx.val < ss4.length; rw [hss4_len]; exact hvl0
  have hsl4_eq : ss4.val[atIdx.val]'hvl4 =
      { ss0.val[atIdx.val]'hvl0 with phase := .Abandoned } := by
    simp only [hss4_set, List.getElem_set_self]
  have hmatch4 : SlotMatches (hostOf c e4 e6 g4 g6) r0.data_max.val bs0 atIdx.val (ss4.val[atIdx.val]'hvl4) k r_next := by
    rw [hsl4_eq, hnext_abandoned]
    exact
      { keyEq := by show k = keyOf (ss0.val[atIdx.val]'hvl0).key; rw [hkey0, hkey_eq]
        keyCanon := by show KeyCanonical (ss0.val[atIdx.val]'hvl0).key; rw [hkey0]; exact hcanon
        phaseMatch := Or.inr ⟨rfl, rfl⟩
        deadlineEq := by rw [← hkey_eq]; exact hmatch0.deadlineEq
        firstEq := hmatch0.firstEq
        timeoutEq := by rw [← hkey_eq]; exact hmatch0.timeoutEq
        lastWitness := fun hc => by cases hc
        gathering := fun hc => by cases hc }
  have hrinv4 : ReasmInv mem (hostOf c e4 e6 g4 g6) r4 q1.reasm :=
    hmk_rinv r4 ss4 bs0 hwf4 hcnt4 hdm4 hearl4 hss4 hbs4 hss4_len rfl
      (fun i hi hne => by simp only [hss4_set, List.getElem_set_ne (Ne.symm hne)])
      (fun h => ⟨by rw [hsl4_eq]; rfl, by rw [hsl4_eq], by rw [hsl4_eq]; exact hkey0, hmatch4⟩)
      (fun _ _ _ _ _ => rfl)
  have hinv_eff := ipInv_with_now hinv eff heff_ge heff_lt
  have hinv4 : IpInv mem c e4 e6 g4 g6 { host := host_eff, reasm := r4 } q1 :=
    { memLaws := hinv_eff.memLaws, cfgEq := hinv_eff.cfgEq, cfgOk := hinv_eff.cfgOk,
      pmax := hinv_eff.pmax.frame rfl rfl rfl, addr4 := hinv_eff.addr4, addr6 := hinv_eff.addr6,
      groups4 := hinv_eff.groups4, groups6 := hinv_eff.groups6,
      last4 := hinv_eff.last4, last4Redir := hinv_eff.last4Redir, last6 := hinv_eff.last6,
      reasm := hrinv4,
      reasmV4Ok := by
        intro k0 r0' hm0 hv40
        simp only [q1, List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · rw [hrest] at hm_r
          exact hinv_eff.reasmV4Ok k0 r0' (List.mem_filter.mp hm_r).1 hv40
        · exfalso; have hk0_eq := (Prod.mk.inj hpair).1
          obtain ⟨_, _, _, _, hk4⟩ := hv40; rw [hk0_eq, key_kind] at hk4; cases hk4
      owed := hinv_eff.owed, icmpCountHalf := hinv_eff.icmpCountHalf, icmpSize := hinv_eff.icmpSize,
      owedOk := hinv_eff.owedOk, limit := hinv_eff.limit, limit4 := hinv_eff.limit4,
      limitNow := hinv_eff.limitNow, paths := hinv_eff.paths,
      sent4Atomic := hinv_eff.sent4Atomic, heldNone := hinv_eff.heldNone,
      holdNone := ((hhold4.trans hhold0).trans hinv.holdNone).trans (hcnt4.trans hcnt0).symm,
      defaults := hinv_eff.defaults, pmtu := hinv_eff.pmtu, pmtu4 := hinv_eff.pmtu4, acquiring4 := hinv_eff.acquiring4,
      frozen := hinv_eff.frozen_of rfl rfl (hcnt4.trans hcnt0) rfl (hdm4.trans hdm0),
      sound := by
        intro k0 r0 hm0
        simp only [q1, List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · rw [hrest] at hm_r
          exact hinv_eff.sound k0 r0 (List.mem_filter.mp hm_r).1
        · rw [(Prod.mk.inj hpair).2]; exact hsound_next
      v4Live := by
        intro s0 d0 p0 i0 r0 hm0
        simp only [q1, List.mem_append, List.mem_singleton] at hm0
        rcases hm0 with hm_r | hpair
        · rw [hrest] at hm_r
          exact hinv_eff.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm_r).1
        · exfalso; have hk0_eq := (Prod.mk.inj hpair).1; rw [key_kind] at hk0_eq; cases hk0_eq }
  have hinv6_4 : ReasmV6Carried (hostOf c e4 e6 g4 g6) live q1.reasm :=
    reasmV6Carried_append_v6 hinv6_rest
      (fun z hz => by rw [hnext_abandoned] at hz; exact hqbase_zok z hz)
      (fun input z hz => by rw [hnext_abandoned] at hz; exact hqbase_live input z hz)
      (fun f hf => by rw [hnext_abandoned] at hf; exact hqbase_pos f hf)
      (fun z stored source destination ident keyed => by
        rw [hnext_abandoned] at stored
        exact hqbase_key z stored source destination ident keyed)
  have hrun := overlap_run r4 hab
  exact fin ⟨.Done, { host := host_eff, reasm := r4 }, hrun,
    Or.inr (Or.inl { done := rfl, clock := heff_val, core := hostSameCore_refl host_eff,
                     next := ⟨q1, hstep1 hnfin_next, Or.inl ⟨hinv4, hinv6_4, rfl⟩⟩ })⟩

end IpLayerV6
