import StackProofs.Top.Glue.PollEntryIpConfiguredFragV4

/-! Complete native IPv4 arrival (`v4.arrive`) directly on `IpConfiguredInv`
with live static routes (`r4`, `r6`), covering malformed, unaddressed,
acquiring, whole, and fragmented packets while preserving retained legacy
IPv4 owed frames and reassemblies. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section V4ArriveFullConfigured

variable {R MB : Usize}

/-- Full native `v4.arrive` (malformed, unaddressed, acquiring, whole, AND
fragmented packets) directly on `IpConfiguredInv` with live `r4` and
`now.val < U64.max`. -/
theorem v4_arrive_configured
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpConfiguredInv c e4 e6 r4 r6 g4 g6 s q)
    (hredir_gw : r4 = [] ∨ (c.gateway4 ≠ 0#u32 ∧ bcastHop4 e4 c.gateway4 = false))
    (now : U64) (hnow_lt : now.val < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) :
    ∃ a s',
      v4.arrive (StackEffect.Tx.ipMem R MB) s now link p = ok (a, s') ∧
      (match (generalizing := false) a with | .Refused _ => False | _ => True) ∧
      s'.host.limit.last = s.host.limit.last ∧ s.host.now.val ≤ s'.host.now.val ∧
      ((s' = s ∧ (a = .Done ∨ ∃ u out, a = .Up u ∧
          Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv4 (wire p.val) (castOf link) out) q ∧
          ReadUp4 u (.upward out))) ∨
       (∃ h cast, V4DeliverConfiguredPost c e4 e6 r4 r6 g4 g6 s q now link p h cast a s'.host ∧
         s' = { s with host := s'.host }) ∨
       V4FragmentConfiguredPost c e4 e6 r4 r6 g4 g6 s q now link p a s') := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none =>
    exact ⟨.Done, s, by unfold v4.arrive; rw [hot, bind_ok], trivial, rfl, Nat.le_refl _,
      Or.inl ⟨rfl, Or.inl rfl⟩⟩
  | some h =>
    obtain ⟨hwf, _, _, _, hhl, htl, htos, hid, _, hmf, hfo, httl, hpr, hsrc, hdst⟩ := htaken.left
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec (addressed4_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq
      hinv.groups4Len hinv.groups4Take (by rw [hinv.cfgEq]; exact hinv.anyIpOff) (by rw [hinv.cfgEq]) h.source h.destination link)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, _⟩ := haddr_iff
    by_cases hac_not : ac = .Not
    · have hna : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := fun ha => hne_not.mpr ha hac_not
      obtain ⟨a, out, hun⟩ := unaddressed4_arrive_spec mem s h q c e4 e6 g4 g6
        s4 hs4 hs4le hs4eq (by rw [hinv.cfgEq]) hinv.acquiring4 now link p hot (hac_not ▸ hac) hna
      refine ⟨a, s, hun.run, ?_, rfl, Nat.le_refl _, Or.inl ⟨rfl, ?_⟩⟩
      · rcases hun.outcome with ⟨rfl, _⟩ | ⟨up, rfl, _, _⟩ <;> trivial
      · rcases hun.outcome with ⟨rfl, _⟩ | ⟨up, rfl, hread, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨up, out, rfl, hun.step, hread⟩
    · have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := hne_not.mp hac_not
      have hac_acq : ac ≠ .Acquiring := by rw [hac_eq]; split_ifs <;> cases link <;> nofun
      by_cases hfrag : (h.more_fragments || (h.fragment_offset != 0#u16)) = true
      · have hnwh : ¬ Whole4 (wire p.val) := by
          intro ⟨hmf0, hfo0⟩
          have h1 : h.more_fragments = false := hmf.trans hmf0
          have h2 : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (hfo.trans hfo0)
          simp [h1, h2] at hfrag
        obtain ⟨a, s', hfp⟩ := v4_fragment_configured hinv hredir_gw now hnow_lt link p h hot
          hwf haddr hnwh hhl htl htos hid hfo hmf hpr hsrc hdst
        have harr : v4.arrive mem s now link p = ok (a, s') := by
          have hfp_run : v4.fragment mem s now link p = ok (a, s') := hfp.run
          unfold v4.arrive; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]
          cases ac with
          | Not => exact absurd rfl hac_not
          | Ours | Broadcast | Multicast | Acquiring =>
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, v4.is_fragment, hfrag, hfp_run]
        exact ⟨a, s', harr, hfp.not_refused, hfp.limit_last, hfp.now_ge, Or.inr (Or.inr hfp)⟩
      · have hfrag_f : (h.more_fragments || (h.fragment_offset != 0#u16)) = false := Bool.eq_false_iff.mpr hfrag
        have hwh : Whole4 (wire p.val) := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfrag_f
          exact ⟨by rw [← hmf, hfrag_f.1], by rw [← hfo, hfrag_f.2]; rfl⟩
        obtain ⟨a, h', hdeliv⟩ := v4_deliver_configured hinv hredir_gw now link p h ac hot
          hwf hwh hhl htl htos httl hpr hsrc hdst hac_not hac_acq haddr hours hbc
        have harr : v4.arrive mem s now link p = ok (a, { s with host := h' }) := by
          have hdeliv_run : v4.deliver mem s.host now h { cast := ac, link := link } p = ok (a, h') := hdeliv.run
          unfold v4.arrive; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]
          cases ac with
          | Not => exact absurd rfl hac_not
          | Ours | Broadcast | Multicast | Acquiring =>
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, v4.is_fragment, hfrag_f, hdeliv_run]; rfl
        exact ⟨a, { s with host := h' }, harr, hdeliv.not_refused, hdeliv.limit_last, hdeliv.now_ge,
          Or.inr (Or.inl ⟨h, ac, hdeliv, rfl⟩)⟩


end V4ArriveFullConfigured

#print axioms v4_arrive_configured

end StackGlue.Poll
