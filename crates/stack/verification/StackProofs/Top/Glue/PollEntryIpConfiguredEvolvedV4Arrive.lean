import StackProofs.Top.Glue.PollAnyIpNothingTaken4
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Frag

/-! Full evolved IPv4 arrival (`v4_arrive_evolved`) directly on `IpEvolvedInv`
with arbitrary live static routes `r4`/`r6`, retained legacy IPv4 reassemblies,
and retained legacy IPv4 owed frames:
- malformed packets (`taken_ingress = none`),
- unaddressed and `acquiring4` packets (`addressed4 = .Not`),
- fragmented packets (`v4_fragment_evolved`),
- whole datagrams (`v4_deliver_evolved`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedV4Arrive

variable {R MB : Usize}

private theorem arr4_bind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- Complete postcondition of `v4.arrive` on `IpEvolvedInv`. -/
structure V4ArriveEvolvedPost
    (c₀ c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (s' : StackDriven.IpState R MB) : Prop where
  run : v4.arrive (StackEffect.Tx.ipMem R MB) s now link p = ok (a, s')
  not_refused : match (generalizing := false) a with | .Refused _ => False | _ => True
  limit_last : Whole4 (wire p.val) ∨ NoSweep6 st.q (Host.key4 (wire p.val)) t →
    s'.host.limit.last = s.host.limit.last
  outcome :
    -- Case 1: Malformed or unaddressed/acquiring (state unchanged, single untimed `.recv4` step).
    (s' = s ∧
      ∃ out, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices st.q (.recv4 (wire p.val) (castOf link) out) st.q ∧
        ((a = .Done ∧ out = .none) ∨
         (∃ u, a = .Up u ∧ (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up (.recv4 (wire p.val) (castOf link) out) = [.upward out] ∧
           ReadUp4 u (.upward out) ∧
           ∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4))) ∨
    -- Case 2: Fragment handled by `v4_fragment_evolved`.
    V4FragmentEvolvedPost c₀ c e4 e6 r4 r6 g4 g6 s st now t link p a s' ∨
    -- Case 3: Whole datagram handled by `v4_deliver_evolved`.
    (s' = { s with host := s'.host } ∧
      ∃ h cast, V4DeliverEvolvedPost c e4 e6 r4 r6 g4 g6 s st.q now t link p h cast a s'.host)

/-- Full native `v4.arrive` directly on `IpEvolvedInv` with live static routes
`r4`/`r6`, retained legacy IPv4 reassemblies, and retained legacy IPv4 owed
frames. Completely unconditional when `r4 = []`. -/
theorem v4_arrive_evolved
    {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (hHost : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (hR4Eq : st.routes4 = r4) (hR6Eq : st.routes6 = r6)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (hunf : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hmtu0 : c.mtu = c₀.mtu)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (hredir4 : r4 = [] ∨ s.host.redirect4_set = false)
    (htie : Routes4NoBcastTie e4 r4)
    (now : U64) (t : Nat) (ht : t = max now.val s.host.now.val) (ht_lt : t < U64.max)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    ∃ a s', V4ArriveEvolvedPost c₀ c e4 e6 r4 r6 g4 g6 s st now t link p a s' := by
  let mem := StackEffect.Tx.ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_ingress_spec p)
  cases ot with
  | none =>
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices st.q (.recv4 (wire p.val) (castOf link) .none) st.q := by
      by_cases allowed : SourceRouteAllowed4 ipChoices (wire p.val)
      · exact ⟨Or.inl ⟨allowed,
          ⟨fun hc => htaken ⟨hc.left.left, hc.left.right.right.right, allowed⟩,
           fun hc => htaken ⟨hc.left.left, hc.left.right.left, allowed⟩⟩,
          fun hc => htaken ⟨hc.right.left, hc.right.right.right.right, allowed⟩,
          fun hf => absurd ⟨hf.left, hf.right.left, allowed⟩ htaken⟩, rfl⟩
      · exact ⟨Or.inr ⟨allowed, rfl⟩, rfl⟩
    exact ⟨.Done, s, {
      run := by unfold v4.arrive; rw [hot, bind_ok]
      not_refused := trivial, limit_last := fun _ => rfl
      outcome := Or.inl ⟨rfl, .none, hstep, Or.inl ⟨rfl, rfl⟩⟩ }⟩
  | some h =>
    obtain ⟨hwf, hclean, _, hmean_ex, hhl, htl, htos, hid, _, hmf, hfo, httl, hpr, hsrc, hdst⟩ := htaken.left
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_none_taken mem rfl hinv.cfgOk s.host rfl hinv.cfgEq hinv.routes4Take plain4 hinv.addr4 hinv.addr6
        hinv.groups4Len hinv.groups4Take
        h.source h.destination link)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst link
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, hmc⟩ := haddr_iff
    by_cases hac_not : ac = .Not
    · have hna : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := fun ha => hne_not.mpr ha hac_not
      obtain ⟨a, out, hun⟩ := unaddressed4_arrive_spec mem s h st.q c e4 e6 g4 g6
        s4 hs4 hs4le hs4eq (by rw [hinv.cfgEq]) hinv.acquiring4 now link p hot (hac_not ▸ hac) hna
      refine ⟨a, s, {
        run := hun.run
        not_refused := by rcases hun.outcome with ⟨rfl, _⟩ | ⟨_, rfl, _, _⟩ <;> trivial
        limit_last := fun _ => rfl
        outcome := Or.inl ⟨rfl, out, hun.step, ?_⟩ }⟩
      rcases hun.outcome with ⟨rfl, rfl⟩ | ⟨up, rfl, read, packet⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · refine Or.inr ⟨up, rfl, ?_, read, packet⟩
        cases out with
        | none =>
          cases up with
          | Upward record => cases record <;> exact False.elim read
          | _ => exact False.elim read
        | transport => rfl
        | error => rfl
    · have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := hne_not.mp hac_not
      have hac_acq : ac ≠ .Acquiring := by rw [hac_eq]; split_ifs <;> cases link <;> nofun
      have hmatch_f := match_cast_not ac hac_not
      by_cases hfrag : (h.more_fragments || (h.fragment_offset != 0#u16)) = true
      · have hnwh : ¬ Whole4 (wire p.val) := by
          intro ⟨hmf0, hfo0⟩
          have hmf_f : h.more_fragments = false := hmf.trans hmf0
          have hfo_0 : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (hfo.trans hfo0)
          simp [hmf_f, hfo_0] at hfrag
        obtain ⟨a, s', hfp⟩ := v4_fragment_evolved (plain4 := plain4) hHost hR4Eq hR6Eq hinv hinv6 hunf hmtu0 hns hredir4 htie
          now t ht ht_lt link p h hot hwf hclean haddr hnwh hhl htl htos hid hfo hmf hpr hsrc hdst
        refine ⟨a, s', {
          run := by
            unfold v4.arrive; refine arr4_bind hot (arr4_bind hac (arr4_bind hmatch_f ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, bind_ok, hfrag, hfp.run]
          not_refused := hfp.not_refused
          limit_last := fun no => hfp.limit_last (no.resolve_left hnwh)
          outcome := Or.inr (Or.inl hfp) }⟩
      · have hfrag_f : (h.more_fragments || (h.fragment_offset != 0#u16)) = false := Bool.eq_false_iff.mpr hfrag
        have hwh : Whole4 (wire p.val) := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hfrag_f
          exact ⟨by rw [← hmf, hfrag_f.1], by rw [← hfo, hfrag_f.2]; rfl⟩
        have hmc' : ac = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p h := by
          refine ⟨fun h1 => ?_, fun ⟨h1, _, h2, h3, h4⟩ => hmc.mpr ⟨h1, h2, h3, h4⟩⟩
          obtain ⟨h1, h2, h3, h4⟩ := hmc.mp h1
          have hclsD : h.destination.val / 2 ^ 28 = 14 := by
            rcases h2 with h224 | hmem
            · rw [h224]; decide
            · exact (hinv.cfgOk.groups4_ok h.destination hmem).1
          exact ⟨h1, hclsD, h2, h3, h4⟩
        obtain ⟨a, h', hdp⟩ := v4_deliver_evolved (plain4 := plain4) hinv hns (hredir4.imp id .inr) now t link p h ac hot
          hwf hclean hwh hmean_ex hhl htl httl hpr hsrc hdst hac_not hac_acq haddr hours hbc hmc'
        have hlim' : h'.limit.last = s.host.limit.last := by
          obtain ⟨_, _, _, _, hcase⟩ := hdp.outcome
          rcases hcase with ⟨_, _, _, hs⟩ | hl
          · exact hs.limit_last
          · exact hl.limit_last
        have hnr' : match (generalizing := false) a with | .Refused _ => False | _ => True := by
          obtain ⟨_, _, _, _, hcase⟩ := hdp.outcome
          rcases hcase with ⟨_, _, _, hs⟩ | hl
          · cases a with | Done | Up _ | Held => trivial | Refused _ => exact hs.up
          · rw [hl.arrival_done]; trivial
        refine ⟨a, { s with host := h' }, {
          run := by
            unfold v4.arrive; refine arr4_bind hot (arr4_bind hac (arr4_bind hmatch_f ?_))
            simp only [Bool.false_eq_true, ↓reduceIte, v4.is_fragment, bind_ok, hfrag_f, hdp.run]; rfl
          not_refused := hnr', limit_last := fun _ => hlim'
          outcome := Or.inr (Or.inr ⟨rfl, h, ac, hdp⟩) }⟩

end EvolvedV4Arrive

#print axioms v4_arrive_evolved

end StackGlue.Poll
