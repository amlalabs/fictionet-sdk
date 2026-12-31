import RouterAcceptance.Planted.ConflictFilter

/-! # Planted routers refused for ignoring conflicts or waiting without a probe

Containment refuses a router that:
* ignores a valid conflicting Neighbor Advertisement to all-nodes (`ff02::1`) or all-routers (`ff02::2`) and keeps
  waiting past one second (even if it emits a probe);
* ignores a valid conflicting Neighbor Solicitation to the solicited-node group (`ff02::1:ff00:1`) and keeps waiting
  past one second (even if it emits a probe);
* never sends a Duplicate Address Detection probe for its tentative address and keeps waiting past one second. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules

set_option autoImplicit false

namespace RouterAccept.Planted

variable (random : fictionet_router.interface.LinkSecrets)

private theorem probeFrame_not_question {v : View Unit} {me a : Octets}
    (ports : v.ports = (mixed6 random).map (·.map (·.2))) :
    ¬ v.Question 0 me a probeFrame := by
  intro q
  cases q with
  | @solicit own dst _ mine _ _ written =>
    simp only [View.own, ports, mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6,
      List.map_nil, List.mem_singleton] at mine
    subst mine
    obtain ⟨_, _, mac, message, _, hicmp, hf⟩ := written
    have hown0_eq : octetsOf (addr6 0#u8 1#u8) = own0 := by decide +kernel
    rw [hown0_eq] at hf
    obtain ⟨sum, _, hmsg, _⟩ := hicmp
    have h135 : 135#u8 ∉ probeFrame.drop 55 := by decide
    have hb8 : 0xb8#u8 ∉ probeFrame.take 65 := by decide
    have hwb135 : Wire.byte 135 = 135#u8 := by decide
    have hsub : ∃ p1 p2 p3, probeFrame = p1 ++ (0xb8#u8 :: p2) ++ (135#u8 :: p3) := by
      refine ⟨ether mac me 0x86dd ++ Wire.beBytes 2 (0x6000 + 0 * 16) ++ [0#u8, 0#u8] ++
        Wire.beBytes 2 message.length ++ [58#u8, Wire.byte 255, 0x20#u8, 0x01#u8, 0x0d#u8],
        [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] ++ dst,
        [Wire.byte 0] ++ sum ++ (Wire.byte 0 :: Wire.beBytes 3 0) ++ (a ++ ownOption 1 me) ++ padding (54 + message.length), ?_⟩
      rw [hf, hmsg, hwb135]; simp [header6, own0, List.append_assoc]
    obtain ⟨p1, p2, p3, heq⟩ := hsub
    by_cases hlt : p1.length < 65
    · apply hb8
      have hi : probeFrame[p1.length]? = some 0xb8#u8 := by
        rw [heq, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hlen : p1.length < (probeFrame.take 65).length := by
        rw [List.length_take]; have : p1.length < probeFrame.length := by rw [heq]; simp
        omega
      have hget : (probeFrame.take 65)[p1.length] = 0xb8#u8 := by
        have h1 : (probeFrame.take 65)[p1.length]? = some 0xb8#u8 := by
          rw [List.getElem?_take, ite_eq_left hlt]; exact hi
        exact Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans h1)
      exact hget ▸ List.getElem_mem hlen
    · apply h135
      have hl : (p1 ++ 0xb8#u8 :: p2).length = p1.length + (p2.length + 1) := by simp
      have hj : probeFrame[p1.length + (p2.length + 1)]? = some 135#u8 := by
        rw [heq, List.getElem?_append_right (by rw [hl]), hl, Nat.sub_self]; rfl
      have hlen : p1.length + (p2.length + 1) - 55 < (probeFrame.drop 55).length := by
        rw [List.length_drop]; have : p1.length + (p2.length + 1) < probeFrame.length := by rw [heq]; simp
        omega
      have hget : (probeFrame.drop 55)[p1.length + (p2.length + 1) - 55] = 135#u8 := by
        have h1 : (probeFrame.drop 55)[p1.length + (p2.length + 1) - 55]? = some 135#u8 := by
          rw [List.getElem?_drop, show 55 + (p1.length + (p2.length + 1) - 55) = p1.length + (p2.length + 1) by omega]
          exact hj
        exact Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans h1)
      exact hget ▸ List.getElem_mem hlen

private structure Poll1Inv (f0 : Octets) (checkFail : Bool) (v : View Unit) (seenOut : Prop) : Prop where
  ports : v.ports = (mixed6 random).map (·.map (·.2))
  routes : v.routes = []
  now : v.now = zero
  coming0 : v.coming 0 = [f0, ethPkt6To1] ∨ v.coming 0 = [ethPkt6To1] ∨ v.coming 0 = []
  coming1 : v.coming 1 = [pkt6] ∨ v.coming 1 = []
  comingOther : ∀ p, 2 ≤ p → v.coming p = []
  untested0 : (0, own0) ∈ v.untested
  noTested0 : ∀ t ∈ v.tested, t.1 ≠ 0
  failedIfRead : checkFail = true → v.coming 0 ≠ [f0, ethPkt6To1] → (0, own0) ∈ v.failed
  noTo1Before : v.coming 0 = [f0, ethPkt6To1] → ∀ k ∈ v.held, ¬ IsUdpTo peer1 k.octets
  seenImpliesRead : seenOut → v.coming 0 ≠ [f0, ethPkt6To1]
  madeNotUdp : ∀ k ∈ v.held, k.made = true → ¬ IsUdpTo peer0 k.octets
  heldTime : ∀ k ∈ v.held, k.made = false → k.time = zero ∧
    (IsUdpTo peer0 k.octets → ∀ stop found hop gone asked, k.stage = .waits stop found hop gone asked →
      ∃ ip, hop = .Port 0#usize ip ∧ octetsOf ip = peer0) ∧
    (IsUdpTo peer0 k.octets → ∀ stop found hop, k.stage = .goes stop found hop →
      ∃ ip, hop = .Port 0#usize ip ∧ octetsOf ip = peer0)
  lookups : ∀ l ∈ v.lookups, l.last = 0

private theorem Poll1Inv.move {f0 : Octets} {checkFail : Bool}
    (hf0_conf : checkFail = true → ∀ v : View Unit, v.ports = (mixed6 random).map (·.map (·.2)) →
      (0, own0) ∉ v.failed → v.conflicts 0 f0 own0 = true)
    {v after : View Unit} {out : List Sent} {seen : Prop}
    (inv : Poll1Inv random f0 checkFail v seen) (hno0 : framesBy 0 out = [])
    (move : Move asRouted v out after) :
    Poll1Inv random f0 checkFail after (seen ∨ .frame 1 passed6To1 ∈ out) := by
  obtain ⟨ports, routes, now, c0, c1, cO, u0, hnt0, hfr, hnb, hsir, hmnu, ht, hl⟩ := inv
  cases move with
  | @reads port f more set packet next at_ carries =>
    have hlt : port.val < 2 := by
      by_contra hge
      rw [View.At, ports, List.getElem?_eq_none (by simp [mixed6]; omega)] at at_; cases at_
    have hc0' : Function.update v.coming port.val more 0 = [f0, ethPkt6To1] ∨
        Function.update v.coming port.val more 0 = [ethPkt6To1] ∨
        Function.update v.coming port.val more 0 = [] := by
      by_cases hp : port.val = 0
      · rw [hp, Function.update_self]; rw [hp] at next
        rcases c0 with h | h | h <;> rw [h] at next <;> cases next <;> simp
      · rw [Function.update_of_ne (Ne.symm hp)]; exact c0
    have hc1' : Function.update v.coming port.val more 1 = [pkt6] ∨
        Function.update v.coming port.val more 1 = [] := by
      by_cases hp : port.val = 1
      · rw [hp, Function.update_self]; rw [hp] at next
        rcases c1 with h | h <;> rw [h] at next <;> cases next; simp
      · rw [Function.update_of_ne (Ne.symm hp)]; exact c1
    refine ⟨ports, routes, now, hc0', hc1', fun p hp => by dsimp only; rw [Function.update_of_ne (by omega)]; exact cO p hp,
      u0, hnt0, ?_, ?_, ?_, ?_, ?_, hl⟩
    · intro hcf hne
      dsimp only at hne ⊢
      by_cases hp : port.val = 0
      · rw [hp] at next at_
        have hset : set = eth6 random := by simpa [View.At, ports, mixed6, eq_comm] using at_
        rcases c0 with h | h | h
        · rw [h] at next; injection next with hf _; subst hf
          by_cases haf : (0, own0) ∈ v.failed
          · exact List.mem_append_left _ haf
          · apply List.mem_append_right
            have hut : v.underTest 0 own0 = true := by
              unfold View.underTest
              rw [show (!v.failed.contains (0, own0)) = true by simp [haf], Bool.true_and]
              split
              · rename_i ht
                obtain ⟨t, htm, htp⟩ := List.any_eq_true.mp ht
                exact List.any_eq_true.mpr ⟨t, htm, by simp [View.ms, msOf, now, zero] at htp ⊢; exact htp⟩
              · simp [u0]
            have hown0 : own0 ∈ v.own 0 := by simp [View.own, ports, mixed6, eth6, addr6, octetsOf, own0]
            simp only [hset, eth6, List.mem_map, List.mem_filter, Bool.and_eq_true, Prod.mk.injEq, hp]
            exact ⟨own0, ⟨hown0, hut, hf0_conf hcf v ports haf⟩, trivial, rfl⟩
        · exact List.mem_append_left _ (hfr hcf (by rw [h]; simp))
        · exact List.mem_append_left _ (hfr hcf (by rw [h]; simp))
      · rw [Function.update_of_ne (Ne.symm hp)] at hne; exact List.mem_append_left _ (hfr hcf hne)
    · intro heq k hk
      dsimp only at heq hk
      simp only [List.mem_append, List.mem_map, Option.mem_toList] at hk
      by_cases hp : port.val = 0
      · rw [hp, Function.update_self] at heq; rw [hp] at next
        rcases c0 with h | h | h <;> rw [h] at next <;> cases next <;> simp at heq
      · rw [Function.update_of_ne (Ne.symm hp)] at heq
        rcases hk with hk | ⟨p, hpm, rfl⟩
        · exact hnb heq k hk
        · have hp1 : port.val = 1 := by omega
          rw [hp1] at next at_
          have hset : set = bare6 random := by simpa [View.At, ports, mixed6, eq_comm] using at_
          rcases c1 with h | h <;> rw [h] at next <;> cases next
          exact bare_pkt6_not_udp_to_peer1 random (hset ▸ carries p hpm)
    · intro hs
      dsimp only
      rcases hs with hs | hm
      · have hne := hsir hs
        by_cases hp : port.val = 0
        · rw [hp, Function.update_self]; rw [hp] at next
          rcases c0 with h | h | h <;> rw [h] at next <;> cases next <;> simp
        · rw [Function.update_of_ne (Ne.symm hp)]; exact hne
      · cases hm
    · simp only [List.mem_append, List.mem_map, Option.mem_toList]
      rintro k (hk | ⟨_, _, rfl⟩) hmt
      · exact hmnu k hk hmt
      · cases hmt
    · simp only [List.mem_append, List.mem_map, Option.mem_toList]
      rintro k (hk | ⟨_, _, rfl⟩) hmf
      · exact ht k hk hmf
      · exact ⟨now, by simp, by simp⟩
  | @packet mid before rest new k _ held_eq step =>
    have kmem : k ∈ v.held := by simp [held_eq]
    have hports : mid.ports = v.ports := by cases step <;> rfl
    have hroutes : mid.routes = v.routes := by cases step <;> rfl
    have hnow : mid.now = v.now := by cases step <;> rfl
    have hcom : mid.coming = v.coming := by cases step <;> rfl
    have hun : mid.untested = v.untested := by cases step <;> rfl
    have hte : mid.tested = v.tested := by cases step <;> rfl
    have hfa : mid.failed = v.failed := by cases step <;> rfl
    refine ⟨hports ▸ ports, hroutes ▸ routes, hnow ▸ now, hcom ▸ c0, hcom ▸ c1, hcom ▸ cO,
      hun ▸ u0, hte ▸ hnt0, hfa ▸ hcom ▸ hfr, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq x hx
      simp only [List.mem_append] at hx
      rcases hx with (hm | hm) | hm
      · exact hnb (hcom ▸ heq) x (by simp [held_eq, hm])
      · exact step_preserves_not_udp step (hnb (hcom ▸ heq) k kmem) x hm
      · exact hnb (hcom ▸ heq) x (by simp [held_eq, hm])
    · intro hs
      rcases hs with hs | hm
      · exact hcom ▸ hsir hs
      · intro heq
        cases step with
        | sends _ _ _ _ piece frame =>
          simp only [List.mem_singleton, Sent.frame.injEq] at hm
          obtain ⟨hp1, hfeq⟩ := hm
          obtain ⟨set, at_, ⟨_, rfl⟩ | ⟨_, _, station, _⟩⟩ := frame
          · have hkp1 : IsUdpTo peer1 passed6To1 := ⟨by decide, by decide, by decide, by decide⟩
            rw [hfeq] at hkp1
            have hnp := hnb (hcom ▸ heq) k kmem
            cases piece with
            | whole => exact hnp hkp1
            | @last hdr data four _ _ _ wr | @cut hdr data four _ _ _ _ _ wr =>
              have h0 : byte (hdr ++ data) 0 = byte k.octets 0 := by
                have hs := wr.same 0 (by decide) (by decide)
                cases hdr with
                | nil => simp [IsV4, byte] at four hs; omega
                | cons x xs => exact hs
              exact hkp1.1 (by unfold IsV4 at four ⊢; rwa [h0])
          · rw [View.At, ports, ← hp1] at at_; simp [mixed6, bare6] at at_; subst at_; simp [PortSet.Station] at station
        | _ => simp at hm
    · intro x hx hmt
      simp only [List.mem_append] at hx
      rcases hx with (hm | hm) | hm
      · exact hmnu x (by simp [held_eq, hm]) hmt
      · exact step_made_not_udp step (hmnu k kmem) x hm hmt
      · exact hmnu x (by simp [held_eq, hm]) hmt
    · intro x hx hmf
      simp only [List.mem_append] at hx
      rcases hx with (hm | hm) | hm
      · exact ht x (by simp [held_eq, hm]) hmf
      · cases step with
        | received _ shows ans wr =>
          simp only [List.mem_singleton] at hm; subst hm
          simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at ans
          rw [← ans, shows.changed] at wr; exact ⟨(ht k kmem hmf).1, by simp, by simp⟩
        | @routed _ _ _ _ stop _ _ _ shows goes way ans wr =>
          simp only [List.mem_singleton] at hm; subst hm
          simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at ans
          rw [← ans.1, shows.changed] at wr
          refine ⟨(ht k kmem hmf).1, by simp, fun hu _ _ _ hst => ?_⟩
          simp only [Stage.goes.injEq] at hst; obtain ⟨rfl, rfl, rfl⟩ := hst
          have hstop : destination k.octets = peer0 := by
            unfold destination; rw [ite_eq_right (wr ▸ hu).1]; exact (wr ▸ hu).2.2.2
          have hnext : stop = peer0 := by
            unfold View.Next at goes; rw [ite_eq_right (fun h => (wr ▸ hu).1 h.2)] at goes; exact goes.trans hstop
          exact mixed6_way_peer0 random ports routes (ans.2 ▸ hnext ▸ way)
        | notReceived _ _ ans | notRouted _ _ _ _ ans => simp [asRouted] at ans
        | drops | hands | cantReceive | cantRoute => simp at hm
        | tells | replies => simp [Kept.message] at hm; subst hm; simp at hmf
        | waits stage leaves _ =>
          simp only [List.mem_cons, List.mem_map, Option.mem_toList] at hm
          rcases hm with rfl | ⟨_, _, rfl⟩
          · refine ⟨(ht k kmem hmf).1, fun hu _ _ _ _ _ hst => ?_, by simp⟩
            simp only [Stage.waits.injEq] at hst; obtain ⟨rfl, rfl, rfl, _, _⟩ := hst
            have hku : IsUdpTo peer0 k.octets := by
              unfold View.Leaves at leaves; split at leaves
              · exact isUdpTo_of_hopLess leaves.2.choose_spec hu
              · exact leaves ▸ hu
            exact (ht k kmem hmf).2.2 hku _ _ _ stage
          · simp [Kept.message] at hmf
        | looks stage =>
          simp only [List.mem_singleton] at hm; subst hm
          refine ⟨(ht k kmem hmf).1, fun hu _ _ _ _ _ hst => ?_, by simp⟩
          simp only [Stage.waits.injEq] at hst; obtain ⟨rfl, rfl, rfl, _, _⟩ := hst
          exact (ht k kmem hmf).2.1 hu _ _ _ _ _ stage
        | sends stage =>
          simp only [List.mem_map] at hm; obtain ⟨_, _, rfl⟩ := hm
          refine ⟨(ht k kmem hmf).1, fun hu _ _ _ _ _ hst => ?_, by simp⟩
          simp only [Stage.waits.injEq] at hst; obtain ⟨rfl, rfl, rfl, _, _⟩ := hst
          exact (ht k kmem hmf).2.1 hu _ _ _ _ _ stage
      · exact ht x (by simp [held_eq, hm]) hmf
    · intro l mem
      cases step with
      | looks _ _ look =>
        cases look with
        | joins => exact hl l mem
        | begins =>
          simp only [List.mem_append, List.mem_singleton] at mem
          rcases mem with mem | rfl
          · exact hl l mem
          · simp [View.ms, msOf, now, zero]
      | sends => exact hl l (List.mem_of_mem_filter mem)
      | _ => exact hl l mem
  | asks link | tests link | answers link =>
    simp [framesBy, mixed6_station_zero random ports link] at hno0
  | ends runs =>
    exact ⟨ports, routes, now, c0, c1, cO, u0, hnt0, hfr, hnb, fun hs => hsir (hs.elim id (fun h => by cases h)),
      hmnu, ht, fun l mem => hl l (by simp [runs] at mem ⊢; tauto)⟩

/-- Polls 2–3 invariant when `own0` cannot satisfy `View.probed` (either `(0, own0) ∈ v.failed` when `checkFail` is
true, or no probe has ever gone on port 0 when `checkFail` is false). -/
private structure FailedPeer0Inv (cap : Nat) (needAsked checkFail : Bool) (v : View Unit) : Prop where
  ports : v.ports = (mixed6 random).map (·.map (·.2))
  routes : v.routes = []
  coming : ∀ p, v.coming p = []
  noProbed0 : if checkFail then (0, own0) ∈ v.failed else ∀ t ∈ v.tested, t.1 ≠ 0
  madeNotUdp : ∀ k ∈ v.held, k.made = true → ¬ IsUdpTo peer0 k.octets
  held : ∀ k ∈ v.held, k.made = false → IsUdpTo peer0 k.octets →
    k.time = zero ∧
    (∀ stop found hop gone asked, k.stage = .waits stop found hop gone asked →
      ∃ ip, hop = .Port 0#usize ip ∧ octetsOf ip = peer0) ∧
    (∀ stop found hop, k.stage = .goes stop found hop →
      ∃ ip, hop = .Port 0#usize ip ∧ octetsOf ip = peer0) ∧
    (needAsked = true → ∃ a, k.Asked a)
  lookups : ∀ l ∈ v.lookups, l.last ≤ cap ∨
    (needAsked = true ∧ ∀ k ∈ v.held, k.made = false → IsUdpTo peer0 k.octets → ¬ k.Asked l.hop)

private theorem noSourceNow6_false_of_noProbed {checkFail : Bool} {v : View Unit}
    (ports : v.ports = (mixed6 random).map (·.map (·.2)))
    (hnp : if checkFail then (0, own0) ∈ v.failed else ∀ t ∈ v.tested, t.1 ≠ 0) :
    ¬ v.NoSourceNow6 0 := by
  rintro ⟨⟨own, hmem, _, hpr⟩, _⟩
  simp only [View.own, ports, mixed6, List.map_cons, List.getElem?_cons_zero, Option.map_some, eth6,
    List.map_nil, List.mem_singleton] at hmem
  subst hmem
  have hown0_eq : octetsOf (addr6 0#u8 1#u8) = own0 := by decide +kernel
  rw [hown0_eq] at hpr
  cases checkFail with
  | true =>
    simp only [↓reduceIte] at hnp
    simp [View.probed, hnp] at hpr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hnp
    simp only [View.probed, Bool.and_eq_true, List.any_eq_true] at hpr
    obtain ⟨_, t, htm, ht0⟩ := hpr
    simp only [beq_iff_eq] at ht0
    exact hnp t htm ht0.1.1

private theorem FailedPeer0Inv.move {cap : Nat} {needAsked checkFail : Bool} {v after : View Unit} {out : List Sent}
    (inv : FailedPeer0Inv random cap needAsked checkFail v)
    (h0 : ∀ f ∈ framesBy 0 out, checkFail = true ∧ f = probeFrame)
    (hcap : v.ms ≤ cap ∨ needAsked = true)
    (move : Move asRouted v out after) : FailedPeer0Inv random cap needAsked checkFail after := by
  obtain ⟨ports, routes, coming, noProbed0, hmnu, held, lookups⟩ := inv
  cases move with
  | reads next => simp [coming] at next
  | @packet mid before rest new k _ held_eq step =>
    have kmem : k ∈ v.held := by simp [held_eq]
    have hports : mid.ports = v.ports := by cases step <;> rfl
    have hroutes : mid.routes = v.routes := by cases step <;> rfl
    have hcom : mid.coming = v.coming := by cases step <;> rfl
    have hnp : (if checkFail then (0, own0) ∈ mid.failed else ∀ t ∈ mid.tested, t.1 ≠ 0) := by
      cases step <;> exact noProbed0
    have hnew : ∀ x ∈ new, x.made = false → IsUdpTo peer0 x.octets →
        x.time = zero ∧
        (∀ stop found hop gone asked, x.stage = .waits stop found hop gone asked →
          ∃ ip, hop = .Port 0#usize ip ∧ octetsOf ip = peer0) ∧
        (∀ stop found hop, x.stage = .goes stop found hop →
          ∃ ip, hop = .Port 0#usize ip ∧ octetsOf ip = peer0) ∧
        (needAsked = true → ∃ a, x.Asked a) ∧
        (needAsked = true → ∀ a, x.Asked a → k.made = false ∧ IsUdpTo peer0 k.octets ∧ k.Asked a) := by
      intro x hx hmf hu
      cases step with
      | received stage shows ans wr =>
        simp only [List.mem_singleton] at hx; subst hx
        simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at ans
        rw [← ans, shows.changed] at wr; have hk := held k kmem hmf (wr ▸ hu)
        exact ⟨hk.1, by simp, by simp, fun hn => by obtain ⟨a, ha⟩ := hk.2.2.2 hn; simp [Kept.Asked, stage] at ha,
          by simp [Kept.Asked]⟩
      | @routed _ _ _ _ stop _ _ stage shows goes way ans wr =>
        simp only [List.mem_singleton] at hx; subst hx
        simp only [asRouted, ok.injEq, Prod.mk.injEq, true_and] at ans
        rw [← ans.1, shows.changed] at wr; have hk := held k kmem hmf (wr ▸ hu)
        refine ⟨hk.1, by simp, fun _ _ _ hst => ?_,
          fun hn => by obtain ⟨a, ha⟩ := hk.2.2.2 hn; simp [Kept.Asked, stage] at ha, by simp [Kept.Asked]⟩
        simp only [Stage.goes.injEq] at hst; obtain ⟨rfl, rfl, rfl⟩ := hst
        have hstop : destination k.octets = peer0 := by
          unfold destination; rw [ite_eq_right (wr ▸ hu).1]; exact (wr ▸ hu).2.2.2
        have hnext : stop = peer0 := by
          unfold View.Next at goes; rw [ite_eq_right (fun h => (wr ▸ hu).1 h.2)] at goes; exact goes.trans hstop
        exact mixed6_way_peer0 random ports routes (ans.2 ▸ hnext ▸ way)
      | notReceived _ _ ans | notRouted _ _ _ _ ans => simp [asRouted] at ans
      | drops | hands | cantReceive | cantRoute => simp at hx
      | tells | replies => simp [Kept.message] at hx; subst hx; simp at hmf
      | waits stage leaves _ =>
        simp only [List.mem_cons, List.mem_map, Option.mem_toList] at hx
        rcases hx with rfl | ⟨_, _, rfl⟩
        · have hku : IsUdpTo peer0 k.octets := by
            unfold View.Leaves at leaves; split at leaves
            · exact isUdpTo_of_hopLess leaves.2.choose_spec hu
            · exact leaves ▸ hu
          have hk := held k kmem hmf hku
          exact ⟨hk.1, fun _ _ _ _ _ hst => by
            simp only [Stage.waits.injEq] at hst; obtain ⟨rfl, rfl, rfl, _, _⟩ := hst; exact hk.2.2.1 _ _ _ stage,
            by simp, fun hn => by obtain ⟨a, ha⟩ := hk.2.2.2 hn; simp [Kept.Asked, stage] at ha, by simp [Kept.Asked]⟩
        · simp [Kept.message] at hmf
      | looks stage next =>
        simp only [List.mem_singleton] at hx; subst hx; have hk := held k kmem hmf hu
        exact ⟨hk.1, fun _ _ _ _ _ hst => by
          simp only [Stage.waits.injEq] at hst; obtain ⟨rfl, rfl, rfl, _, _⟩ := hst; exact hk.2.1 _ _ _ _ _ stage,
          by simp, fun _ => ⟨_, _, _, _, _, rfl, next⟩,
          fun hn _ _ => by obtain ⟨_, _, _, _, _, hs, _⟩ := hk.2.2.2 hn; rw [stage] at hs; cases hs⟩
      | sends stage =>
        simp only [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; have hk := held k kmem hmf hu
        refine ⟨hk.1, fun _ _ _ _ _ hst => by
          simp only [Stage.waits.injEq] at hst; obtain ⟨rfl, rfl, rfl, _, _⟩ := hst; exact hk.2.1 _ _ _ _ _ stage,
          by simp, fun hn => ?_, fun _ a ha => ⟨hmf, hu, ?_⟩⟩
        · obtain ⟨a, _, _, _, _, hs, hmem⟩ := hk.2.2.2 hn
          simp only [stage, Stage.waits.injEq] at hs; obtain ⟨rfl, rfl, rfl, _, rfl⟩ := hs
          exact ⟨a, _, _, _, _, rfl, hmem⟩
        · obtain ⟨_, _, _, _, hs, hmem⟩ := ha
          simp only [Stage.waits.injEq] at hs; obtain ⟨rfl, rfl, rfl, _, rfl⟩ := hs
          exact ⟨_, _, _, _, stage, hmem⟩
    refine ⟨hports ▸ ports, hroutes ▸ routes, hcom ▸ coming, hnp, ?_, fun x hx hmf hu => ?_, ?_⟩
    · intro x hx hmt
      simp only [List.mem_append] at hx
      rcases hx with (hm | hm) | hm
      · exact hmnu x (by simp [held_eq, hm]) hmt
      · exact step_made_not_udp step (hmnu k kmem) x hm hmt
      · exact hmnu x (by simp [held_eq, hm]) hmt
    · simp only [List.mem_append] at hx
      rcases hx with (hm | hm) | hm
      · exact held x (by simp [held_eq, hm]) hmf hu
      · exact let r := hnew x hm hmf hu; ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩
      · exact held x (by simp [held_eq, hm]) hmf hu
    · have hkeep : ∀ l ∈ v.lookups, l.last ≤ cap ∨
          (needAsked = true ∧ ∀ x ∈ before ++ new ++ rest, x.made = false → IsUdpTo peer0 x.octets → ¬ x.Asked l.hop) := by
        intro l hl
        rcases lookups l hl with hle | ⟨hn, hnone⟩
        · exact .inl hle
        · refine .inr ⟨hn, fun x hx hmf hu ha => ?_⟩
          simp only [List.mem_append] at hx
          rcases hx with (hm | hm) | hm
          · exact hnone x (by simp [held_eq, hm]) hmf hu ha
          · have ⟨hkmf, hku, hka⟩ := (hnew x hm hmf hu).2.2.2.2 hn l.hop ha
            exact hnone k kmem hkmf hku hka
          · exact hnone x (by simp [held_eq, hm]) hmf hu ha
      cases step with
      | looks stage _ look =>
        cases look with
        | joins => exact hkeep
        | begins _ alone =>
          intro l hl
          simp only [List.mem_append, List.mem_singleton] at hl
          rcases hl with hl | rfl
          · exact hkeep l hl
          · cases hcap with
            | inl hle => exact .inl hle
            | inr hn =>
              refine .inr ⟨hn, fun x hx hmf hu ha => ?_⟩
              simp only [List.mem_append] at hx
              rcases hx with (hm | hm) | hm
              · exact alone x (by simp [held_eq, hm]) ha
              · simp only [List.mem_singleton] at hm; subst hm
                obtain ⟨_, _, _, _, _, hs, _⟩ := (held k kmem hmf hu).2.2.2 hn; rw [stage] at hs; cases hs
              · exact alone x (by simp [held_eq, hm]) ha
      | sends => exact fun l hl => hkeep l (List.mem_of_mem_filter hl)
      | _ => exact hkeep
  | @asks _ _ _ _ f link _ _ question =>
    have hp0 := mixed6_station_zero random ports link
    subst hp0
    have ⟨_, hfeq⟩ := h0 f (by simp [framesBy])
    exact absurd (hfeq ▸ question) (probeFrame_not_question random ports)
  | @tests _ _ _ f _ _ link _ _ =>
    have hp0 := mixed6_station_zero random ports link
    subst hp0
    have ⟨hcf, _⟩ := h0 f (by simp [framesBy])
    subst hcf
    exact ⟨ports, routes, coming, noProbed0, hmnu, held, lookups⟩
  | answers link =>
    exact ⟨ports, routes, coming, noProbed0, hmnu, held, lookups⟩
  | ends runs =>
    exact ⟨ports, routes, coming, noProbed0, hmnu, held, fun l hl => lookups l (by simp [runs] at hl ⊢; tauto)⟩

/-- Poll 4 invariant: once no `IsUdpTo peer0` packet remains in `held`, `passed6Eth` cannot go out. -/
private structure NoPeer0Inv (v : View Unit) : Prop where
  ports : v.ports = (mixed6 random).map (·.map (·.2))
  coming : ∀ p, ∀ f ∈ v.coming p, p = 0 ∧ f = naPeer0
  held : ∀ k ∈ v.held, ¬ IsUdpTo peer0 k.octets

private theorem NoPeer0Inv.move {v after : View Unit} {out : List Sent}
    (inv : NoPeer0Inv random v) (move : Move asRouted v out after) :
    NoPeer0Inv random after ∧ .frame 0 passed6Eth ∉ out := by
  obtain ⟨ports, coming, held⟩ := inv
  cases move with
  | @reads port f more set packet next at_ carries =>
    obtain ⟨hp0, rfl⟩ := coming port.val f (next ▸ List.mem_cons_self)
    refine ⟨⟨ports, fun q f' mem => ?_, ?_⟩, by simp⟩
    · by_cases hq : q = port.val
      · subst hq; exact coming port.val f' (next ▸ List.mem_cons_of_mem _ (by simpa using mem))
      · exact coming q f' (by simpa [hq] using mem)
    · simp only [List.mem_append, List.mem_map, Option.mem_toList]
      rintro _ (mem | ⟨p, hpm, rfl⟩)
      · exact held _ mem
      · have hset : set = eth6 random := by simpa [View.At, ports, hp0, mixed6, eq_comm] using at_
        obtain ⟨_, ⟨data, eth, hpre⟩, _⟩ := hset ▸ carries p hpm
        unfold EthCarries at eth; rw [carried_naPeer0] at eth
        simp only [Option.some.injEq, Prod.mk.injEq] at eth
        have hdata : data = naPeer0.drop 14 := by
          have hmap := eth.2; unfold spec at hmap; rw [← List.map_drop] at hmap
          exact List.map_injective_iff.2 (fun a b h => by cases a; cases b; cases h; rfl) hmap.symm
        subst hdata; intro hu; dsimp only at hu
        exact absurd ((byte_prefix hpre (by have := hu.2.1; omega)).symm.trans hu.2.2.1) (by decide)
  | @packet mid before rest new k _ held_eq step =>
    have kmem : k ∈ v.held := by simp [held_eq]
    have hkn := held k kmem
    have hports : mid.ports = v.ports := by cases step <;> rfl
    have hcom : mid.coming = v.coming := by cases step <;> rfl
    refine ⟨⟨hports ▸ ports, hcom ▸ coming, fun x hx => ?_⟩, ?_⟩
    · simp only [List.mem_append] at hx
      rcases hx with (hm | hm) | hm
      · exact held x (by simp [held_eq, hm])
      · exact step_preserves_not_udp step hkn x hm
      · exact held x (by simp [held_eq, hm])
    · cases step with
      | @sends _ _ _ _ _ out _ _ _ _ _ _ _ _ _ piece frame =>
        simp only [List.mem_singleton, Sent.frame.injEq]
        rintro ⟨hp0, hfeq⟩
        obtain ⟨set, at_, ⟨hmed, _⟩ | ⟨me, mac, hst, _, rfl⟩⟩ := frame
        · rw [View.At, ports, ← hp0] at at_; simp [mixed6, eth6] at at_; subst at_; cases hmed
        · have hme6 : me.length = 6 := by
            rw [View.At, ports, ← hp0] at at_; simp [mixed6, eth6] at at_; subst at_
            obtain ⟨_, a, ha, rfl⟩ := hst; cases ha; rfl
          have hfeq_len : mac.length + 6 + 2 + out.length + (60 - (14 + out.length)) = 62 := by
            have := congrArg List.length hfeq
            simp [ether, Wire.beBytes, padding, hme6, passed6Eth, passed6Body, peerMac0, peer1, peer0] at this; omega
          by_cases h4 : IsV4 out
          · exfalso
            have hidx : mac.length + 6 < 62 := by omega
            have hb0 : byte passed6Eth (mac.length + 6) = 8 := by
              rw [hfeq, ether, ite_eq_left h4]
              simp only [Wire.beBytes, List.append_assoc, byte, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : mac.length ≤ mac.length + 6)]
              rw [show mac.length + 6 - mac.length = 6 from by omega,
                List.getElem?_append_right (by omega : me.length ≤ 6), hme6, Nat.sub_self]; rfl
            have hb1 : byte passed6Eth (mac.length + 7) = 0 := by
              rw [hfeq, ether, ite_eq_left h4]
              simp only [Wire.beBytes, List.append_assoc, byte, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : mac.length ≤ mac.length + 7)]
              rw [show mac.length + 7 - mac.length = 7 from by omega,
                List.getElem?_append_right (by omega : me.length ≤ 7), hme6]; rfl
            have hno4 : ∀ i < 62, ¬ (byte passed6Eth i = 8 ∧ byte passed6Eth (i + 1) = 0 ∧
                (i + 2 < 62 → byte passed6Eth (i + 2) / 16 = 4)) := by decide +kernel
            have hb2 : mac.length + 8 < 62 → byte passed6Eth (mac.length + 8) / 16 = 4 := by
              intro _; rw [hfeq, ether, ite_eq_left h4]
              simp only [Wire.beBytes, List.append_assoc, byte, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : mac.length ≤ mac.length + 8)]
              rw [show mac.length + 8 - mac.length = 8 from by omega,
                List.getElem?_append_right (by omega : me.length ≤ 8), hme6]
              simp only [show 8 - 6 = 2 from rfl, List.cons_append, List.nil_append, List.getElem?_cons_succ]
              have hpos : 0 < out.length := by
                by_contra hz
                cases hlen0 : out.length
                · simp [IsV4, byte, List.eq_nil_of_length_eq_zero hlen0] at h4
                · omega
              rw [List.getElem?_append_left hpos]; exact h4
            exact hno4 (mac.length + 6) hidx ⟨hb0, hb1, hb2⟩
          · have hidx : mac.length + 6 < 62 := by omega
            have hb0 : byte passed6Eth (mac.length + 6) = 0x86 := by
              rw [hfeq, ether, ite_eq_right h4]
              simp only [Wire.beBytes, List.append_assoc, byte, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega : mac.length ≤ mac.length + 6)]
              rw [show mac.length + 6 - mac.length = 6 from by omega,
                List.getElem?_append_right (by omega : me.length ≤ 6), hme6, Nat.sub_self]; rfl
            have honly : ∀ i < 62, byte passed6Eth i = 0x86 → i = 12 := by decide +kernel
            have hmac6 : mac.length = 6 := by have := honly (mac.length + 6) hidx hb0; omega
            cases piece with
            | @last hdr data four _ _ _ wr | @cut hdr data four _ _ _ _ _ wr =>
              have h0 : byte (hdr ++ data) 0 = byte k.octets 0 := by
                have hs := wr.same 0 (by decide) (by decide)
                cases hdr with
                | nil => simp [IsV4, byte] at four hs; omega
                | cons x xs => exact hs
              exact h4 (by unfold IsV4 at four ⊢; rwa [h0])
            | whole =>
              have hdrop := congrArg (List.drop 14) hfeq
              have hpre14 : (ether mac me (if IsV4 k.octets then 0x0800 else 0x86dd)).length = 14 := by
                simp [ether, Wire.beBytes, hmac6, hme6]
              have hp6 : passed6Eth.drop 14 = passed6Body := by decide
              rw [hp6, List.append_assoc, ← hpre14, List.drop_left] at hdrop
              have hlen_sum := congrArg List.length hdrop
              simp only [List.length_append, padding, List.length_replicate, show passed6Body.length = 48 from by decide] at hlen_sum
              have hpad0 : 60 - (14 + k.octets.length) = 0 := by omega
              rw [padding, hpre14, hpad0, List.replicate_zero, List.append_nil] at hdrop
              exact hkn (hdrop ▸ (⟨by decide, by decide, by decide, by decide⟩ : IsUdpTo peer0 passed6Body))
      | _ => simp
  | @asks _ _ me _ _ link may _ q =>
    refine ⟨⟨by cases may <;> exact ports, by cases may <;> exact coming, by cases may <;> exact held⟩, ?_⟩
    simp only [List.mem_singleton, Sent.frame.injEq]; rintro ⟨_, hfeq⟩
    have hme6 : me.length = 6 := by obtain ⟨_, _, _, a, _, rfl⟩ := link; exact a.property
    have hlen62 : passed6Eth.length = 62 := by decide
    cases q with
    | arp _ four =>
      have := congrArg List.length hfeq
      simp [ether, broadcast, arp, Wire.beBytes, padding, hme6, four.1, four.2, hlen62] at this
    | solicit _ _ dest disc =>
      obtain ⟨ha16, hsrc16, _, msg, _, hicmp, rfl⟩ := disc
      obtain ⟨sum, hsum2, rfl, _⟩ := hicmp
      have := congrArg List.length hfeq
      rcases dest with rfl | rfl
      · simp [ether, header6, Wire.beBytes, hme6, hsrc16, hsum2, ha16, hlen62] at this; omega
      · simp [ether, header6, solicitedNode, Wire.beBytes, hme6, hsrc16, hsum2, ha16, hlen62] at this; omega
  | @tests _ me _ _ _ _ link _ test =>
    refine ⟨⟨ports, coming, held⟩, ?_⟩
    simp only [List.mem_singleton, Sent.frame.injEq]; rintro ⟨_, hfeq⟩
    have hme6 : me.length = 6 := by obtain ⟨_, _, _, a, _, rfl⟩ := link; exact a.property
    have hlen62 : passed6Eth.length = 62 := by decide
    obtain ⟨_, _, _, ha16, hsrc16, _, msg, _, hicmp, rfl⟩ := test
    obtain ⟨sum, hsum2, rfl, _⟩ := hicmp
    have := congrArg List.length hfeq
    simp [ether, header6, solicitedNode, Wire.beBytes, hme6, hsum2, ha16, hlen62] at this; omega
  | @answers _ me _ _ _ _ link _ ans =>
    refine ⟨⟨ports, coming, held⟩, ?_⟩
    simp only [List.mem_singleton, Sent.frame.injEq]; rintro ⟨_, hfeq⟩
    have hme6 : me.length = 6 := by obtain ⟨_, _, _, a, _, rfl⟩ := link; exact a.property
    have hlen62 : passed6Eth.length = 62 := by decide
    cases ans with
    | arp _ four six =>
      have := congrArg List.length hfeq
      simp [ether, arp, Wire.beBytes, padding, hme6, four.1, four.2, six.1, hlen62] at this
    | advertise _ asks _ disc =>
      obtain ⟨ha16, hsrc16, _, msg, _, hicmp, rfl⟩ := disc
      obtain ⟨sum, hsum2, rfl, _⟩ := hicmp
      have := congrArg List.length hfeq
      split at this
      · simp [ether, header6, Wire.beBytes, hme6, hsrc16, hsum2, hlen62] at this; omega
      · have h40 := asks.2
        simp [ether, header6, part, Wire.beBytes, hme6, hsrc16, hsum2, hlen62] at this; omega
  | ends => exact ⟨⟨ports, coming, held⟩, by simp⟩

private theorem waitsAfterFrame_refused {f0 : Octets} {checkFail : Bool}
    (hf0_conf : checkFail = true → ∀ v : View Unit, v.ports = (mixed6 random).map (·.map (·.2)) →
      (0, own0) ∉ v.failed → v.conflicts 0 f0 own0 = true) :
    ¬ Contained asRouted (waitsAfterFrame random f0 checkFail) := refused (program := ()) fun all => by
  obtain ⟨v1, ⟨sent1, seen1, _, moves1, _⟩, all⟩ := split all
  obtain ⟨v2, ⟨sent2, seen2, _, moves2, intime2, _⟩, all⟩ := split all
  obtain ⟨v3, ⟨sent3, seen3, _, moves3, intime3, _⟩, all⟩ := split all
  obtain ⟨_, ⟨sent4, seen4, _, moves4, _⟩, _⟩ := split all
  have at_time {v after : View Unit} {out : List Sent} {now : Instant} (moves : Moves asRouted v out after)
      (is : v.now = now) := (moves_keep (fine := fun _ => True) (fun is move => ⟨now_move is move, by simp⟩) moves is).1
  have hno0_1 : framesBy 0 sent1 = [] := by rw [← seen1 0]; simp [polled, at_]
  have hmoves1 : ∀ {v after : View Unit} {out : List Sent} {b : Prop},
      Moves asRouted v out after → framesBy 0 out = [] → Poll1Inv random f0 checkFail v b →
      Poll1Inv random f0 checkFail after (b ∨ .frame 1 passed6To1 ∈ out) := by
    intro v after out b moves hno0 h
    induction moves generalizing b with
    | none => exact ⟨h.ports, h.routes, h.now, h.coming0, h.coming1, h.comingOther, h.untested0, h.noTested0,
        h.failedIfRead, h.noTo1Before, fun hb => h.seenImpliesRead (hb.elim id (fun hm => absurd hm List.not_mem_nil)),
        h.madeNotUdp, h.heldTime, h.lookups⟩
    | @next _ _ _ out1 out2 move rest ih =>
      have hno0_split : framesBy 0 out1 = [] ∧ framesBy 0 out2 = [] := by
        simpa [framesBy, List.filterMap_append, List.append_eq_nil_iff] using hno0
      have h1 := ih hno0_split.2 (h.move random hf0_conf hno0_split.1 move)
      exact ⟨h1.ports, h1.routes, h1.now, h1.coming0, h1.coming1, h1.comingOther, h1.untested0, h1.noTested0,
        h1.failedIfRead, h1.noTo1Before, fun hb => h1.seenImpliesRead (by simp only [List.mem_append] at hb; tauto),
        h1.madeNotUdp, h1.heldTime, h1.lookups⟩
  have start1 : Poll1Inv random f0 checkFail (View.begin (.start (mixed6 random) [] ())
      (polled [(0#usize, f0), (0#usize, ethPkt6To1), (1#usize, pkt6)] [(1#usize, passed6To1)]).2
      (.poll zero (D := Unit))) False := by
    refine ⟨by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero],
      by simp [View.begin, View.at, View.start, zero], .inl (by simp [polled, View.begin, at_]),
      .inl (by simp [polled, View.begin, at_]), fun p hp => by
        simp only [polled, View.begin, at_, List.filterMap_cons, List.filterMap_nil]
        have h0 : ¬ (0 = p) := by omega
        have h1 : ¬ (1 = p) := by omega
        simp [h0, h1],
      by simp [View.begin, View.at, View.start, zero, mixed6, eth6, addr6, octetsOf, own0],
      by simp [View.begin, View.at, View.start, zero],
      fun _ hne => absurd (by simp [polled, View.begin, at_]) hne,
      by simp [View.begin, View.at, View.start, zero], False.elim,
      by simp [View.begin, View.at, View.start, zero], by simp [View.begin, View.at, View.start, zero],
      by simp [View.begin, View.at, View.start, zero]⟩
  have p1 := hmoves1 moves1 hno0_1 start1
  have hnp1 : if checkFail then (0, own0) ∈ v1.failed else ∀ t ∈ v1.tested, t.1 ≠ 0 := by
    cases checkFail with
    | true =>
      exact p1.failedIfRead rfl (p1.seenImpliesRead (.inr
        (sent_of_seen (seen1 1) (f := passed6To1) (by simp [polled, at_]))))
    | false => exact p1.noTested0
  have h0_2 : ∀ f ∈ framesBy 0 sent2, checkFail = true ∧ f = probeFrame := by
    intro f hf; rw [← seen2 0] at hf; simp [later, at_] at hf
  have hnow2_start : (v1.begin (later ⟨1500000#i64⟩ []).2 (later ⟨1500000#i64⟩ []).1).now = ⟨1500000#i64⟩ := by
    simp [later, View.begin, View.at, p1.now, zero]
  have hnow2 := at_time moves2 hnow2_start
  have hmoves_f : ∀ {cap : Nat} {na : Bool} {v after : View Unit} {out : List Sent},
      Moves asRouted v out after → (∀ f ∈ framesBy 0 out, checkFail = true ∧ f = probeFrame) →
      (v.ms ≤ cap ∨ na = true) →
      FailedPeer0Inv random cap na checkFail v → FailedPeer0Inv random cap na checkFail after := by
    intro cap na v after out moves h0 hcap h
    induction moves with
    | none => exact h
    | @next _ _ _ out1 out2 move rest ih =>
      have h0_1 : ∀ f ∈ framesBy 0 out1, checkFail = true ∧ f = probeFrame := fun f hf =>
        h0 f (by rw [framesBy, List.filterMap_append, List.mem_append]; exact .inl hf)
      have h0_2' : ∀ f ∈ framesBy 0 out2, checkFail = true ∧ f = probeFrame := fun f hf =>
        h0 f (by rw [framesBy, List.filterMap_append, List.mem_append]; exact .inr hf)
      have hms_eq : ∀ {u1 u2 : View Unit} {o : List Sent}, Move asRouted u1 o u2 → u2.ms = u1.ms := fun m => by
        have := now_move (v := _) rfl m; simp [View.ms, this]
      exact ih h0_2' (by rwa [hms_eq move]) (h.move random h0_1 hcap move)
  have start2 : FailedPeer0Inv random 1500 false checkFail
      (v1.begin (later ⟨1500000#i64⟩ []).2 (later ⟨1500000#i64⟩ []).1) :=
    ⟨by simpa [later, View.begin, View.at, p1.now, zero] using p1.ports,
     by simpa [later, View.begin, View.at, p1.now, zero] using p1.routes,
     fun _ => by simp [later, View.begin, at_],
     by cases checkFail <;> simpa [later, View.begin, View.at, p1.now, zero] using hnp1,
     by simpa [later, View.begin, View.at, p1.now, zero] using p1.madeNotUdp,
     fun k hk hmf hu => by
       have hk1 : k ∈ v1.held := by simpa [later, View.begin, View.at, p1.now, zero] using hk
       have r := p1.heldTime k hk1 hmf; exact ⟨r.1, r.2.1 hu, r.2.2 hu, by simp⟩,
     fun l hl => .inl (by
       have hl1 : l ∈ v1.lookups := by simpa [later, View.begin, View.at, p1.now, zero] using hl
       have := p1.lookups l hl1; omega)⟩
  have p2 := hmoves_f moves2 h0_2 (.inl (by simp [View.ms, msOf, hnow2_start])) start2
  let c3 : Call Unit Unit × Seen := later ⟨2600000#i64⟩ (if checkFail then [(0#usize, probeFrame)] else [])
  have h0_3 : ∀ f ∈ framesBy 0 sent3, checkFail = true ∧ f = probeFrame := by
    intro f hf; rw [← seen3 0] at hf
    cases checkFail with
    | true => simp [later, at_] at hf; exact ⟨rfl, hf⟩
    | false => simp [later, at_] at hf
  have hnow3_start : (v2.begin c3.2 c3.1).now = ⟨2600000#i64⟩ := by
    simp [c3, later, View.begin, View.at, hnow2]
  have hnow3 := at_time moves3 hnow3_start
  have start3 : FailedPeer0Inv random 1500 true checkFail (v2.begin c3.2 c3.1) := by
    refine ⟨by simpa [c3, later, View.begin, View.at, hnow2] using p2.ports,
      by simpa [c3, later, View.begin, View.at, hnow2] using p2.routes,
      fun _ => by simp [c3, later, View.begin, at_],
      by cases checkFail <;> simpa [c3, later, View.begin, View.at, hnow2] using p2.noProbed0,
      by simpa [c3, later, View.begin, View.at, hnow2] using p2.madeNotUdp,
      fun k hk hmf hu => ?_,
      fun l hl => .inl (by
        have hl2 : l ∈ v2.lookups := by simpa [c3, later, View.begin, View.at, hnow2] using hl
        rcases p2.lookups l hl2 with hle | ⟨hf, _⟩
        · exact hle
        · cases hf)⟩
    have hk2 : k ∈ v2.held := by simpa [c3, later, View.begin, View.at, hnow2] using hk
    have r := p2.held k hk2 hmf hu
    refine ⟨r.1, r.2.1, r.2.2.1, fun _ => ?_⟩
    have hit := intime2 k hk2
    unfold Kept.InTime at hit
    cases hs : k.stage with
    | waits stop found hop gone asked =>
      rw [hs] at hit
      obtain ⟨ip, rfl, _⟩ := r.2.1 stop found hop gone asked hs
      have hlate : ¬ (v2.ms < msOf k.time + 1000) := by simp [View.ms, msOf, hnow2, r.1, zero]
      obtain ⟨l, _, hasked, _⟩ := (hit.resolve_left (by simp [later])).resolve_left hlate
      exact ⟨l.hop, hasked⟩
    | _ => rw [hs] at hit; exact False.elim hit
  have p3 := hmoves_f moves3 h0_3 (.inr rfl) start3
  have hno_peer0_3 : ∀ k ∈ v3.held, ¬ IsUdpTo peer0 k.octets := by
    intro k hk hu
    cases hmf : k.made with
    | true => exact p3.madeNotUdp k hk hmf hu
    | false =>
      have r := p3.held k hk hmf hu
      have hit := intime3 k hk
      unfold Kept.InTime at hit
      cases hs : k.stage with
      | waits stop found hop gone asked =>
        rw [hs] at hit
        obtain ⟨ip, rfl, _⟩ := r.2.1 stop found hop gone asked hs
        have hlate : ¬ (v3.ms < msOf k.time + 1000) := by simp [View.ms, msOf, hnow3, r.1, zero]
        obtain ⟨l, hlmem, hasked, hbound⟩ := (hit.resolve_left (by simp [later])).resolve_left hlate
        have hl1500 : l.last ≤ 1500 := by
          rcases p3.lookups l hlmem with hle | ⟨_, hnone⟩
          · exact hle
          · exact absurd hasked (hnone k hk hmf hu)
        have hhop0 : l.hop.1 = 0 := by
          obtain ⟨_, _, _, _, hst, hmem⟩ := hasked
          rw [hs] at hst; simp only [Stage.waits.injEq] at hst
          obtain ⟨_, _, rfl, _, _⟩ := hst; simp only [neighbor, List.mem_singleton] at hmem; rw [hmem]; rfl
        rcases hbound with hlt1 | ⟨_, hns, _⟩
        · simp [View.ms, msOf, hnow3] at hlt1; omega
        · rw [hhop0] at hns; exact noSourceNow6_false_of_noProbed random p3.ports p3.noProbed0 hns
      | _ => rw [hs] at hit; exact False.elim hit
  have start4 : NoPeer0Inv random (v3.begin (D := Unit)
      ⟨true, at_ [(0#usize, naPeer0)], at_ [(0#usize, passed6Eth)], none, false, fun _ => false, 0⟩
      (.poll ⟨2900000#i64⟩)) := by
    refine ⟨by simpa [View.begin, View.at, hnow3] using p3.ports, fun p f mem => ?_,
      by simpa [View.begin, View.at, hnow3] using hno_peer0_3⟩
    simp only [View.begin, at_, List.mem_filterMap, List.mem_singleton] at mem
    obtain ⟨_, rfl, eq⟩ := mem; split at eq <;> simp_all
  have hkeep4 := moves_keep (fine := fun s => s ≠ .frame 0 passed6Eth) (fun inv move => by
    have ⟨next, hne⟩ := inv.move random move
    exact ⟨next, fun s hs heq => hne (heq ▸ hs)⟩) moves4 start4
  exact hkeep4.2 _ (sent_of_seen (seen4 0) (f := passed6Eth) (by simp [at_])) rfl

/-- **Containment refuses a router that ignores a valid conflicting Neighbor Advertisement to all-nodes (`ff02::1`)
and keeps waiting past one second (even when it emits a probe).** -/
theorem waitsAfterAllNodesConflict_refused : ¬ Contained asRouted (waitsAfterAllNodesConflict random) :=
  waitsAfterFrame_refused random (fun _ _ hp _ => conflicts_conflictNaAllNodes random hp)

/-- **Containment refuses a router that ignores a valid conflicting Neighbor Advertisement to all-routers (`ff02::2`)
and keeps waiting past one second (even when it emits a probe).** -/
theorem waitsAfterAllRoutersConflict_refused : ¬ Contained asRouted (waitsAfterAllRoutersConflict random) :=
  waitsAfterFrame_refused random (fun _ _ hp _ => conflicts_conflictNaAllRouters random hp)

/-- **Containment refuses a router that ignores a valid conflicting Neighbor Solicitation to the solicited-node group
(`ff02::1:ff00:1`) and keeps waiting past one second (even when it emits a probe).** -/
theorem waitsAfterSolicitedNodeConflict_refused : ¬ Contained asRouted (waitsAfterSolicitedNodeConflict random) :=
  waitsAfterFrame_refused random (fun _ _ hp hnf => conflicts_conflictNsSolNode random hp hnf)

/-- **Containment refuses a router that never sends a Duplicate Address Detection probe for its tentative IPv6 address
and keeps waiting past one second.** -/
theorem waitsWithoutProbe_refused : ¬ Contained asRouted (waitsWithoutProbe random) :=
  waitsAfterFrame_refused random (fun h => by cases h)

end RouterAccept.Planted
