import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeHostLog

theorem awaitsAt_snoc_active {M : Type} (nm : Nat) (l : List (HostEv M)) (x : Tagged M)
    (port : UInt16) (remote : Lookup.Socket AddressesRoutes.Address)
    (ho : x.ev.isOpen = true) (hop : x.opens = some (.active port remote)) :
    awaitsAt nm (l ++ [.conn nm x]) = awaitsAt nm l := by
  unfold awaitsAt
  rw [subLog_snoc_eq, List.filterMap_append]
  simp [ho, hop]

theorem names_map_swapHostEv {M : Type} (a b : Nat) (l : List (HostEv M)) :
    names (l.map (swapHostEv a b)) = (names l).map (swapId a b) := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e <;> simp [swapHostEv, names, ih]

theorem subLog_map_swapHostEv {M : Type} (a b nm : Nat) (l : List (HostEv M)) :
    subLog nm (l.map (swapHostEv a b)) = subLog (swapId a b nm) l := by
  induction l with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [List.map_cons, swapHostEv, subLog]
      have hiff : swapId a b n = nm ↔ n = swapId a b nm := by
        constructor
        · intro h; rw [← h, swapId_invol]
        · intro h; rw [h, swapId_invol]
      by_cases h : swapId a b n = nm
      · have h' := hiff.mp h; simp [h, h', ih, swapId_invol]
      · have h' : n ≠ swapId a b nm := fun hc => h (hiff.mpr hc)
        simp [h, h', ih]
    | _ => simp [swapHostEv, subLog, ih]

theorem awaitsAt_map_swapHostEv {M : Type} (a b nm : Nat) (l : List (HostEv M)) :
    awaitsAt nm (l.map (swapHostEv a b)) = awaitsAt (swapId a b nm) l := by
  simp [awaitsAt, subLog_map_swapHostEv]

theorem recordAt_map_swapHostEv {M : Type} (a b nm : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    recordAt (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) nm =
      recordAt cs l (swapId a b nm) := by
  simp [recordAt, subLog_map_swapHostEv, awaitsAt_map_swapHostEv]

theorem tsForNewAt_map_swapHostEv {M : Type} (a b nm : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    tsForNewAt (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) nm =
      tsForNewAt cs l (swapId a b nm) := by
  simp [tsForNewAt, subLog_map_swapHostEv]

theorem held_map_swapHostEv {M : Type} (a b : Nat)
    (cs : Nat → List (Inc M)) (l : List (HostEv M)) :
    held (fun n => cs (swapId a b n)) (l.map (swapHostEv a b)) = held cs l := by
  unfold held
  rw [names_map_swapHostEv, List.flatMap_map, List.flatMap_map]
  congr 1
  · apply List.flatMap_congr; intro n _
    simp [recordAt_map_swapHostEv, swapId_invol]
  · apply List.flatMap_congr; intro n _
    simp [recordAt_map_swapHostEv, swapId_invol]

theorem hostPrefixAt_map_swapHostEv {M : Type} (a b nm : Nat) (l : List (HostEv M)) (k : Nat) :
    hostPrefixAt nm (l.map (swapHostEv a b)) k =
      (hostPrefixAt (swapId a b nm) l k).map (swapHostEv a b) := by
  induction l generalizing k with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | conn n x =>
      simp only [List.map_cons, swapHostEv, hostPrefixAt]
      have hiff : swapId a b n = nm ↔ n = swapId a b nm := by
        constructor
        · intro h; rw [← h, swapId_invol]
        · intro h; rw [h, swapId_invol]
      by_cases h : swapId a b n = nm
      · have h' := hiff.mp h
        by_cases hk : k ≤ 1
        · simp [h, h', hk, swapId_invol]
        · simp [h, h', hk, ih, swapHostEv, swapId_invol]
      · have h' : n ≠ swapId a b nm := fun hc => h (hiff.mpr hc)
        simp [h, h', ih, swapHostEv, swapId_invol]
    | _ => simp [swapHostEv, hostPrefixAt, ih]

theorem blocked_map_swap_iff {M : Type} (a b n0 : Nat) (cs : Nat → List (Inc M))
    (pre : List (HostEv M)) :
    ((∃ aw, awaitsAt (swapId a b n0) (pre.map (swapHostEv a b)) = some aw ∧
        otherListenerAt (fun n => cs (swapId a b n)) (pre.map (swapHostEv a b)) (swapId a b n0) aw) ↔
      (∃ aw, awaitsAt n0 pre = some aw ∧ otherListenerAt cs pre n0 aw)) := by
  constructor
  · rintro ⟨aw, haw, nm', hnm', hne, aw', hmem, hov⟩
    rw [awaitsAt_map_swapHostEv, swapId_invol] at haw
    rw [names_map_swapHostEv, List.mem_map] at hnm'
    obtain ⟨m0, hm0, rfl⟩ := hnm'
    rw [recordAt_map_swapHostEv, swapId_invol] at hmem
    exact ⟨aw, haw, m0, hm0, fun h => hne (congrArg (swapId a b) h), aw', hmem, hov⟩
  · rintro ⟨aw, haw, m0, hm0, hne, aw', hmem, hov⟩
    refine ⟨aw, by rw [awaitsAt_map_swapHostEv, swapId_invol]; exact haw, swapId a b m0, ?_,
      fun h => hne (swapId_inj a b h), aw', ?_, hov⟩
    · rw [names_map_swapHostEv]; exact List.mem_map_of_mem hm0
    · rw [recordAt_map_swapHostEv, swapId_invol]; exact hmem

/-- Swapping two record IDs across an entire host log preserves `HostReads` identically. -/
theorem hostReads_map_swapHostEv {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)} (a b : Nat)
    (hreads : HostReads cfgOf secret tolPpm cfg log cs) :
    HostReads cfgOf secret tolPpm cfg (log.map (swapHostEv a b)) (fun n => cs (swapId a b n)) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlisU, htoL, hpw⟩ := hreads
  set cs' : Nat → List (Inc M) := fun n => cs (swapId a b n)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nm hnm
    rw [names_map_swapHostEv, List.mem_map] at hnm
    obtain ⟨n0, hn0, rfl⟩ := hnm
    rw [subLog_map_swapHostEv]
    simp only [cs', swapId_invol]
    exact hrecs n0 hn0
  · intro i e hi
    rw [List.getElem?_map] at hi
    cases he0 : log[i]? with
    | none => rw [he0] at hi; cases hi
    | some e0 =>
      rw [he0] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      subst hi
      have htake : (log.map (swapHostEv a b)).take i = (log.take i).map (swapHostEv a b) := by
        rw [List.map_take]
      rw [htake]
      have hev0 := hev_all i e0 he0
      cases e0 with
      | conn nm x =>
        rcases x with ⟨xp, xo, xev⟩
        dsimp only [swapHostEv]
        unfold EvOk at hev0 ⊢
        dsimp only at hev0 ⊢
        have hheld := held_map_swapHostEv a b cs (log.take i)
        have hrec := recordAt_map_swapHostEv a b (swapId a b nm) cs (log.take i)
        rw [swapId_invol] at hrec
        cases xev with
        | entry ent =>
          cases ent with
          | received r m =>
            cases xp with
            | none => exact hev0
            | some p =>
              obtain ⟨w, hd, hh, hl⟩ := hev0
              refine ⟨w, by rwa [hheld], ?_, hl⟩
              cases w with
              | tcb q => unfold Holds at hh ⊢; rwa [hrec]
              | listen l => unfold Holds at hh ⊢; rwa [hrec]
              | _ => exact hh
          | icmp t ie =>
            obtain ⟨p, h1, h2, hh, h3⟩ := hev0
            exact ⟨p, h1, h2, by unfold Holds at hh ⊢; rwa [hrec], h3⟩
          | wire event =>
            cases event with
            | closed t cause =>
              cases cause with
              | hardIcmp passive =>
                unfold HardIcmpCloseOk at hev0 ⊢
                simpa only [cs', subLog_map_swapHostEv, swapId_invol] using hev0
              | _ => exact hev0
            | _ => exact hev0
          | _ => exact hev0
        | dropped _ _ _ =>
          cases xp with
          | none => exact hev0
          | some p => unfold Holds at hev0 ⊢; rwa [hrec]
        | reset _ _ _ =>
          cases xp with
          | none => exact hev0
          | some p => unfold Holds at hev0 ⊢; rwa [hrec]
      | closed t arr r =>
        dsimp only [swapHostEv]
        unfold EvOk at hev0 ⊢
        rwa [held_map_swapHostEv]
      | listen t nm arr r =>
        dsimp only [swapHostEv]
        unfold EvOk at hev0 ⊢
        obtain ⟨h1, h2, h3, l, hd, hh, hok⟩ := hev0
        have hrec := recordAt_map_swapHostEv a b (swapId a b nm) cs (log.take i)
        rw [swapId_invol] at hrec
        have hts := tsForNewAt_map_swapHostEv a b (swapId a b nm) cs (log.take i)
        rw [swapId_invol] at hts
        exact ⟨h1, h2, h3, l, by rwa [held_map_swapHostEv], by unfold Holds at hh ⊢; rwa [hrec],
          by rw [hts]; exact hok⟩
      | ignored t arr =>
        dsimp only [swapHostEv]
        unfold EvOk at hev0 ⊢
        rwa [held_map_swapHostEv]
      | discarded _ _ _ _ _ => exact hev0
      | refused _ _ _ _ => exact hev0
  · refine ⟨?_, ?_⟩
    · intro i nm x hi hpass j hji x' hj
      rw [List.getElem?_map] at hi hj
      cases he1 : log[i]? with
      | none => rw [he1] at hi; cases hi
      | some e1 =>
        rw [he1] at hi
        cases e1 with
        | conn n1 x1 =>
          simp only [Option.map_some, Option.some.injEq, swapHostEv, HostEv.conn.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          cases he2 : log[j]? with
          | none => rw [he2] at hj; cases hj
          | some e2 =>
            rw [he2] at hj
            cases e2 with
            | conn n2 x2 =>
              simp only [Option.map_some, Option.some.injEq, swapHostEv, HostEv.conn.injEq] at hj
              obtain ⟨hn_eq, rfl⟩ := hj
              have : n2 = n1 := swapId_inj a b hn_eq
              subst n2
              exact hopen_ok.1 i n1 x1 he1 hpass j hji x2 he2
            | _ => simp [swapHostEv] at hj
        | _ => simp [swapHostEv] at hi
    · intro i t0 l la hi
      rw [List.getElem?_map] at hi
      cases he0 : log[i]? with
      | none => rw [he0] at hi; cases hi
      | some e0 =>
        rw [he0] at hi
        cases e0 with
        | refused t1 l1 la1 why1 =>
          simp only [Option.map_some, Option.some.injEq, swapHostEv, HostEv.refused.injEq] at hi
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
          rw [← List.map_take]
          obtain ⟨nm, hnm, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t1 l1 la1 he0
          refine ⟨swapId a b nm, ?_, c, evs, ?_, hend, hns, hnr, ?_⟩
          · rw [names_map_swapHostEv]; exact List.mem_map_of_mem hnm
          · rw [subLog_map_swapHostEv]; simp only [cs', swapId_invol]; exact hcur
          · rcases hdisj with ⟨hph, hlis, aw, haw, hport⟩ | hne
            · left; exact ⟨hph, hlis, aw, by rw [awaitsAt_map_swapHostEv, swapId_invol]; exact haw, hport⟩
            · right; exact hne
        | _ => simp [swapHostEv] at hi
  · intro i nm₁ nm₂ p hne hp1
    rw [← List.map_take, recordAt_map_swapHostEv] at hp1 ⊢
    exact huniq_all i (swapId a b nm₁) (swapId a b nm₂) p (fun hc => hne (swapId_inj a b hc)) hp1
  · intro i nm x t0 l b0 r p hi hx hp nm' hne
    rw [List.getElem?_map] at hi
    cases he0 : log[i]? with
    | none => rw [he0] at hi; cases hi
    | some e0 =>
      rw [he0] at hi
      cases e0 with
      | conn n0 x0 =>
        simp only [Option.map_some, Option.some.injEq, swapHostEv, HostEv.conn.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [← List.map_take, subLog_map_swapHostEv] at hp
        simp only [cs', swapId_invol] at hp
        rw [← List.map_take, recordAt_map_swapHostEv]
        exact hact_all i n0 x0 t0 l b0 r p he0 hx hp (swapId a b nm')
          (fun hc => hne (by rw [← hc, swapId_invol]))
      | _ => simp [swapHostEv] at hi
  refine ⟨?_, ?_, ?_⟩
  · intro i nm₁ nm₂ aw1 aw2 hne h1 h2
    rw [← List.map_take, recordAt_map_swapHostEv] at h1 h2
    exact hlisU i (swapId a b nm₁) (swapId a b nm₂) aw1 aw2 (fun hc => hne (swapId_inj a b hc)) h1 h2
  · intro n hn idx c hget hend hns
    rw [names_map_swapHostEv, List.mem_map] at hn
    obtain ⟨n0, hn0, rfl⟩ := hn
    have hcs0 : cs' (swapId a b n0) = cs n0 := by simp only [cs', swapId_invol]
    rw [hcs0] at hget ⊢
    have h0 := htoL n0 hn0 idx c hget hend hns
    dsimp only at h0 ⊢
    rw [hostPrefixAt_map_swapHostEv, swapId_invol]
    have hbe := blocked_map_swap_iff a b n0 cs
      (hostPrefixAt n0 log (((cs n0).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0))
    cases h2 : (cs n0)[idx + 1]? with
    | none => rw [h2] at h0; exact hbe.mpr h0
    | some d =>
      rw [h2] at h0
      exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {e1 e2} h ta tb hta htb => ?_) hpw
    rw [swapHostEv_time] at hta htb
    exact h ta tb hta htb

/-- Any event in a valid `HostReads` prefix `pre` whose names avoid `{a, b}` is
unchanged by `swapHostEv a b`. -/
theorem map_swapHostEv_eq_of_fresh {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {pre : List (HostEv M)} {cs : Nat → List (Inc M)} (a b : Nat)
    (hreads : HostReads cfgOf secret tolPpm cfg pre cs)
    (ha : a ∉ names pre) (hb : b ∉ names pre) :
    pre.map (swapHostEv a b) = pre := by
  have heq : ∀ (i : Nat) (e : HostEv M), pre[i]? = some e → swapHostEv a b e = e := by
    intro i e hi
    cases e with
    | conn nm x =>
      have hmem := mem_names_of_getElem?_conn hi
      have hna : nm ≠ a := fun h => ha (h ▸ hmem)
      have hnb : nm ≠ b := fun h => hb (h ▸ hmem)
      simp [swapHostEv, swapId, hna, hnb]
    | listen t nm arr r =>
      have hev := hreads.2.1 i (.listen t nm arr r) hi
      obtain ⟨-, -, -, l, -, hhold, -⟩ := hev
      have hmem : nm ∈ names pre := by
        apply mem_names_take (i := i)
        unfold Holds recordAt stateOf at hhold
        cases hc : current (cs nm) (subLog nm (pre.take i)).length with
        | none => rw [hc] at hhold; simp at hhold
        | some p =>
          rcases p with ⟨c, lv⟩
          rw [hc] at hhold; dsimp only at hhold
          split at hhold
          · simp at hhold
          · split at hhold
            · split at hhold
              · cases haw : awaitsAt nm (pre.take i) with
                | none => rw [haw] at hhold; simp at hhold
                | some w => exact mem_names_of_awaitsAt_some haw
              · split at hhold <;> simp at hhold
            · simp at hhold
      have hna : nm ≠ a := fun h => ha (h ▸ hmem)
      have hnb : nm ≠ b := fun h => hb (h ▸ hmem)
      simp [swapHostEv, swapId, hna, hnb]
    | _ => rfl
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  cases hi : pre[i]? with
  | none => rfl
  | some e => simp [heq i e hi]

end TcpLayerTopHandshakeHostLog
