import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Cookie.OwnRebuilt

/-! # TcpLayerTopRecoverable: where a log that returns to LISTEN starts

A connection log that ends toward LISTEN (`nextStart = .listen`) has a
longest prefix in `Phase.start` (`startPrefix`), and that prefix holds no
active OPEN as its latest OPEN call and has not ended (`listen_start_facts`).
The next log carries that prefix, so no carried prefix of a reading has
ended (`carried_not_ended`).
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable
variable {Message : Type}

section ListenStart
variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv Message)}
  {cs : Nat → List (Inc Message)}

/-- An own event of a log sits at a host-log position whose reading is that
log's carried events and its own events before it. -/
theorem own_at (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat}
    (hnm : nm ∈ names L) {before : List (Inc Message)} {a : Inc Message}
    {after : List (Inc Message)} (hsp : cs nm = before ++ a :: after)
    {j : Nat} {e : Ev Message} (hj : a.own[j]? = some e) :
    ∃ i x, L[i]? = some (.conn nm x) ∧ x.ev = e ∧ TagOk a.pair x ∧
      current (cs nm) (subLog nm (L.take i)).length = some (a, a.carried ++ a.own.take j) := by
  have hfl := (hR.1 nm hnm).ownEvents
  have htag := fun k x (h : (subLog nm L)[k]? = some x) => (hR.1 nm hnm).tagAt h
  have hjlt := (List.getElem?_eq_some_iff.mp hj).1
  let k := total before + j
  have hflat_k : ((cs nm).map fun d => d.own).flatten[k]? = some e := by
    rw [hsp, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons]
    have hlen_pre : ((before.map fun d => d.own).flatten).length = total before := rfl
    rw [List.getElem?_append_right (by omega), hlen_pre, Nat.add_sub_cancel_left,
      List.getElem?_append_left hjlt]
    exact hj
  rw [← hfl] at hflat_k
  rcases htk : (subLog nm L)[k]? with _ | x
  · rw [List.getElem?_map, htk] at hflat_k; cases hflat_k
  · rw [List.getElem?_map, htk] at hflat_k
    simp only [Option.map_some, Option.some.injEq] at hflat_k
    obtain ⟨d, hd_at, hxt⟩ := htag k x htk
    have hat_a : incAt (cs nm) k = some a := by
      rw [hsp, incAt_append]
      have hnot : ¬ k < total before := by omega
      simp only [hnot, ↓reduceIte, k, Nat.add_sub_cancel_left, incAt, hjlt]
    rw [hat_a] at hd_at; cases hd_at
    obtain ⟨i, hiL, hlen_i⟩ := Uniq.subLog_index htk
    have hcur : current (cs nm) (subLog nm (L.take i)).length = some (a, a.carried ++ a.own.take j) := by
      rw [hlen_i, hsp]
      have hgo_c : ∀ (ps : List (Inc Message)) (n : Nat),
          current (ps ++ a :: after) (total ps + n) = current (a :: after) n := by
        intro ps n
        induction ps with
        | nil => simp [total]
        | cons u v ihv =>
          rw [List.cons_append, total_cons, current_cons_ne (by simp)]
          have hnot : ¬ u.own.length + total v + n < u.own.length := by omega
          simp only [hnot, ↓reduceIte, show u.own.length + total v + n - u.own.length = total v + n by omega]
          exact ihv
      rw [hgo_c before j]
      cases after with
      | nil => rfl
      | cons _ _ => simp [current, hjlt]
    exact ⟨i, x, hiL, hflat_k, hxt, hcur⟩

/-- A log whose carried prefix has not ended and which closes on a passive
hard ICMP error was opened passively before that close. -/
theorem passive_hard_at (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat}
    (hnm : nm ∈ names L) {before : List (Inc Message)} {a : Inc Message}
    {after : List (Inc Message)} (ordered : cs nm = before ++ a :: after)
    (carried : ended (proj (entries a.carried)) = false)
    (t : Nat) (hard : Event.closed t (.hardIcmp true) ∈ a.proto) :
    ∃ k, a.log[k]? = some (.entry (.wire (.closed t (.hardIcmp true)))) ∧
      openedPassively (entries (a.log.take k)) = true := by
  let finish := Event.closed t (.hardIcmp true)
  have atEntry : Entry.wire finish ∈ entries a.log := by
    obtain ⟨ev, mem, witness⟩ := List.mem_filterMap.mp hard
    cases ev with
    | wire w =>
      have eq : w = finish := Option.some.inj witness
      subst w
      exact mem
    | user _ c => cases c <;> cases witness
    | _ => cases witness
  have fromEntries : ∀ es : List (Ev Message),
      Entry.wire finish ∈ entries es →
        Ev.entry (.wire finish) ∈ es ∨ Ev.rebuilt (.wire finish) ∈ es := by
    intro es
    induction es with
    | nil => intro impossible; cases impossible
    | cons ev tail ih =>
      intro he
      cases ev with
      | entry e =>
        simp only [entries, List.mem_cons] at he
        rcases he with rfl | he
        · exact Or.inl List.mem_cons_self
        · exact (ih he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      | rebuilt e =>
        simp only [entries, List.mem_cons] at he
        rcases he with rfl | he
        · exact Or.inr List.mem_cons_self
        · exact (ih he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      | dropped =>
        exact (ih (by simpa only [entries] using he)).imp (List.mem_cons_of_mem _)
          (List.mem_cons_of_mem _)
      | reset =>
        simp only [entries, List.mem_cons] at he
        rcases he with h0 | he
        · cases h0
        · exact (ih he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  have owned : Ev.entry (Entry.wire finish) ∈ a.own := by
    have recorded := fromEntries _ atEntry
    unfold Conn.log at recorded
    have notCarried : ∀ ev, ev ∈ a.carried →
        (ev = Ev.entry (.wire finish) ∨ ev = Ev.rebuilt (.wire finish)) → False := by
      intro ev fromCarried shape
      have inEntries : Entry.wire finish ∈ entries a.carried :=
        entries_mem_mono (left := [ev]) (fun e he => by
          simp only [List.mem_singleton] at he
          subst e
          exact fromCarried) (by rcases shape with rfl | rfl <;> simp [entries])
      have inProj : finish ∈ proj (entries a.carried) := List.mem_filterMap.mpr ⟨_, inEntries, rfl⟩
      obtain ⟨pre, post, equation⟩ := List.append_of_mem inProj
      rw [equation, show finish :: post = [finish] ++ post from rfl, ← List.append_assoc] at carried
      have endedBefore := ended_prefix_false _ _ carried
      rw [Uniq.ended_snoc] at endedBefore
      simp [finish] at endedBefore
    rcases recorded with r | r <;> rcases List.mem_append.mp r with fromCarried | fromOwn
    · exact (notCarried _ fromCarried (Or.inl rfl)).elim
    · exact fromOwn
    · exact (notCarried _ fromCarried (Or.inr rfl)).elim
    · rcases TcpLayerCookie.own_rebuilt_shape hR hnm (by rw [ordered]; simp) fromOwn with
        ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp owned
  obtain ⟨i, x, hi, shape, _, hcur⟩ := own_at hR hnm ordered hj
  have evidence := hR.2.1 i _ hi
  simp only [EvOk, shape, finish] at evidence
  obtain ⟨_, _, c, evs, _, _, read, _, _, _, _, _, passive, _⟩ := evidence
  rw [hcur] at read
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
  let k := a.carried.length + j
  have atClose : a.log[k]? = some (.entry (.wire finish)) := by
    unfold Conn.log
    rw [List.getElem?_append_right (by dsimp [k]; omega), Nat.add_sub_cancel_left]
    exact hj
  have beforeClose : a.log.take k = a.carried ++ a.own.take j := by
    unfold Conn.log
    rw [List.take_append, List.take_of_length_le (by dsimp [k]; omega), Nat.add_sub_cancel_left]
  exact ⟨k, atClose, beforeClose.symm ▸ ((Bool.and_eq_true _ _).mp passive).1⟩

/-- A log whose carried prefix has not ended and which ends toward LISTEN:
its longest `Phase.start` prefix holds no active OPEN as its latest OPEN call
and has not ended. -/
theorem listen_start_facts (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat}
    (hnm : nm ∈ names L) {before : List (Inc Message)} {a : Inc Message}
    {after : List (Inc Message)} (hsp : cs nm = before ++ a :: after)
    (carriedLive : ended (proj (entries a.carried)) = false)
    {b : Option (Conn Message)} (listen : nextStart a.toConn b = .listen) :
    let n0 := ((List.range (a.log.length + 1)).filter fun n =>
      phase a.agreed (proj (entries (a.log.take n))) == .start).getLast?.getD 0
    phase a.agreed (proj (entries (a.log.take n0))) = .start ∧
    activeOpen (a.log.take n0) = false ∧
    ended (proj (entries (a.log.take n0))) = false := by
  have ha_mem : a ∈ cs nm := by rw [hsp]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨net_a, -, -, htr_a⟩ := (hR.1 nm hnm).incOk a ha_mem
  have hv_a : ValidTraceUntimed (ownConfig cfgOf nm) secret net_a tolPpm a.agreed a.proto := htr_a.2.2.2.2.1
  have hSynReq_a : SynRequiresOpenOk a.agreed (entries a.log) a.start.isReopened :=
    htr_a.syn_requires_open
  have hns : Start.listen = nextStart a.toConn b := listen.symm
  unfold nextStart at hns
  by_cases hard : ∃ t, a.proto.getLast? = some (.closed t (.hardIcmp true))
  · obtain ⟨t, last⟩ := hard
    obtain ⟨j, atHard, passive⟩ := passive_hard_at hR hnm hsp carriedLive
      t (List.mem_of_getLast? last)
    have calls : UserCallsStateOk a.agreed (entries a.log) a.start.isReopened :=
      htr_a.user_calls_state
    exact hardPassive_startPrefix hv_a calls atHard passive
  ·
    have hlast_tl :
        (∃ x_last, a.proto.getLast? = some (.received x_last) ∧ x_last.d.action = .toListen) ∨
        (∃ t0, a.proto.getLast? = some (.closed t0 .toListenTimeout)) := by
      cases hgl : a.toConn.proto.getLast? with
      | none => rw [hgl] at hns; cases hns
      | some ev0 =>
        rw [hgl] at hns
        cases ev0 with
        | received x0 =>
          dsimp only at hns
          split at hns
          · exact Or.inl ⟨x0, rfl, ‹x0.d.action = .toListen›⟩
          · split at hns <;> cases hns
        | closed t0 c0 =>
          cases c0 with
          | toListenTimeout => exact Or.inr ⟨t0, rfl⟩
          | hardIcmp passive =>
            cases passive with
            | false => simp at hns
            | true => exact (hard ⟨t0, hgl⟩).elim
          | _ => cases hns
        | _ => cases hns
    have calls : UserCallsStateOk a.agreed (entries a.log) a.start.isReopened :=
      htr_a.user_calls_state
    exact startPrefix_passive_of_toListen htr_a.1 hv_a hSynReq_a calls hlast_tl

/-- No log of a reading starts from an ended prefix: the first carries
nothing, a fresh log carries nothing, a reopened log carries the processed
SYN, and a log in LISTEN carries the `Phase.start` prefix of the one before. -/
theorem carried_not_ended (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat}
    (hnm : nm ∈ names L) : ∀ c ∈ cs nm, ended (proj (entries c.carried)) = false := by
  obtain ⟨⟨c0, r0, hcs, -, hcar0⟩, hL, -⟩ := hR.1 nm hnm
  have go : ∀ (b? : Option (Inc Message)) (before ys : List (Inc Message)),
      cs nm = before ++ ys →
      Linked (b?.map Inc.toConn) (ys.map Inc.toConn) →
      (∀ a r, ys = a :: r → ended (proj (entries a.carried)) = false) →
      ∀ c ∈ ys, ended (proj (entries c.carried)) = false := by
    intro b? before ys
    induction ys generalizing b? before with
    | nil => intro _ _ _ c hc; cases hc
    | cons a rest ih =>
      intro hsp hLy ha c hc
      rcases List.mem_cons.mp hc with rfl | hcr
      · exact ha c rest rfl
      · cases rest with
        | nil => cases hcr
        | cons d rest' =>
          refine ih (some a) (before ++ [a]) (by rw [hsp]; simp) hLy.2 ?_ c hcr
          intro a' r' heq
          cases heq
          have hfol := hLy.1.2.2
          rw [show d.toConn.start = d.start from rfl] at hfol
          cases hds : d.start with
          | fresh =>
            rw [hds] at hfol
            rw [hfol]
            rfl
          | listen =>
            rw [hds] at hfol
            have hns : nextStart a.toConn (b?.map Inc.toConn) = .listen := by
              rcases hLy.1.2.1 with h | ⟨_, hf⟩
              · rw [show d.toConn.start = d.start from rfl, hds] at h
                exact h.symm
              · rw [show d.toConn.start = d.start from rfl, hds] at hf
                cases hf
            obtain ⟨-, -, hn0_ne⟩ := listen_start_facts hR hnm hsp (ha a (d :: rest') rfl) hns
            rw [show d.carried = d.toConn.carried from rfl, hfol, Uniq.proj_listenCarried]
            exact hn0_ne
          | reopened =>
            rw [hds] at hfol
            obtain ⟨_, y0, _, _, hproc, hcar_d⟩ := hfol
            rw [show d.carried = d.toConn.carried from rfl, hcar_d, reopenCarried_proj]
            simp [ended, withPrefix, withPrefixAux, hproc]
          | resumed _ =>
            rw [hds] at hfol
            exact hfol.elim
  exact go none [] (cs nm) rfl hL (fun a r heq => by
    rw [hcs] at heq
    cases heq
    rw [hcar0]
    rfl)

end ListenStart

end TcpLayerTopRecoverable
