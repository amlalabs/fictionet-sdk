import TcpLayer.Lemmas.Timers.Tick.Reads.Entries

/-! # Quiet entries under any tags keep the host reading

`hostReads_append_tick` appends the quiet entries `E` of one record under the
tags `tickTag p`. A call step logs the same kind of entries under other tags
(a close or a report that names no pair). `hostReads_append_quiet_tags` is the
same step for any tags `xs` whose events are the entries `E`: the final log
meets the connection's rules under the host readings before the step
(`hostStaleOffer L cs nm c`, `hostHandedOff L cs nm c`), and the reopen rules
of the final logs are read off the host reading before the step.
-/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopRecoverable (total subLog_take_length_le key HandoffIssChange
  incOk_extendOwn_no_receive)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReads

variable {Message : Type}

/-- A quiet entry is no OPEN call. -/
theorem openCall_quiet {e : Entry Message} (he : QuietEntry e) :
    (Ev.entry e).openCall = none := by
  cases e <;> simp_all [QuietEntry, Ev.openCall]

section Step

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- **Quiet entries of one record under any tags.** Record `nm`'s connection
logs are `pre ++ [c]`. Appending the record's events `xs`, whose events are the
quiet entries `E`, all at a time `t` no earlier than any event of `L`, keeps
the host reading with `c` extended by `E`, given that the final log meets the
connection's rules under the host readings before the step (`hok`) and, if it
ends, starts the record afresh (`hnext`). -/
theorem hostReads_append_quiet_tags {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} (xs : List (Tagged Message)) (E : List (Entry Message))
    (hxs : xs.map (·.ev) = E.map Ev.entry)
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hEt : ∀ e ∈ E, e.time = t)
    (hEq : ∀ e ∈ E, QuietEntry e)
    (hEl : ∀ t0, Entry.wire (.closed t0 .toListenTimeout) ∉ E)
    (hpair : ∀ x ∈ xs, TagOk c.pair x)
    (hevok : ∀ x ∈ xs, ∀ (cs₀ : Nat → List (Inc Message)) P,
      EvOk (cfgOf secret).host.mmsSAtOpen cs₀ P (HostEv.conn nm x) (cfgOf secret).host.dropListenSynFin)
    (hnext : ended (extendMany c (E.map Ev.entry)).toConn.proto = true →
      nextStart (extendMany c (E.map Ev.entry)).toConn = .fresh)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ E)
    (hok : (extendMany c (E.map Ev.entry)).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c)) :
    HostReads cfgOf secret tolPpm cfg (L ++ xs.map (HostEv.conn nm))
      (csAppend cs nm pre c (E.map Ev.entry)) cookies := by
  have hrec_nm := hR.1 nm hnm
  have hre_orig : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [c]) := by
    rw [← hcs]; exact hrec_nm.2.2.2.1
  have hlk_orig : Linked none ((pre ++ [c]).map Inc.toConn) := by
    rw [← hcs]; exact hrec_nm.2.1
  have hpl_orig : PairsLinked (pre ++ [c]) := by
    rw [← hcs]; exact hrec_nm.2.2.1
  have hEnt := nonTxRx_of_quiet hok hEq
  have noSegment : ∀ ev ∈ proj (entries (E.map Ev.entry)),
      (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r) := by
    intro ev hev
    obtain ⟨e, he, hee⟩ := mem_proj_entries_map hev
    exact hEnt e he ev hee
  have sameIss : (sndState c.agreed (extendMany c (E.map Ev.entry)).proto).iss =
      (sndState c.agreed c.proto).iss := by
    rw [proto_extendMany, sndState_append_nonTxRx c.agreed c.proto _ noSegment]
  have hre : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [extendMany c (E.map Ev.entry)]) :=
    incReopens_extendMany hre_orig hlk_orig hpl_orig
      (fun ev member => (noSegment ev member).2)
      (fun t0 hmem => by
        obtain ⟨e, he, hee⟩ := mem_proj_entries_map hmem
        cases e with
        | wire w =>
          simp only [Entry.event?, Option.some.injEq] at hee
          subst hee
          exact hEl t0 he
        | user _ uc => cases uc <;> simp [Entry.event?] at hee
        | _ => simp [Entry.event?] at hee)
      sameIss
      (fun net hnet => by
        obtain ⟨net', hnet', _, htr'⟩ := hok
        have : net' = net := Option.some.inj (hnet'.symm.trans hnet)
        subst this
        exact htr'.2.2.2.2.1)
  have evOf : ∀ x ∈ xs, ∃ e ∈ E, x.ev = .entry e := by
    intro x hx
    have member : x.ev ∈ xs.map (·.ev) := List.mem_map_of_mem hx
    rw [hxs] at member
    obtain ⟨e, he, same⟩ := List.mem_map.mp member
    exact ⟨e, he, same.symm⟩
  have ordinaryTag : ∀ x ∈ xs, ∀ u, x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro x hx u same
    obtain ⟨e, he, read⟩ := evOf x hx
    rw [read] at same
    exact ordinary u ((Ev.entry.inj same) ▸ he)
  have noReceive : ∀ r m, Entry.received r m ∉ entries (E.map Ev.entry) := by
    intro r m mem
    rcases mem_entries mem with before | fromRebuilt | ⟨_, _, _, impossible⟩
    · obtain ⟨e, member, same⟩ := List.mem_map.mp before
      have eq := Ev.entry.inj same
      subst e
      exact (hEq (.received r m) member : False)
    · obtain ⟨_, _, same⟩ := List.mem_map.mp fromRebuilt
      cases same
    · cases impossible
  have count : (subLog nm L).length = total pre + c.own.length := by
    have length := congrArg List.length hrec_nm.ownEvents
    rw [hcs] at length
    simpa [total] using length
  have updated : csAppend cs nm pre c (E.map Ev.entry) nm =
      pre ++ [extendMany c (E.map Ev.entry)] := by
    simp [csAppend]
  have currentFrame (i n : Nat) :
      (current (csAppend cs nm pre c (E.map Ev.entry) n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    by_cases named : n = nm
    · subst n
      rw [updated, hcs]
      apply current_key_extendMany
      rw [← count]
      exact subLog_take_length_le nm L i
    · rw [show csAppend cs nm pre c (E.map Ev.entry) n = cs n by simp [csAppend, named]]
  have okAfter : (extendMany c (E.map Ev.entry)).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer (L ++ xs.map (HostEv.conn nm)) (csAppend cs nm pre c (E.map Ev.entry)) nm
        (extendMany c (E.map Ev.entry)))
      (hostHandedOff (L ++ xs.map (HostEv.conn nm)) (csAppend cs nm pre c (E.map Ev.entry)) nm
        (extendMany c (E.map Ev.entry))) := by
    refine incOk_extendOwn_no_receive hcs updated hrec_nm rfl rfl rfl rfl rfl
      noReceive complete ?_ currentFrame hok
    intro j donor x time _ outside found closes _
    rw [List.getElem?_append_right outside] at found
    obtain ⟨tag, present, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
    obtain rfl := (HostEv.conn.inj same).2
    exact (ordinaryTag tag present time closes).elim
  have hevs := hostReads_append_entries (notRebuilt := fun x hx en h => by
      obtain ⟨e, he, read⟩ := evOf x hx
      rw [read] at h; cases h) hR hnm hcs xs ht
    (fun x hx => by
      obtain ⟨e, he, read⟩ := evOf x hx
      rw [read]
      simp [Ev.time, hEt e he])
    hpair
    (fun x hx => by
      obtain ⟨e, he, read⟩ := evOf x hx
      rw [read]
      exact openCall_quiet (hEq e he))
    hevok
    (by rw [hxs]; exact hnext)
    (fun ys hys _ q hq => by
      refine tcbs_extendMany_sub (hnoR := fun e he en same => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
          obtain ⟨e', he', read⟩ := evOf y (hys.subset hy)
          rw [read] at same; cases same)
        pre c (ys.map (·.ev)) _ ?_ ?_ q (by rwa [List.length_map])
      · intro e he
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
        obtain ⟨e', he', read⟩ := evOf y (hys.subset hy)
        rw [read]
        exact isOpen_eq_false_of_openCall (openCall_quiet (hEq e' he'))
      · intro ev hev
        obtain ⟨a, ha, hav⟩ := List.mem_filterMap.1 hev
        rcases mem_entries ha with ha | fromRebuilt | ⟨_, _, _, rfl⟩
        · obtain ⟨y, hy, hya⟩ := List.mem_map.1 ha
          obtain ⟨e', he', read⟩ := evOf y (hys.subset hy)
          rw [read] at hya
          have eq := Ev.entry.inj hya
          exact hEnt e' he' ev (by rw [eq]; exact hav)
        · obtain ⟨y, hy, hya⟩ := List.mem_map.1 fromRebuilt
          obtain ⟨e', he', read⟩ := evOf y (hys.subset hy)
          rw [read] at hya
          cases hya
        · simp [Entry.event?] at hav)
    complete ordinaryTag
    (by rw [hxs]; exact HandoffIssChange.of_eq sameIss)
    (by rw [hxs]; exact okAfter)
    (by rw [hxs]; exact hre)
  rw [hxs] at hevs
  exact hevs

end Step

#print axioms hostReads_append_quiet_tags

end TcpLayerTopTimersTickReads
