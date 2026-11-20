import TlsSentHellos

/-! # The engine's second ClientHello meets `Tls.SecondClientHelloOk`

Spec done check 2, the sender half of `Tls.SentHandshakeEventOk` for the
ClientHello sent after a HelloRetryRequest (RFC 8446 sections 4.1.2, 4.1.4,
4.2.2, 4.2.8, 4.2.10 and 4.2.11). The engine checks the second hello
against the first with `RetryHello` and `RetryOrder`, and against its own
configuration with `SentHello`, as it does the first.
`SentHello.secondClientHelloOk` shows these imply the protocol's
`Tls.SecondClientHelloOk` for the client policy of the first hello
(`senderPolicy` at the time the first hello was sent), with each kept
ticket's age taken anew when the second hello is sent (`retryAges`).
-/

namespace TlsEngine

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-! ## Lists of extensions with distinct types -/

theorem eq_of_nodupTypes {es : List Extension} (nd : (es.map Tls.Extension.etype).Nodup)
    {a b : Extension} (ha : a ∈ es) (hb : b ∈ es) (same : a.etype = b.etype) : a = b :=
  List.inj_on_of_nodup_map nd ha hb same

theorem findExt_of_mem {es : List Extension} (nd : (es.map Tls.Extension.etype).Nodup)
    {e : Extension} (he : e ∈ es) : Tls.findExt es e.etype = some e.data := by
  unfold Tls.findExt
  obtain ⟨x, hx⟩ : ∃ x, es.find? (fun x => x.etype == e.etype) = some x :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨e, he, by simp⟩)
  have mem := List.mem_of_find?_eq_some hx
  have ty : x.etype = e.etype := by simpa using List.find?_some hx
  rw [hx, eq_of_nodupTypes nd mem he ty]
  rfl

theorem zip_map_eq {α β : Type} (f : α → β) :
    ∀ (l1 l2 : List α), l1.map f = l2.map f → ∀ p ∈ l1.zip l2, f p.1 = f p.2
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    intro p mem
    simp only [List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact h.1
    · exact zip_map_eq f l1 l2 h.2 p mem

/-! ## Which PSKs a retry keeps -/

theorem keptIndices_cons (n : Nat) (b : Bool) (keep : List Bool) :
    Tls.keptIndices (n + 1) (b :: keep) =
      (if b then [0] else []) ++ (Tls.keptIndices n keep).map (· + 1) := by
  unfold Tls.keptIndices
  rw [List.range_succ_eq_map, List.zip_cons_cons, List.filterMap_cons, List.zip_map_left,
    List.filterMap_map, List.map_filterMap]
  have fn : ((fun kb : Nat × Bool => if kb.2 = true then some kb.1 else none) ∘
      Prod.map Nat.succ id) =
      (fun x : Nat × Bool => Option.map (· + 1) (if x.2 = true then some x.1 else none)) := by
    funext x; obtain ⟨i, c⟩ := x; cases c <;> rfl
  rw [fn]
  cases b <;> rfl

theorem keptIndices_mem :
    ∀ (n : Nat) (keep : List Bool) (i : Nat), i ∈ Tls.keptIndices n keep →
      i < n ∧ keep[i]? = some true
  | 0, keep, i, h => by simp [Tls.keptIndices] at h
  | n + 1, [], i, h => by simp [Tls.keptIndices] at h
  | n + 1, b :: keep, i, h => by
    rw [keptIndices_cons] at h
    rcases List.mem_append.mp h with h | h
    · cases b <;> simp at h
      subst h; exact ⟨Nat.succ_pos _, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
      obtain ⟨lt, at_⟩ := keptIndices_mem n keep j hj
      exact ⟨by omega, by simpa using at_⟩

theorem filterMap_getElem? {α β : Type} (h : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, (h x).isSome) →
      (l.filterMap h).length = l.length ∧ ∀ j : Nat, (l.filterMap h)[j]? = (l[j]?).bind h
  | [], _ => by simp
  | x :: l, all => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (all x List.mem_cons_self)
    obtain ⟨len, at_⟩ := filterMap_getElem? h l (fun z hz => all z (List.mem_cons_of_mem _ hz))
    refine ⟨by simp [hy, len], fun j => ?_⟩
    cases j <;> simp [hy, at_]

/-- The kept entries of a list, in order, are the entries at the kept indices. -/
theorem kept_eq {α : Type} :
    ∀ (l : List α) (keep : List Bool), keep.length = l.length →
      ((l.zip keep).filter (·.2)).map (·.1) =
        (Tls.keptIndices l.length keep).filterMap (fun i : Nat => l[i]?)
  | [], keep, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: l, b :: keep, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.length_cons, keptIndices_cons, List.zip_cons_cons, List.filter_cons,
      List.filterMap_append, List.filterMap_map]
    have rest := kept_eq l keep h
    cases b <;> simp [rest]

/-- `keptPsks` reads the PSK at each kept index. -/
theorem keptPsks_eq (psks : List Tls.PskInfo) (ages : Nat → Nat) (keep : List Bool) :
    Tls.keptPsks psks ages keep = (Tls.keptIndices psks.length keep).filterMap
      (fun i => (psks[i]?).map fun p => (p.1, p.2.map fun t => (ages i, t.2.1, t.2.2))) := by
  unfold Tls.keptPsks Tls.keptIndices
  rw [List.filterMap_filterMap]
  congr 1
  funext kb
  obtain ⟨i, c⟩ := kb
  cases c <;> rfl

/-- A mask that keeps nothing drops every entry. -/
theorem mask_empty {α : Type} :
    ∀ (l : List α) (keep : List Bool), keep.length = l.length →
      (l.zip keep).filter (·.2) = [] → ∀ (i : Nat) (x : α), l[i]? = some x → keep[i]? = some false
  | [], _, _, _, i, x, h => by simp at h
  | _ :: _, [], h, _, _, _, _ => by simp at h
  | a :: l, b :: keep, len, empty, i, x, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at len
    rw [List.zip_cons_cons, List.filter_cons] at empty
    cases b with
    | true => simp at empty
    | false =>
      simp only [Bool.false_eq_true, ite_false] at empty
      cases i with
      | zero => rfl
      | succ i => exact mask_empty l keep len empty i x (by simpa using h)

theorem has_any (es : List Extension) (t : UInt16) :
    decide (Has es t) = es.any (fun e => e.etype == t) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold Has findExt
  rw [Option.isSome_map]
  simp [List.any_eq, List.find?_isSome]

theorem keep2_pred (x : UInt16) :
    (x != Tls.ExtType.padding && x != Tls.ExtType.cookie) = !([21, 44] : List UInt16).contains x := by
  simp only [Tls.ExtType.padding, Tls.ExtType.cookie, List.contains_cons, List.contains_nil,
    Bool.or_false, Bool.not_or, bne]

theorem keep1_pred (x : UInt16) (has : Bool) :
    (x != Tls.ExtType.padding && x != Tls.ExtType.cookie && x != Tls.ExtType.earlyData &&
      !(!has && x == Tls.ExtType.preSharedKey)) =
    (!([21, 42, 44] : List UInt16).contains x && (x != 41 || has)) := by
  simp only [Tls.ExtType.padding, Tls.ExtType.cookie, Tls.ExtType.earlyData,
    Tls.ExtType.preSharedKey, List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_or,
    bne, Bool.not_and, Bool.not_not]
  cases has <;> cases (x == 21) <;> cases (x == 42) <;> cases (x == 44) <;> cases (x == 41) <;> rfl

/-! ## The second hello's extensions against the first's -/

/-- RFC 8446 section 4.1.2, the extension clauses of `Tls.RetryHelloOk`,
from the engine's `RetryHello` and `RetryOrder`. The pre_shared_key case is
an argument (`pskCase`): the PSK section supplies it. -/
theorem retry_alignment {w : Codec} {k : Crypto} {cfg : Config} (ext : CodecExtensions w)
    {ch1 ch2 : ClientHello} {hrr : ServerHello} {droppable : Nat → PskIdentity → Prop}
    (nodup1 : Tls.NoDupExts ch1.exts) (nodup2 : (extTypes ch2.exts).Nodup)
    (decHrr : ∀ e ∈ hrr.exts, interpreted e.etype = true →
      (w.extension .hrr e.etype e.data).isSome)
    (rh : RetryHello w k cfg ch1 hrr ch2) (ro : RetryOrder ch1 ch2)
    (pskCase : ∀ e1 ∈ ch1.exts, ∀ e2 ∈ ch2.exts, e1.etype = 41 → e2.etype = 41 →
      ∃ o1 o2 keep, Tls.offeredPsksG.Parses e1.data o1 ∧ Tls.offeredPsksG.Parses e2.data o2 ∧
        Tls.PsksKept droppable o1 keep o2.identities) :
    let dropPsk := !(ch2.exts.any fun e => e.etype == Tls.ExtType.preSharedKey)
    let keep1 := ch1.exts.filter fun e =>
      e.etype != Tls.ExtType.padding && e.etype != Tls.ExtType.cookie &&
        e.etype != Tls.ExtType.earlyData && !(dropPsk && e.etype == Tls.ExtType.preSharedKey)
    let keep2 := ch2.exts.filter fun e =>
      e.etype != Tls.ExtType.padding && e.etype != Tls.ExtType.cookie
    keep1.length = keep2.length ∧
    ∀ p ∈ keep1.zip keep2,
      p.1.etype = p.2.etype ∧
      (if p.1.etype = Tls.ExtType.keyShare then
        (∀ g, Tls.ExtIs hrr.exts Tls.ExtType.keyShare Tls.keyShareHRR g →
          ∃ e, Tls.keyShareCH.Parses p.2.data [e] ∧ e.group = g) ∧
        ((¬ Tls.HasExt hrr.exts Tls.ExtType.keyShare) → p.2.data = p.1.data)
      else if p.1.etype = Tls.ExtType.preSharedKey then
        ∃ o1 o2 keep, Tls.offeredPsksG.Parses p.1.data o1 ∧ Tls.offeredPsksG.Parses p.2.data o2 ∧
          Tls.PsksKept droppable o1 keep o2.identities
      else p.2.data = p.1.data) := by
  intro dropPsk keep1 keep2
  obtain ⟨_, _, _, _, _, _, _, unchanged, groupShare, sameShare, _, _, _⟩ := rh
  have k2 : keep2 = ch2.exts.filter (fun e => !([21, 44] : List UInt16).contains e.etype) :=
    List.filter_congr fun e _ => keep2_pred e.etype
  have k1 : keep1 = ch1.exts.filter (fun e => !([21, 42, 44] : List UInt16).contains e.etype &&
      (e.etype != 41 || decide (Has ch2.exts 41))) :=
    List.filter_congr fun e _ => by
      rw [has_any]
      exact keep1_pred e.etype _
  have types : keep1.map Tls.Extension.etype = keep2.map Tls.Extension.etype := by
    rw [k1, k2]; exact ro.symm
  refine ⟨by simpa using congrArg List.length types, fun p mem => ?_⟩
  have same := zip_map_eq _ _ _ types p mem
  obtain ⟨in1, in2⟩ := List.of_mem_zip mem
  have mem1 := (List.mem_filter.mp in1).1
  have mem2 := (List.mem_filter.mp in2).1
  have p1 := (List.mem_filter.mp in1).2
  have p2 := (List.mem_filter.mp in2).2
  refine ⟨same, ?_⟩
  have find1 := findExt_of_mem nodup1 mem1
  have find2 := findExt_of_mem nodup2 mem2
  split
  · rename_i is51
    rw [show Tls.ExtType.keyShare = 51 from rfl] at is51
    have t2 : p.2.etype = 51 := same ▸ is51
    rw [is51] at find1
    rw [t2] at find2
    refine ⟨fun g hg => ?_, fun none_ => ?_⟩
    · have eg : ExtIs w hrr.exts 51 (.selectedGroup g) :=
        extIs_of_proto ext decHrr rfl Tls.keyShareHRR_prefixFree ExtValue.selectedGroup
          (fun d v pv => by
            cases v <;> simp [ExtValue.Parses] at pv ⊢
            exact pv) hg
      obtain ⟨share, es, grp⟩ := groupShare g eg
      obtain ⟨bytes, found, dec⟩ := es
      rw [findExt_eq, find2] at found
      cases found
      exact ⟨share, (ext.sound .ch 51 _ _ rfl dec).2.2, grp⟩
    · have := sameShare (fun h => none_ ((has_iff _ _).mp h))
      rw [findExt_eq, findExt_eq, find2, find1] at this
      exact (Option.some.inj this)
  · split
    · rename_i _ is41
      exact pskCase p.1 mem1 p.2 mem2 is41 (same ▸ is41)
    · rename_i not51 not41
      have keepT : ¬ (([21, 41, 42, 44, 51] : List UInt16).contains p.1.etype) := by
        have q1 := p1
        simp [Tls.ExtType.padding, Tls.ExtType.cookie, Tls.ExtType.earlyData,
          Tls.ExtType.preSharedKey, bne] at q1
        simp [Tls.ExtType.keyShare, Tls.ExtType.preSharedKey] at not51 not41
        simp
        tauto
      have inUnchanged : p.1 ∈ ch1.exts.filter
          (fun e => !([21, 41, 42, 44, 51] : List UInt16).contains e.etype) :=
        List.mem_filter.mpr ⟨mem1, by simpa using keepT⟩
      have uc : ch2.exts.filter (fun e => !([21, 41, 42, 44, 51] : List UInt16).contains e.etype) =
          ch1.exts.filter (fun e => !([21, 41, 42, 44, 51] : List UInt16).contains e.etype) :=
        unchanged
      rw [← uc] at inUnchanged
      have eq := eq_of_nodupTypes nodup2 (List.mem_filter.mp inUnchanged).1 mem2 same
      exact (congrArg Tls.Extension.data eq).symm

/-! ## The PSKs of the first hello, as the policy lists them -/

/-- The policy's PSK at each index of the first hello's offer. -/
theorem offer_at {w : Codec} {k : Crypto} {cfg : Config} (services : RecordServicesOk w k)
    (t : Nat) {ch1 : ClientHello} {o1 : Tls.OfferedPsks} (offer1 : EarlyOffer w k cfg ch1)
    (eo : ExtIs w ch1.exts 41 (.offeredPsks o1)) :
    (senderPolicy w k cfg services t (some ch1)).psks.length = o1.identities.length ∧
    ∀ (i : Nat) (identity : PskIdentity), o1.identities[i]? = some identity →
      ∃ q, pskByIdentity cfg identity.identity = some q ∧
        (offeredPsks w cfg t (some ch1))[i]? = some q ∧
        (senderPolicy w k cfg services t (some ch1)).psks[i]? = some (q.hash,
          if q.external then none else
            some (t - q.issuedAt, q.ageAdd, UInt32.ofNat (min q.lifetime 604800))) := by
  obtain ⟨plen, pat⟩ := offeredPsks_of t services eo (offer1.2.2 o1 eo)
  obtain ⟨ilen, iat⟩ := info_match _ (offeredPsks_info w cfg t (some ch1))
  refine ⟨?_, fun i identity hi => ?_⟩
  · show (((offeredPsks w cfg t (some ch1)).map (originAt t)).filterMap Tls.PskOrigin.info).length = _
    rw [ilen, List.length_map, plen]
  · obtain ⟨q, byId, th⟩ := offer1.2.2 o1 eo i identity hi
    have hq : (offeredPsks w cfg t (some ch1))[i]? = some q := by simp [pat i, hi, byId]
    refine ⟨q, byId, hq, ?_⟩
    have := iat i (originAt t q) (by simp [hq])
    show (((offeredPsks w cfg t (some ch1)).map (originAt t)).filterMap Tls.PskOrigin.info)[i]? = _
    rw [← this, originAt_info t services.suiteHash th]

/-- RFC 8446 section 4.1.2: the age in milliseconds at time `now` of the PSK
at each index of the first ClientHello's offer (made at time `t`), as the
second ClientHello recomputes it. -/
def retryAges (w : Codec) (cfg : Config) (t now : Nat) (ch1 : ClientHello) (i : Nat) : Nat :=
  match (offeredPsks w cfg t (some ch1))[i]? with
  | some p => now - p.issuedAt
  | none => 0

theorem decodedPsks {w : Codec} (ext : CodecExtensions w) {es : List Extension}
    (ok : ∀ e ∈ es, interpreted e.etype = true → (w.extension .ch e.etype e.data).isSome)
    {d : Bytes} (found : Tls.findExt es 41 = some d) :
    ∃ o, ExtIs w es 41 (.offeredPsks o) ∧ Tls.offeredPsksG.Parses d o := by
  obtain ⟨v, ev, pv⟩ := decoded ext ok rfl found
  cases v <;> simp [ExtValue.Parses] at pv
  exact ⟨_, ev, pv⟩

theorem extIs_unique {w : Codec} {es : List Extension} {t : UInt16} {o o' : Tls.OfferedPsks}
    (h : ExtIs w es t (.offeredPsks o)) (h' : ExtIs w es t (.offeredPsks o')) : o = o' := by
  obtain ⟨d, f, dec⟩ := h
  obtain ⟨d', f', dec'⟩ := h'
  rw [f] at f'
  cases f'
  have a : w.extension (payloadPlace t (.offeredPsks o)) t d = some (.offeredPsks o) := dec
  have b : w.extension (payloadPlace t (.offeredPsks o)) t d = some (.offeredPsks o') := dec'
  rw [a] at b
  cases b
  rfl

/-! ## The second ClientHello -/

/-- Spec done check 2, sender side: RFC 8446 sections 4.1.2, 4.1.4, 4.2.2,
4.2.8, 4.2.10, 4.2.11 and 9.2. A ClientHello the engine sends after the
HelloRetryRequest `hrr` (its message checks, including `RetryHello` and
`RetryOrder`, and its sender checks hold, and it is encodable) satisfies
`Tls.SecondClientHelloOk` for the client policy of the first hello `ch1`
sent at time `t`, with each kept ticket's age taken at the current time. -/
theorem SentHello.secondClientHelloOk {w : Codec} {k : Crypto} {cfg : Config} {c : State}
    {ch1 ch2 : ClientHello} {hrr : ServerHello} {t : Nat}
    (supported : Supported w k cfg) (shares : SharesGenerated k cfg c)
    (first : c.firstHello = some ch1) (retry : c.retry = some hrr)
    (facts : RetryFacts w k ch1 hrr) (offer1 : EarlyOffer w k cfg ch1)
    (ok1 : Tls.ClientHelloOk (senderPolicy w k cfg supported.records t (some ch1)) ch1)
    (later : t ≤ c.nowMs)
    (checked : Good (handshakeChecks w k cfg c cfg.side (.clientHello ch2)))
    (sent : SentHello w k cfg c.nowMs c ch2) (encodable : w.encodable (.clientHello ch2)) :
    Tls.SecondClientHelloOk (senderPolicy w k cfg supported.records t (some ch1))
      (retryAges w cfg t c.nowMs ch1) ch1 hrr ch2 := by
  have ext := supported.codecExtensions
  have groupServices := supported.groupServices
  have dec2 := helloChecks_decode checked
  have fact : ∀ (P : Prop) (a : UInt8),
      (P, a) ∈ handshakeChecks w k cfg c cfg.side (.clientHello ch2) → P :=
    fun P a h => checked (P, a) h
  have nodup2 := fact ((extTypes ch2.exts).Nodup) 47
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have has43 := fact (Has ch2.exts 43) 70
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have noPsk := fact (¬ Has ch2.exts 41 → Has ch2.exts 13 ∧ Has ch2.exts 10) 109
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have pskLast := fact (Has ch2.exts 41 → ch2.exts.getLast?.map Tls.Extension.etype = some 41) 47
    (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have lens : ∀ o, ExtIs w ch2.exts 41 (.offeredPsks o) → o.identities.length = o.binders.length :=
    fact _ 47 (by simp [handshakeChecks, messageChecks, helloChecks, extChecks])
  have rr : RetryHello w k cfg ch1 hrr ch2 ∧ RetryOrder ch1 ch2 := checked _ (by
    simp only [handshakeChecks, messageChecks, first, retry]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self))))
  have ok1' := ok1
  obtain ⟨_, syn1, _, _, _, _, nodup1, _, _, _, _, _, _, _, _, _, noCookie1, _⟩ := ok1'
  obtain ⟨random, extsOk, change, groupsNew, _, suiteSome, dec1⟩ := facts
  have decHrr : ∀ e ∈ hrr.exts, interpreted e.etype = true →
      (w.extension .hrr e.etype e.data).isSome :=
    extsOk _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
  obtain ⟨v, rnd, sid, suites, comp, noEarly, cookie, _, groupShare, _, pskKeep, _, pad⟩ := rr.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, sharesOk, psksOk, _, _, bodies, quicSent, _⟩ := sent
  have syn2 : Tls.clientHelloG.syn ch2 := by simpa [Tls.Body.syn] using encodable.1
  -- The policy and the PSKs a retry may drop.
  let pol := senderPolicy w k cfg supported.records t (some ch1)
  let droppable : Nat → PskIdentity → Prop := fun k _ =>
    ∃ p, pol.psks[k]? = some p ∧ Tls.suiteHash hrr.cipherSuite ≠ some p.1
  obtain ⟨hinfo, hsuite⟩ := Option.isSome_iff_exists.mp suiteSome
  have hrrHash : Tls.suiteHash hrr.cipherSuite = some hinfo.hash := supported.records.suiteHash _ _ hsuite
  have dropOk : ∀ o1, ExtIs w ch1.exts 41 (.offeredPsks o1) → ∀ keep : List Bool,
      (∀ (i : Nat) (identity : PskIdentity), o1.identities[i]? = some identity →
        keep[i]? = some false → ∀ p, pskByIdentity cfg identity.identity = some p →
          (k.suite hrr.cipherSuite).map SuiteInfo.hash ≠ some p.hash) →
      ∀ (i : Nat) (identity : PskIdentity), o1.identities[i]? = some identity →
        keep[i]? = some false → droppable i identity := by
    intro o1 eo1 keep drops i identity hi hk
    obtain ⟨q, byId, _, hp⟩ := (offer_at supported.records t offer1 eo1).2 i identity hi
    refine ⟨_, hp, ?_⟩
    rw [hrrHash]
    have := drops i identity hi hk q byId
    rw [hsuite] at this
    simpa using this
  -- The first hello's offer, kept by a mask, is the second hello's offer.
  have pskData : ∀ o1, ExtIs w ch1.exts 41 (.offeredPsks o1) → Has ch2.exts 41 →
      ∃ keep fresh, Tls.PsksKept droppable o1 keep fresh.identities ∧
        ExtIs w ch2.exts 41 (.offeredPsks fresh) := by
    intro o1 eo1 has2
    obtain ⟨keep, len, drops, cond⟩ := pskKeep o1 eo1
    split at cond
    · exact absurd has2 cond
    · obtain ⟨fresh, efresh, mapEq⟩ := cond
      exact ⟨keep, fresh, ⟨len, mapEq, fun i identity hi hk => dropOk o1 eo1 keep drops i identity hi hk⟩,
        efresh⟩
  have cookie1 : ∀ d, Tls.findExt hrr.exts Tls.ExtType.cookie = some d →
      Tls.findExt ch2.exts Tls.ExtType.cookie = some d := fun d hd => cookie.trans hd
  have cookie2 : Tls.findExt hrr.exts Tls.ExtType.cookie = none →
      ¬ Tls.HasExt ch2.exts Tls.ExtType.cookie := by
    intro hd h
    have := (has_iff _ _).mpr h
    unfold Has at this
    have none_ : findExt ch2.exts Tls.ExtType.cookie = none := cookie.trans hd
    rw [none_] at this
    cases this
  refine ⟨ok1, by rw [Tls.ServerHello.IsRetry, ← supported.retryRandom]; exact random, syn2,
    ⟨v, rnd, sid, suites, comp, ?_, retry_alignment ext nodup1 nodup2 decHrr rr.1 rr.2 ?_, ?_,
      cookie1, cookie2, pad⟩, ?_, ?_, ?_, ?_, nodup2, ?_, ?_, ?_⟩
  · -- the extension block is present
    cases hx : ch2.extensions with
    | none => simp [Has, findExt, Tls.ClientHello.exts, hx] at has43
    | some _ => rfl
  · -- the pre_shared_key case of the alignment
    intro e1 m1 e2 m2 t1 t2
    have f1 := findExt_of_mem nodup1 m1
    have f2 := findExt_of_mem nodup2 m2
    rw [t1] at f1
    rw [t2] at f2
    obtain ⟨o1, eo1, p1⟩ := decodedPsks ext dec1 f1
    have has2 : Has ch2.exts 41 := by simp [Has, findExt_eq, f2]
    obtain ⟨keep, fresh, kept, efresh⟩ := pskData o1 eo1 has2
    obtain ⟨fresh', efresh', p2⟩ := decodedPsks ext dec2 f2
    rw [extIs_unique efresh efresh'] at kept
    exact ⟨o1, fresh', keep, p1, p2, kept⟩
  · -- the pre_shared_key extension goes only when every PSK may go
    intro has1 no2 o1 ho1 i identity hi
    have eo1 := offered_of_proto ext dec1 ho1
    obtain ⟨keep, len, drops, cond⟩ := pskKeep o1 eo1
    split at cond
    · rename_i empty
      exact dropOk o1 eo1 keep drops i identity hi (mask_empty _ keep len empty i identity hi)
    · obtain ⟨fresh, efresh, _⟩ := cond
      exact absurd ((has_iff _ _).mp efresh.has) no2
  · -- the retry changes the hello, or the second hello carries recomputed PSK values
    by_cases has2 : Has ch2.exts 41
    · exact Or.inr ((has_iff _ _).mp has2)
    left
    intro same
    have eq := Tls.clientHelloG_inj syn2 syn1 same
    subst eq
    rcases change with (h51 | ⟨e, he, e44, _⟩) | early | psk1
    rotate_left 2
    · exact noEarly early
    · exact has2 psk1
    rotate_left 1
    · apply noCookie1
      rw [← has_iff]
      show (findExt _ 44).isSome = true
      rw [cookie]
      exact (has_iff _ _).mpr ⟨e, he, e44⟩
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h51
      obtain ⟨val, ev, pv⟩ := decoded ext decHrr rfl (t := 51) (by rw [← findExt_eq]; exact hd)
      cases val <;> simp [ExtValue.Parses] at pv
      rename_i g
      obtain ⟨share, es, grp⟩ := groupShare g ev
      exact (groupsNew g ev).2 ⟨[share], es, share, List.mem_cons_self, grp⟩
  · -- the kept PSKs, their ages and binders
    intro o1 o2 ho1 ho2
    have eo1 := offered_of_proto ext dec1 ho1
    have eo2 := offered_of_proto ext dec2 ho2
    obtain ⟨keep, fresh, kept, efresh⟩ := pskData o1 eo1 eo2.has
    rw [extIs_unique efresh eo2] at kept
    refine ⟨keep, kept, ?_⟩
    obtain ⟨len, mapEq, _⟩ := kept
    obtain ⟨plen, pat⟩ := offer_at supported.records t offer1 eo1
    let idx := Tls.keptIndices o1.identities.length keep
    have inRange : ∀ i ∈ idx, i < o1.identities.length := fun i h => (keptIndices_mem _ _ i h).1
    obtain ⟨ilen, iat⟩ := filterMap_getElem? (fun i : Nat => o1.identities[i]?) idx
      (fun i h => by simp [inRange i h])
    have ids : o2.identities.map Tls.PskIdentity.identity =
        (idx.filterMap (fun i : Nat => o1.identities[i]?)).map Tls.PskIdentity.identity := by
      rw [mapEq, ← kept_eq _ keep len, List.map_map]
      rfl
    have o2len : o2.identities.length = idx.length := by
      have := congrArg List.length ids
      simpa [ilen] using this
    have keptEq : Tls.keptPsks pol.psks (retryAges w cfg t c.nowMs ch1) keep =
        idx.filterMap (fun i => (pol.psks[i]?).map fun p =>
          (p.1, p.2.map fun x => (retryAges w cfg t c.nowMs ch1 i, x.2.1, x.2.2))) := by
      rw [keptPsks_eq]
      show (Tls.keptIndices pol.psks.length keep).filterMap _ = _
      rw [plen]
    obtain ⟨klen, kat⟩ := filterMap_getElem? (fun i => (pol.psks[i]?).map fun p =>
        (p.1, p.2.map fun x => (retryAges w cfg t c.nowMs ch1 i, x.2.1, x.2.2))) idx
      (fun i h => by
        have := inRange i h
        rw [← plen] at this
        have this' : i < pol.psks.length := this
        simp [this'])
    -- At each kept position: the first hello's index, its PSK, and the engine's checks.
    have at_ : ∀ (j : Nat) (p : Tls.PskInfo),
        (Tls.keptPsks pol.psks (retryAges w cfg t c.nowMs ch1) keep)[j]? = some p →
        ∃ kj identity q, idx[j]? = some kj ∧ o2.identities[j]? = some identity ∧
          pskByIdentity cfg identity.identity = some q ∧
          (offeredPsks w cfg t (some ch1))[kj]? = some q ∧
          p = (q.hash, if q.external then none else
            some (retryAges w cfg t c.nowMs ch1 kj, q.ageAdd, UInt32.ofNat (min q.lifetime 604800))) := by
      intro j p hp
      rw [keptEq, kat j] at hp
      obtain ⟨kj, hkj, hx⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨id1, h1⟩ : ∃ id1, o1.identities[kj]? = some id1 :=
        ⟨_, List.getElem?_eq_getElem (inRange kj (List.mem_of_getElem? hkj))⟩
      obtain ⟨q, byId, hq, hpq⟩ := pat kj id1 h1
      rw [hpq] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      have jlt : j < o2.identities.length := by
        rw [o2len]; exact (List.getElem?_eq_some_iff.mp hkj).1
      obtain ⟨id2, h2⟩ : ∃ id2, o2.identities[j]? = some id2 := ⟨_, List.getElem?_eq_getElem jlt⟩
      have same : id2.identity = id1.identity := by
        have := congrArg (fun l => l[j]?) ids
        simp only [List.getElem?_map, h2, iat j, hkj, Option.bind_some, h1, Option.map_some,
          Option.some.injEq] at this
        exact this
      refine ⟨kj, id2, q, hkj, h2, by rw [same]; exact byId, hq, ?_⟩
      rw [← hx]
      cases q.external <;> rfl
    refine ⟨⟨?_, ?_, fun j _ p hp => ?_⟩, fun j p hp => ?_⟩
    · rw [o2len, keptEq]; exact klen.symm
    · rw [← lens o2 eo2, o2len, keptEq]; exact klen.symm
    · obtain ⟨kj, identity, q, hkj, h2, byId, hq, rfl⟩ := at_ j p hp
      obtain ⟨q', byId', _, _, _, binderIs, ages⟩ := psksOk o2 eo2 j identity h2
      rw [byId] at byId'
      cases byId'
      refine ⟨fun b hb => ?_, fun ageMs add life hp' => ?_⟩
      · rw [binderIs] at hb
        cases hb
        exact supported.records.hmacLength _ _ _
      · cases hx : q.external
        · simp only [hx, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at hp'
          obtain ⟨rfl, rfl, rfl⟩ := hp'
          simp only [hx, Bool.false_eq_true, ite_false] at ages
          obtain ⟨_, within, _, obf, _⟩ := ages
          have ageIs : retryAges w cfg t c.nowMs ch1 kj = c.nowMs - q.issuedAt := by
            simp [retryAges, hq]
          have lifeNat : (UInt32.ofNat (min q.lifetime 604800)).toNat = min q.lifetime 604800 := by
            have := Nat.min_le_right q.lifetime 604800
            exact UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)
          rw [ageIs]
          refine ⟨fun i hi => ?_, ?_, ?_⟩
          · rw [h2] at hi
            cases hi
            rw [obf, obfuscatedAge_eq]
          · rw [lifeNat]; exact within
          · exact Nat.le_trans within (Nat.mul_le_mul_right 1000 (Nat.min_le_right _ _))
        · simp [hx] at hp'
    · obtain ⟨kj, identity, q, hkj, h2, byId, hq, rfl⟩ := at_ j p hp
      obtain ⟨q', byId', _, _, _, binderIs, _⟩ := psksOk o2 eo2 j identity h2
      rw [byId] at byId'
      cases byId'
      rw [binderIs]
      have trunc := truncateHello_of eo2
      have getD : (Tls.keptIndices (senderPolicy w k cfg supported.records t (some ch1)).psks.length
          keep).getD j 0 = kj := by
        rw [plen, List.getD_eq_getElem?_getD]
        show (idx[j]?).getD 0 = kj
        rw [hkj]
        rfl
      have key : (senderPolicy w k cfg supported.records t (some ch1)).binderKey kj =
          derive w k q.hash (extract k q.hash (zeros q.hash) q.secret)
          (if q.external then "ext binder" else "res binder") [] := by
        simp only [senderPolicy, hq]
      simp only [getD, key, binder, binderTranscript, first, retry, trunc]
      rfl
  · -- time runs forward between the two hellos
    intro i p ageMs add life hp h2
    obtain ⟨q, hq, info⟩ := senderPolicy_psk_at hp
    have ageIs : retryAges w cfg t c.nowMs ch1 i = c.nowMs - q.issuedAt := by
      simp [retryAges, hq]
    rw [ageIs]
    cases hx : q.external
    · simp only [originAt, hx, Bool.false_eq_true, ite_false, Tls.PskOrigin.info,
        Option.map_eq_some_iff] at info
      obtain ⟨_, _, rfl⟩ := info
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      omega
    · simp [originAt, hx, Tls.PskOrigin.info] at info
      subst info
      simp at h2
  · -- section 9.2
    intro h
    have both := noPsk (fun h' => h ((has_iff _ _).mp h'))
    exact ⟨(has_iff _ _).mp both.1, (has_iff _ _).mp both.2⟩
  · exact fun h => pskLast ((has_iff _ _).mpr h)
  · exact fun e he => Or.inl ((bodies e he).imp id (fun b => ⟨(bodyValid_ch b).1, (bodyValid_ch b).2, b⟩))
  refine ⟨quicSent.trans (has_iff _ _), ?_⟩
  · intro ks hks e he
    obtain ⟨_, _, each, _⟩ := sharesOk ks (shares_of_proto ext dec2 hks)
    obtain ⟨secret, mem, pub, _⟩ := each e he
    obtain ⟨gIn, seed, hs⟩ := shares _ mem
    simp only at gIn hs
    rw [← pub, hs]
    exact (groupServices e.group gIn).2.1 seed

#print axioms SentHello.secondClientHelloOk

end

end TlsEngine
