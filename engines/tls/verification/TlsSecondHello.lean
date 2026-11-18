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

end

end TlsEngine
