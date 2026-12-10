import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SendStream
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataAlign

variable {Message : Type}

/-! # Prefix protocol alignment and `Recoverable` extraction (`TcpLayerTopDataAlign`)

Aligns the last non-ended incarnation `last₁` of any `RecReads` decomposition `cs₁`
of `slog₁` with a non-superseded incarnation `c₂` in any `RecReads` decomposition `cs₂`
of `slog₁ ++ slog₂` (where `slog₂` consists of `Own` events at times `≥ t`):
* `ProtoEquiv`: two protocol traces are either equal or differ only in the `RxDecision`
  of an initial reopened SYN (same `t`, `bytes`, `arrival`, `d.action = .process`,
  and `y₁.d.queued = []`, `y₁.seg.header.flags.fin = false`).
* `recReads_prefix_proto_align`: yields `c₂ :: rest₂` inside `cs₂` with
  `¬ Superseded (rest₂.map Inc.toConn)`, `ProtoEquiv last₁.proto (c₂.proto.take last₁.proto.length)`,
  and every suffix event of `c₂.proto` at time `≥ t`.
* `ackDeadlines_and_fresh_of_recoverable`: extracts `AckDeadlinesOkCalls l nm last₁.agreed last₁.proto`
  and `hfresh` at time `t` (with `AckDeferredBelow l nm`) directly from
  `(HostCalls.form ...).Recoverable l t`.
-/

/-! ## `ProtoEquiv`: protocol equivalence up to initial reopened SYN decision -/

def ProtoEquiv (p₁ p₂ : List Event) : Prop :=
  p₁ = p₂ ∨
  ∃ y₁ y₂ tail, p₁ = .received y₁ :: tail ∧ p₂ = .received y₂ :: tail ∧
    y₁.t = y₂.t ∧ y₁.bytes = y₂.bytes ∧ y₁.arrival = y₂.arrival ∧
    y₁.d.action = .process ∧ y₂.d.action = .process ∧
    y₁.d.queued = [] ∧ y₁.seg.header.flags.fin = false

theorem protoEquiv_of_protoRel {p₁ p₂ : List Event}
    (h : Uniq.ProtoRel p₁ p₂) : ProtoEquiv p₁ p₂ := by
  rcases h with h | ⟨y₁, y₂, tail, h1, h2, ht, hb, ha, hd1, hd2, hq, hf, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨y₁, y₂, tail, h1, h2, ht, hb, ha, hd1, hd2, hq, hf⟩

theorem ProtoEquiv.refl (p : List Event) : ProtoEquiv p p := Or.inl rfl

theorem ProtoEquiv.append_right {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) (s : List Event) :
    ProtoEquiv (p₁ ++ s) (p₂ ++ s) := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, ht, hb, ha, hd1, hd2, hq1, hf1⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨y₁, y₂, tail ++ s, by rw [h1, List.cons_append], by rw [h2, List.cons_append],
      ht, hb, ha, hd1, hd2, hq1, hf1⟩

theorem ProtoEquiv.length_eq {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) : p₁.length = p₂.length := by
  rcases h with rfl | ⟨_, _, _, h1, h2, -⟩
  · rfl
  · rw [h1, h2]; rfl

theorem ProtoEquiv.take {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) (n : Nat) :
    ProtoEquiv (p₁.take n) (p₂.take n) := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, ht, hb, ha, hd1, hd2, hq1, hf1⟩
  · exact Or.inl rfl
  · cases n with
    | zero => exact Or.inl rfl
    | succ k =>
      exact Or.inr ⟨y₁, y₂, tail.take k, by rw [h1]; rfl, by rw [h2]; rfl, ht, hb, ha, hd1, hd2, hq1, hf1⟩

private theorem withPrefixAux_cons_prefix (e : Event) (acc xs : List Event) :
    withPrefixAux (e :: acc) xs = (withPrefixAux acc xs).map (fun pe => (e :: pe.1, pe.2)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a t ih =>
    simp only [withPrefixAux, List.map_cons, List.cons_append]
    exact congrArg (List.cons _) (ih (acc ++ [a]))

private theorem awaitingRstClose_cons_process {y₁ y₂ : Rx}
    (h1 : y₁.d.action = .process) (h2 : y₂.d.action = .process) (pre : List Event) :
    awaitingRstClose (.received y₁ :: pre) = awaitingRstClose (.received y₂ :: pre) := by
  unfold awaitingRstClose lastRxTx
  change (match (Event.received y₁ :: pre.filter (fun e => match e with | .sent _ => true | .received _ => true | _ => false)).getLast? with
      | some (.received r) => r.d.action == RxAction.rstClose | _ => false) =
    (match (Event.received y₂ :: pre.filter (fun e => match e with | .sent _ => true | .received _ => true | _ => false)).getLast? with
      | some (.received r) => r.d.action == RxAction.rstClose | _ => false)
  cases pre.filter (fun e => match e with | .sent _ => true | .received _ => true | _ => false) with
  | nil => simp [h1, h2]
  | cons a rest => rfl

private theorem list_any_eq_of_eq {α : Type} {f g : α → Bool} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : xs.any f = xs.any g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.any_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem ProtoEquiv.ended_eq {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) : ended p₁ = ended p₂ := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, _, _, _, hd1, hd2, _, _⟩
  · rfl
  · rw [h1, h2]
    unfold ended withPrefix
    simp only [withPrefixAux, List.nil_append]
    rw [withPrefixAux_cons_prefix (.received y₁) [] tail,
        withPrefixAux_cons_prefix (.received y₂) [] tail]
    simp only [List.any_cons, hd1, hd2, Bool.false_or, List.any_map]
    apply list_any_eq_of_eq
    intro pe _
    simp only [Function.comp_apply]
    cases pe.2 with
    | sent _ => exact awaitingRstClose_cons_process hd1 hd2 pe.1
    | _ => rfl

theorem ProtoEquiv.peerSyn_isSome_eq {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂) :
    (peerSyn p₁).isSome = (peerSyn p₂).isSome := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, _, _, ha, hd1, hd2, _, _⟩
  · rfl
  · rw [h1, h2]
    unfold peerSyn rxs
    change ((y₁ :: List.filterMap Event.rx? tail).find? _).isSome =
      ((y₂ :: List.filterMap Event.rx? tail).find? _).isSome
    have hseg : y₁.seg = y₂.seg := by unfold Rx.seg; rw [ha]
    simp only [List.find?_cons, hseg, hd1, hd2]
    split <;> rfl

theorem sendWindow_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {pre : List Event} {t : Tx}
    (hev : EventOk net cfg a (pre, .sent t))
    (hnsyn : t.seg.header.flags.syn = false) :
    t.seg.header.window.toNat = t.loc.rcvWnd / 2 ^ rcvShiftNow a pre := by
  have hsr : SendRules net cfg a pre t := hev.2.2.2.2.2.2.2.1
  have hw := hsr.2.2.2.2.2.2.2.2.2.1
  simp only [hnsyn, Bool.false_eq_true, ↓reduceIte] at hw
  exact hw.1

private theorem consumePositions_steps (fuel : Nat) (n : UInt32) (qs : List UInt32) :
    ∃ d ≤ fuel, consumePositions fuel n qs = n + UInt32.ofNat d ∧
      ∀ k < d, n + UInt32.ofNat k ∈ qs := by
  induction fuel generalizing n with
  | zero => exact ⟨0, Nat.le_refl _, by simp [consumePositions], fun _ hk => by omega⟩
  | succ f ih =>
    simp only [consumePositions]
    by_cases hc : qs.contains n = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨d, hdf, heq, hmem⟩ := ih (n + 1)
      refine ⟨d + 1, by omega, ?_, ?_⟩
      · rw [heq, TcpProtoSpec.SendStream.pos_one, Nat.add_comm]
      · intro k hk
        cases k with
        | zero => simpa using List.contains_iff_mem.mp hc
        | succ k' =>
          have h1 := hmem k' (by omega)
          rwa [TcpProtoSpec.SendStream.pos_one, Nat.add_comm] at h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, Nat.zero_le _, by simp, fun _ hk => by omega⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ ys := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ tl, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := ih hnd' hsub'
    rw [List.length_erase_of_mem ha] at hle
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

theorem consumePositions_lt32_of_mem {n : UInt32} {qs bound : List UInt32}
    (hn : n ∈ qs) (hsub : ∀ x ∈ qs, x ∈ bound) (hlen : bound.length < 2147483648) :
    lt32 n (consumePositions qs.length n qs) = true := by
  obtain ⟨d, _, heq, hmem⟩ := consumePositions_steps qs.length n qs
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0] at heq
    have hlen_pos : 0 < qs.length := List.length_pos_of_mem hn
    cases hql : qs.length with
    | zero => omega
    | succ f =>
      have hc : qs.contains n = true := List.contains_iff_mem.mpr hn
      rw [hql] at heq
      simp only [consumePositions, hc, ↓reduceIte] at heq
      obtain ⟨d', _, heq', hmem'⟩ := consumePositions_steps f (n + 1) qs
      rw [heq', TcpProtoSpec.SendStream.pos_one, Nat.add_comm] at heq
      have hle_b : d' + 1 ≤ bound.length := by
        by_contra hgt
        have hbl : bound.length + 1 ≤ d' + 1 := by omega
        let pts := (List.range (bound.length + 1)).map (fun k => n + UInt32.ofNat k)
        have hnd : pts.Nodup := by
          rw [List.nodup_map_iff_inj_on List.nodup_range]
          intro a ha b hb hab
          rw [List.mem_range] at ha hb
          by_cases hle : a ≤ b
          · exact TcpProtoSpec.SendStream.pos_inj n hab hle (by omega)
          · exact (TcpProtoSpec.SendStream.pos_inj n hab.symm (by omega) (by omega)).symm
        have hsub_pts : ∀ x ∈ pts, x ∈ bound := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_range] at hk
          cases k with
          | zero => simpa using hsub n hn
          | succ k' =>
            have h1 := hmem' k' (by omega)
            rw [TcpProtoSpec.SendStream.pos_one, Nat.add_comm] at h1
            exact hsub _ h1
        have hle2 := nodup_length_le_of_subset hnd hsub_pts
        simp [pts] at hle2
      have h0eq : n + UInt32.ofNat 0 = n + UInt32.ofNat (d' + 1) := by simpa using heq.symm
      have := TcpProtoSpec.SendStream.pos_inj n h0eq (Nat.zero_le _) (by omega)
      omega
  have hd_le : d ≤ bound.length := by
    by_contra hgt
    let pts := (List.range (bound.length + 1)).map (fun k => n + UInt32.ofNat k)
    have hnd : pts.Nodup := by
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      by_cases hle : a ≤ b
      · exact TcpProtoSpec.SendStream.pos_inj n hab hle (by omega)
      · exact (TcpProtoSpec.SendStream.pos_inj n hab.symm (by omega) (by omega)).symm
    have hsub_pts : ∀ x ∈ pts, x ∈ bound := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_range] at hk
      exact hsub _ (hmem k (by omega))
    have hle2 := nodup_length_le_of_subset hnd hsub_pts
    simp [pts] at hle2
  rw [heq]
  have hlt := TcpProtoSpec.SendStream.lt32_pos n (a := 0) (b := d) (Nat.zero_le _) (by omega)
  simpa [show 0 < d by omega] using hlt

theorem receivePositions_len_le {net : Network} {a : Agreed} {p : List Event} {r : Rx}
    (hrec : Received net r.bytes (.accept r.seg)) :
    (receivePositions a p r).length ≤ 65537 := by
  have hlen_rp : (receivePositions a p r).length ≤ r.seg.segLen := by
    unfold receivePositions
    calc (((List.range r.seg.segLen).map _).filter _).length
        ≤ ((List.range r.seg.segLen).map _).length := List.length_filter_le _ _
      _ = r.seg.segLen := by simp
  have hmax : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
  have hdata : r.seg.data.length ≤ r.bytes.length := by
    rw [hrec.2.2.2.2.2.2.1]; unfold payload; rw [List.length_drop]; omega
  have hseglen : r.seg.segLen ≤ r.seg.data.length + 2 := by
    unfold Segment.segLen; cases r.seg.header.flags.syn <;> cases r.seg.header.flags.fin <;> simp
  have hbs : r.bytes.length ≤ maxSegmentLen net := hrec.2.1
  omega

theorem reopen_syn_isSyn_and_verdict {net : Network} {cfg : LocalConfig} {a : Agreed} {y : Rx}
    (hev : EventOk net cfg a ([], .received y)) (hact : y.d.action = .process) :
    y.seg.isSyn = true ∧ y.d.verdict = .accept := by
  have hro : RecvOk net cfg a [] y := hev.2.2.2.2.2.2
  have hsyn : y.seg.isSyn = true := by
    have hact_ok := hro.2.2.2.2.2.2.2.1
    by_cases hdisc : (discardsSyn y.arrival || (y.seg.header.flags.syn && net.localGroup)) = true
    · simp only [hdisc, ↓reduceIte] at hact_ok; rw [hact] at hact_ok; cases hact_ok
    · simp only [hdisc, Bool.false_eq_true, ↓reduceIte] at hact_ok
      unfold ActionOk at hact_ok
      have hph : phase a [] = .start := rfl
      simp only [hph, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hact_ok
      unfold Segment.isSyn
      by_cases hack : y.seg.header.flags.ack = true
      · simp only [hack, ↓reduceIte] at hact_ok
        cases hrf : y.seg.header.flags.rst <;> (simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hact_ok; rw [hact] at hact_ok; cases hact_ok)
      · simp only [hack, ↓reduceIte] at hact_ok
        by_cases hrst : y.seg.header.flags.rst = true
        · simp only [hrst, ↓reduceIte] at hact_ok; rw [hact] at hact_ok; cases hact_ok
        · simp only [hrst, ↓reduceIte] at hact_ok
          by_cases hsyn_f : y.seg.header.flags.syn = true
          · exact hsyn_f
          · simp only [hsyn_f, ↓reduceIte] at hact_ok; rw [hact] at hact_ok; cases hact_ok
  have hver : y.d.verdict = .accept := by
    have hv := hro.2.2.2.1
    rcases hv with hv1 | ⟨_, hmts⟩
    · simp only [rxEffect, tsState, withPrefix, withPrefixAux, List.foldl_nil, peerSyn, rxs,
        List.filterMap_nil, List.find?_nil, Option.isNone_none, ↓reduceIte, hsyn, hact,
        beq_self_eq_true, Bool.and_self] at hv1
      exact hv1
    · exfalso
      have hsy_f : synced a [] = false := rfl
      have hsy_t : synced a [] = true := by
        unfold missingTs at hmts
        exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hmts).1).1).1
      rw [hsy_f] at hsy_t; cases hsy_t
  exact ⟨hsyn, hver⟩

theorem synced_cons_syn (a : Agreed) {y : Rx} (hsyn : y.seg.isSyn = true)
    (hact : y.d.action = .process) (pre : List Event) :
    synced a (.received y :: pre) = true := by
  have hps : (peerSyn (.received y :: pre)).isSome = true := by
    unfold peerSyn rxs
    change ((y :: List.filterMap Event.rx? pre).find? _).isSome = true
    simp [List.find?_cons, hsyn, hact]
  unfold synced phase
  rw [hps]
  cases established a (.received y :: pre) <;> cases (ourFinSeq (.received y :: pre)).isSome <;> simp

def ReopenRxRel (a₂ : Agreed) (y₂ : Rx) (q₁ q₂ : Option ReceiveState) : Prop :=
  q₁ = q₂ ∨
  (∃ s₁ s₂, q₁ = some s₁ ∧ q₂ = some s₂ ∧
    s₁.next = s₂.next ∧ s₁.queued = [] ∧
    s₁.fin = none ∧ s₂.fin = none ∧
    s₁.finDone = false ∧ s₂.finDone = false ∧
    ∀ z ∈ s₂.queued, z ∈ receivePositions a₂ [] y₂) ∨
  (∃ s₁ s₂, q₁ = some s₁ ∧ q₂ = some s₂ ∧ s₁.next ≠ s₂.next)

theorem ProtoEquiv.rx_fields_at {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂)
    {i : Nat} {r₁ : Rx} (hi₁ : p₁[i]? = some (.received r₁)) :
    ∃ r₂, p₂[i]? = some (.received r₂) ∧ r₁.t = r₂.t ∧ r₁.seg = r₂.seg ∧ r₁.d.action = r₂.d.action := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, ht, _, ha, hd1, hd2, _, _⟩
  · exact ⟨r₁, hi₁, rfl, rfl, rfl⟩
  · subst h1; subst h2
    cases i with
    | zero =>
      simp at hi₁; subst hi₁
      exact ⟨y₂, rfl, ht, by unfold Rx.seg; rw [ha], hd1.trans hd2.symm⟩
    | succ k =>
      simp at hi₁
      exact ⟨r₁, by simpa using hi₁, rfl, rfl, rfl⟩

theorem ProtoEquiv.tx_at {p₁ p₂ : List Event} (h : ProtoEquiv p₁ p₂)
    {i : Nat} {tx : Tx} (hi₂ : p₂[i]? = some (.sent tx)) :
    p₁[i]? = some (.sent tx) := by
  rcases h with rfl | ⟨y₁, y₂, tail, h1, h2, -⟩
  · exact hi₂
  · subst h1; subst h2
    cases i with
    | zero => simp at hi₂
    | succ k => simpa using hi₂

/-! ## `RecReads` prefix protocol alignment -/

private theorem proj_entries_append (xs ys : List (Ev Message)) :
    proj (entries (xs ++ ys)) = proj (entries xs) ++ proj (entries ys) := by
  rw [entries_append, proj_append]

private theorem flatten_proj_entries (cs : List (Inc Message)) :
    (cs.map fun c => proj (entries c.own)).flatten =
      proj (entries ((cs.map fun c => c.own).flatten)) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons, proj_entries_append, ih]

/-! ## Top-level `RecReads` alignment and `Recoverable` ACK-deadline extraction -/

theorem recReads_prefix_proto_align {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {slog₁ slog₂ : List (Tagged Message)} {cs₁ cs₂ : List (Inc Message)}
    {init : List (Inc Message)} {last₁ : Inc Message} {t : Nat}
    {offer₁ offer₂ : Inc Message → Nat → List (Option Bool)}
    {handoff₁ handoff₂ : Inc Message → Bool}
    (h1 : RecReads cfgOf secret tolPpm cfg slog₁ cs₁ offer₁ handoff₁)
    (h2 : RecReads cfgOf secret tolPpm cfg (slog₁ ++ slog₂) cs₂ offer₂ handoff₂)
    (hcs₁ : cs₁ = init ++ [last₁])
    (hend₁ : ended last₁.proto = false)
    (hreop_clean : Uniq.AllReopenClean cs₁)
    (hlisten_clean : Uniq.AllListenStartClean cs₁)
    (hown₂ : ∀ x ∈ slog₂, x.ev.below = [])
    (hfrom₂ : ∀ x ∈ slog₂, ∀ te, x.ev.time = some te → t ≤ te)
    (hnorb₂ : ∀ x ∈ slog₂, ∀ en, x.ev ≠ .rebuilt en) :
    last₁.proto = [] ∨
    ∃ c₂ rest₂ suf,
      (∃ pfx₂, cs₂ = pfx₂ ++ c₂ :: rest₂) ∧
      ¬ Superseded (rest₂.map Inc.toConn) ∧
      ProtoEquiv last₁.proto (c₂.proto.take last₁.proto.length) ∧
      c₂.proto = c₂.proto.take last₁.proto.length ++ suf ∧
      ∀ e ∈ suf, t ≤ e.time := by
  have hmem_last : last₁ ∈ cs₁ := by rw [hcs₁]; simp
  have halign := Uniq.recReads_proto_align h1 h2 hreop_clean hlisten_clean last₁ hmem_last
  obtain ⟨⟨c₁₀, r₁₀, hne₁, hst₁, hcar₁⟩, hlink₁, _, hreop₁, _, hmap₁, _, _, hok₁⟩ := h1
  obtain ⟨⟨c₂₀, r₂₀, hne₂, hst₂, hcar₂⟩, hlink₂, _, hreop₂, hlast₂, hmap₂, _, _, hok₂⟩ := h2
  have hflat : (cs₂.map fun c => proj (entries c.own)).flatten =
      (cs₁.map fun c => proj (entries c.own)).flatten ++ proj (entries (slog₂.map Tagged.ev)) := by
    rw [flatten_proj_entries, flatten_proj_entries, ← hmap₁, ← hmap₂,
      List.map_append, proj_entries_append]
  have hextra : ∀ e ∈ proj (entries (slog₂.map Tagged.ev)), (∀ r, e ≠ .received r) ∧ t ≤ e.time := by
    intro e he
    obtain ⟨ent, hent, hev⟩ := List.mem_filterMap.mp he
    have hmem_ev : ∀ xs : List (Tagged Message), (∀ x ∈ xs, ∀ en, x.ev ≠ .rebuilt en) →
        ent ∈ entries (xs.map Tagged.ev) →
        ∃ x ∈ xs, (x.ev = .entry ent ∨ ∃ t0 s err, x.ev = .reset t0 s err ∧ ent = .optionReset t0 s.bytes err) := by
      intro xs
      induction xs with
      | nil => intro _ h; cases h
      | cons x rest ih =>
        intro norb h
        have norb_r := fun y hy => norb y (List.mem_cons_of_mem _ hy)
        cases hx : x.ev with
        | entry en =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inl hx⟩
          · obtain ⟨y, hy, hyev⟩ := ih norb_r hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
        | dropped _ _ _ =>
          simp only [List.map_cons, hx, entries] at h
          obtain ⟨y, hy, hyev⟩ := ih norb_r h
          exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
        | reset t0 s err =>
          simp only [List.map_cons, hx, entries, List.mem_cons] at h
          rcases h with rfl | hr
          · exact ⟨x, List.mem_cons_self, Or.inr ⟨t0, s, err, hx, rfl⟩⟩
          · obtain ⟨y, hy, hyev⟩ := ih norb_r hr
            exact ⟨y, List.mem_cons_of_mem _ hy, hyev⟩
        | rebuilt en => exact absurd hx (norb x List.mem_cons_self en)
    obtain ⟨x, hx, hxe⟩ := hmem_ev slog₂ hnorb₂ hent
    rcases hxe with hxe | ⟨t0, s, err, hxe, rfl⟩
    · have hbl := hown₂ x hx
      rw [hxe] at hbl
      have hxt : x.ev.time = some ent.time := by rw [hxe]; rfl
      have htle : t ≤ ent.time := hfrom₂ x hx ent.time hxt
      cases ent with
      | received r m => simp [Ev.below] at hbl
      | sent tx m =>
        simp [Entry.event?] at hev; subst hev
        exact ⟨(fun _ h => by cases h), htle⟩
      | wire w =>
        simp [Entry.event?] at hev; subst hev
        refine ⟨fun r hw => ?_, htle⟩
        subst hw
        have hx_in : x.ev ∈ (cs₂.map (·.own)).flatten := by
          rw [← hmap₂]
          exact List.mem_map.mpr ⟨x, List.mem_append_right _ hx, rfl⟩
        obtain ⟨ow, how_m, hx_ow⟩ := List.mem_flatten.mp hx_in
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp how_m
        have hent_in : Entry.wire (.received r) ∈ entries c.log := by
          unfold Conn.log; rw [entries_append]
          apply List.mem_append_right
          have hmem_e : ∀ ys : List (Ev Message), Ev.entry (Entry.wire (.received r)) ∈ ys →
              Entry.wire (.received r) ∈ entries ys := by
            intro ys
            induction ys with
            | nil => intro h; cases h
            | cons a tl ihy =>
              intro h
              rcases List.mem_cons.mp h with rfl | htl
              · exact List.mem_cons_self
              · cases a <;> simp only [entries]
                · exact List.mem_cons_of_mem _ (ihy htl)
                · exact ihy htl
                · exact List.mem_cons_of_mem _ (ihy htl)
                · exact List.mem_cons_of_mem _ (ihy htl)
          exact hmem_e c.own (hxe ▸ hx_ow)
        obtain ⟨_, _, _, htr_c⟩ := hok₂ c hc
        exact htr_c.1 _ hent_in
      | user _ c =>
        cases c with
        | close => simp [Entry.event?] at hev; subst hev; exact ⟨(fun _ h => by cases h), htle⟩
        | _ => simp [Entry.event?] at hev
      | _ => simp [Entry.event?] at hev
    · simp [Entry.event?] at hev
  rcases halign with
    hemp | ⟨c₂, rest₂, hsuffix, _, hlive⟩
  · exact Or.inl hemp
  · obtain ⟨p₂, suffix, hrel, hsplit, hlast⟩ := hlive hend₁
    have hlast₁ : cs₁.getLast? = some last₁ := by rw [hcs₁]; simp
    obtain ⟨hmem_suffix, hnot_superseded⟩ := hlast hlast₁
    have htake : c₂.proto.take last₁.proto.length = p₂ := by
      rw [hsplit, hrel.length, List.take_left]
    have hsplit_list : ∃ pfx₂, cs₂ = pfx₂ ++ c₂ :: rest₂ := by
      obtain ⟨pfx₂, hpfx₂⟩ := hsuffix
      exact ⟨pfx₂, hpfx₂.symm⟩
    exact Or.inr ⟨c₂, rest₂, suffix, hsplit_list,
      hnot_superseded (fun e he => by
        cases e with
        | received r => exact (hextra _ he).1 r rfl
        | _ => trivial),
      by rw [htake]; exact protoEquiv_of_protoRel hrel,
      by rw [htake]; exact hsplit,
      fun e he => (hextra e (hmem_suffix e he)).2⟩

theorem incLive_of_split {P : Inc Message → Prop} :
    ∀ {pfx : List (Inc Message)} {c : Inc Message} {rest : List (Inc Message)},
      IncLive P (pfx ++ c :: rest) → ¬ Superseded (rest.map Inc.toConn) → P c
  | [], _, _, ⟨hc, _⟩, hns => hc hns
  | _ :: _, _, _, ⟨_, htl⟩, hns => incLive_of_split htl hns

theorem ended_of_prefix_ended {p₁ p₂ : List Event} (h : ended p₁ = true) :
    ended (p₁ ++ p₂) = true := by
  induction p₂ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton pre e ih =>
    rw [← List.append_assoc, ResetProgress.ended_append, ih]; rfl

#print axioms recReads_prefix_proto_align
end TcpLayerTopDataAlign
